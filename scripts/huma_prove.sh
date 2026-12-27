#!/usr/bin/env bash
# scripts/huma_prove.sh [all|validate], default validate.
# All .vo files and the incremental dependency graph stay under build/rocq9/check.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/huma_rocq9.sh
source scripts/huma_rocqlib.sh
root=$PWD
dest="$root/build/rocq9/check"
scope=full
case ${1:-} in
    --library) scope=library; shift ;;
    --ptw) scope=ptw; shift ;;
esac
target=${1:-validate}
case $target in
    all|validate) ;;
    *) echo "Expected all or validate" >&2; exit 2 ;;
esac

mkdir -p "$dest"
exec 9>"$dest/.lock"
flock 9
prepare_huma_rocqlib "$dest"
sed 's|^|build/VerilRocq/|' "$dest/library.list" > "$dest/inputs.list"
if [[ $scope == full ]]; then
    find proof verification -type f -name '*.v' | LC_ALL=C sort > "$dest/local.list"
elif [[ $scope == ptw ]]; then
    printf '%s\n' verification/ptw/{,Access/}{CircuitNotation,Circuit,Verification}.v \
        proof/HumaPtw{,Access,Leaf}.v > "$dest/local.list"
else
    : > "$dest/local.list"
fi
cat "$dest/local.list" >> "$dest/inputs.list"
rsync -rc --files-from="$dest/local.list" ./ "$dest/"
cd "$dest"
# A deleted module must not satisfy Require in a subsequent build. Keep
# unrelated full-build products during a partial library or PTW rebuild.
if [[ $scope == full ]]; then
    while read -r path; do
        if [[ ! -f "$root/$path" ]]; then
            for ext in v vo vos vok glob; do
                rm -f -- "${path%.v}.$ext"
            done
        fi
    done < <(find proof verification -type f -name '*.v')
fi
# Batch paths to avoid a process per module. The library-only list is empty.
while mapfile -t -n 512 batch && (("${#batch[@]}" > 0)); do
    if LC_ALL=C grep -nHE '\b(Admitted|admit|Axiom|Abort)\b' -- "${batch[@]}"; then
        echo "Unfinished proof or axiom in source snapshot" >&2
        exit 1
    elif [[ $? != 1 ]]; then
        echo "Cannot inspect source snapshot" >&2
        exit 1
    fi
done < local.list
{
    echo '-R VerilRocq/dep/coqutil/src/coqutil coqutil'
    echo '-R VerilRocq/src Pfv'
    if [[ $scope == full ]]; then
        echo '-Q verification/checker ""'
        echo '-Q verification/gpr HumaGprSelect'
        echo '-Q verification/dut HumaDut'
    fi
    if [[ $scope != library ]]; then
        echo '-Q verification/ptw HumaPtw'
        echo '-Q proof Huma'
    fi
    echo '-arg -w -arg -notation-incompatible-prefix,-deprecated-from-Coq'
    sed 's|^|VerilRocq/|' library.list
    # VerilRocq emits these two notation files as Load fragments. They
    # are elaborated in both circuit and verification modules by Load.
    sed -e '/^verification\/checker\/CheckerWithAction_Notation.v$/d' \
        -e '/^verification\/checker\/RiscvTrans_Notation.v$/d' local.list
} > "_CoqProject.$scope.tmp"
project="_CoqProject.$scope"
makefile="Makefile.$scope"
if ! cmp -s "$project.tmp" "$project"; then
    mv "$project.tmp" "$project"
fi
rocq --version
rocq makefile -f "$project" -docroot Huma -o "$makefile"
run_make() {
    make -k -j"${JOBS:-24}" -f "$makefile" TIMED="${TIMED-1}" "$1"
}
if [[ $scope == full ]]; then
    run_make all
    # The audit needs the compiled aggregate but can overlap kernel replay.
    # Join both jobs even after a failure, before releasing the build lock.
    # Optional Linux CPU affinity for the serial audit. Leave make and replay unrestricted.
    audit=(python3 "$root/scripts/huma_assumptions.py")
    if [[ -n ${HUMA_AUDIT_CPUS:-} ]]; then
        audit=(taskset -c "$HUMA_AUDIT_CPUS" "${audit[@]}")
    fi
    "${audit[@]}" &
    audit_pid=$!
    status=0
    if [[ $target == validate ]]; then
        if [[ ${HUMA_SERIAL:-0} == 1 ]]; then
            run_make validate || status=$?
        else
            if [[ ${HUMA_STAGE:-0} == 1 ]]; then
                python3 "$root/scripts/huma_stage.py" || status=$?
            else
                python3 "$root/scripts/huma_schedule.py" || status=$?
            fi
        fi
    fi
    wait "$audit_pid" || status=$?
    if ((status)); then exit "$status"; fi
else
    run_make "$target"
fi
# Don't report success if sources changed during compilation.
if [[ $scope == full ]]; then
    (cd "$root"; find proof verification -type f -name '*.v') | LC_ALL=C sort | diff - local.list
fi
changes=$(rsync -rcni --files-from=library.list "$root/build/VerilRocq/" VerilRocq/
          rsync -rcni --files-from=local.list "$root/" ./)
if [[ -n $changes ]]; then
    echo "Source changed during build: $changes" >&2
    exit 1
fi
sed 's|^build/VerilRocq/|VerilRocq/|' inputs.list | xargs -d '\n' sha256sum > "$scope.$target.sha256"
