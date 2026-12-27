#!/usr/bin/env bash
# VerilRocq 809e8ed, library closure of verilrocq-lab's verification/template.
# Run directly for a library-only build or source from huma_prove.sh.
set -euo pipefail

prepare_huma_rocqlib() {
    local dest="$1" rev=809e8ed832e46dc6d1a67b164f1663c4aec5e5af
    if [[ ! -e build/VerilRocq ]]; then
        git clone --no-checkout https://github.com/verilog-proof/VerilRocq.git build/VerilRocq
        git -C build/VerilRocq checkout --detach "$rev"
    fi
    if [[ $(git -C build/VerilRocq rev-parse HEAD) != "$rev" ]]; then
        echo "Expected build/VerilRocq at $rev. Retaining the existing checkout." >&2
        exit 1
    fi
    if [[ ! -e build/VerilRocq/dep/coqutil/.git ]]; then
        git -C build/VerilRocq -c url.https://github.com/.insteadOf=git@github.com: submodule update --init dep/coqutil
    fi
    if [[ $(git -C build/VerilRocq/dep/coqutil rev-parse HEAD) != "$(git -C build/VerilRocq rev-parse HEAD:dep/coqutil)" ]]; then
        echo 'Unexpected dep/coqutil revision.' >&2
        exit 1
    fi
    mkdir -p "$dest/VerilRocq"
    {
        printf '%s\n' dep/coqutil/src/coqutil/Z/{Lia,bitblast,ZLib,div_mod_to_equations,BitOps}.v
        printf '%s\n' src/Lib/{Common,SZ,HMap,Tactics,Lib}.v
        printf '%s\n' src/Lang/{Syntax,Analysis,Semantics,ModuleTrs,Lang}.v
        printf '%s\n' src/Lang/Equiv/{Standard,UpdGraph,TrsProc,ModuleBridge}.v
    } > "$dest/library.list"
    rsync -rc --files-from="$dest/library.list" build/VerilRocq/ "$dest/VerilRocq/"
}

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then
    cd "$(dirname "$0")/.."
    exec scripts/huma_prove.sh --library "${1:-all}"
fi
