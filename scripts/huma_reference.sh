#!/usr/bin/env bash
# Rebuild from an immutable source archive, leaving the user checkout alone.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
out="$root/verification/reference"
src=${CHIRVFORMAL:-"$root/../nutshell-coq/riscv-spec-core"}
src=$(cd "$src" && pwd)
rev=387e40a7c04a5a82db299235b5102fbceba3831a
if [[ ${1:-} == --check-remote ]]; then
    tip=$(git ls-remote --exit-code https://github.com/iscas-tis/riscv-spec-core.git refs/heads/nut-proof | cut -f1)
    [[ $tip == "$rev" ]] || { echo "nut-proof has moved to $tip" >&2; exit 1; }
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$src" archive "$rev" | tar -x -C "$work"
patch --batch --fuzz=0 -d "$work" -p1 < "$out/sv32.patch"
cp "$out/EmitHuma.scala" "$work/src/main/scala/"
# Existing sbt 1.8.2 classpath cache can be reused without writing to ~/.sbt.
deps="$src/target/streams/compile/dependencyClasspath/_global/streams/export"
scala="$HOME/.sbt/boot/scala-2.12.17/lib"
plugin="$HOME/.cache/coursier/v1/https/repo1.maven.org/maven2/edu/berkeley/cs/chisel3-plugin_2.12.17/3.6.0/chisel3-plugin_2.12.17-3.6.0.jar"
cd "$work"
if [[ -f "$deps" && -f "$scala/scala-compiler.jar" && -f "$plugin" ]] && grep -q 'chisel3_2.12-3.6.0.jar' "$deps"; then
    classpath=$(cat "$deps")
    mkdir classes
    mapfile -t sources < <(find src/main/scala -name '*.scala' | LC_ALL=C sort)
    java -XX:ActiveProcessorCount=8 -cp "$scala/*" scala.tools.nsc.Main \
        -classpath "$classpath" -Xplugin:"$plugin" -language:reflectiveCalls -Xcheckinit \
        -d classes "${sources[@]}"
    java -XX:ActiveProcessorCount=8 -Xss16m -cp "classes:$classpath" EmitHuma
else
    sbt -batch -J-Xss16m 'runMain EmitHuma'
fi
if [[ $(grep -c '^  *assert(' generated/CheckerWithAction.sv) != 71 ]]; then
    echo "Unexpected number of checker assertions" >&2
    exit 1
fi
if ! cmp -s generated/CheckerWithAction.sv "$out/CheckerWithAction.sv"; then
    cp generated/CheckerWithAction.sv "$out/"
fi
sha256sum "$out/CheckerWithAction.sv"
