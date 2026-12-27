#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rev=b5a3b5278a94698f34dfd29c178f47d0a988b870
if [[ ${1:-} == --check-remote ]]; then
    test "$(git ls-remote --exit-code https://github.com/tututugege/AI-Huma-rtl.git refs/heads/rv32-legacy | cut -f1)" = "$rev"
fi
if ! git cat-file -e "$rev^{commit}" 2>/dev/null; then
    git fetch --no-tags https://github.com/tututugege/AI-Huma-rtl.git "$rev"
fi
mkdir -p build
stage=$(mktemp -d build/rv32.XXXXXXXX)
trap 'rm -rf "$stage"' EXIT
git archive "$rev" rtl scripts tb spec | tar -x -C "$stage"
if [[ -d build/rv32 ]]; then
    for d in rtl scripts tb spec; do diff -qr "$stage/$d" "build/rv32/$d"; done
else
    mv "$stage" build/rv32
fi
echo "RV32 source verified at $rev"
