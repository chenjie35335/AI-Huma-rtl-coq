#!/usr/bin/env bash
# Source from the project root. Never mix .vo files across releases.
set -euo pipefail
switch="$PWD/build/rocq9/opam/verilrocq-9.0"
if [[ -x "$switch/bin/rocq" ]]; then
    export PATH="$switch/bin:$PATH"
    export OCAMLPATH="$switch/lib"
fi
if ! command -v rocq >/dev/null || ! rocq --version | grep -Fq '9.0.1'; then
    echo 'VerilRocq requires Rocq 9.0.1. Run scripts/huma_install9.sh or activate the matching switch.' >&2
    exit 1
fi
