#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OPAMROOT="$PWD/build/rocq9/opam" OPAMJOBS="${JOBS:-24}"
mkdir -p build/rocq9
if [[ ! -f "$OPAMROOT/config" ]]; then opam init --bare --no-setup --yes; fi
if ! opam switch list --short | grep -Fxq verilrocq-9.0; then
    opam switch create verilrocq-9.0 ocaml-base-compiler.4.14.4 --yes
fi
opam install --switch=verilrocq-9.0 ocaml-base-compiler.4.14.4 coq.9.0.1 -y
source scripts/huma_rocq9.sh
rocq --version
