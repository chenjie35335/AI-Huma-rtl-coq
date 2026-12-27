#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONPATH="$PWD/build/huma_deps${PYTHONPATH:+:$PYTHONPATH}"
"${PYTHON:-python3.11}" "${VERILROCQ_LAB:-../verilrocq-lab}/generation/generate.py" \
    --custom scripts/huma_checker.py --source-dir verification/reference \
    --out build/huma_checker \
    --rocq-out verification/checker --emit-rocq --reset reset --reset-active 1
# Goals.v is an upstream exercise template with Admitted declarations.
# Keep it alongside the manifests, outside both proof and circuit libraries.
mv verification/checker/Goals.v build/huma_checker/rocq/Goals.v
# Binary identifiers avoid quadratic elaboration of large unary numerals in
# the settled-signal tables, with definitionally identical nat values.
sed -E -i 's/\b([0-9]{3,})%nat\b/(N.to_nat \1%N)/g' verification/checker/{CheckerWithAction,RiscvTrans}_Verification.v
