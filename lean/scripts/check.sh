#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1:-} = --test ]]; then
    exec python3 -B scripts/audit.py --test
fi
(cd .. && sha256sum --check lean/FROZEN_STATEMENTS_SHA256SUMS)
python3 -B scripts/audit.py --scan
if [[ ! -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
lake --no-cache build
python3 -B scripts/audit.py
echo "PASS Lean build and axiom audit"
