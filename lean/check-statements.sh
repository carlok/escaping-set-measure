#!/bin/sh
# Check that the proof proves exactly the statement in Theorems/, with standard axioms only.
# Uses lean-gate from https://github.com/carlok/lean-proof-guard. Run from this directory after
# `lake build`:  sh check-statements.sh path/to/lean-proof-guard/src/lean_proof_guard/gate.py
set -eu
gate=${1:?usage: sh check-statements.sh path/to/gate.py}
python3 "$gate" --project . --no-stubs \
  --allow-import Mathlib --allow-import Definitions --allow-import Solutions \
  --lean-option autoImplicit=false \
  --proof Solutions/Zorich/TheoremA.lean --stmt Theorems/ZorichMap_Main.lean \
  --decl ZorichMap.theorem_A --stmt-decl ZorichMap.escapingSet_null
