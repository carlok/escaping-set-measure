#!/bin/sh
# Check that the proofs prove exactly the statements in Theorems/, with standard axioms only.
# Uses lean-gate from https://github.com/carlok/lean-proof-guard. Run from this directory after
# `lake build`:  sh check-statements.sh path/to/lean-proof-guard/src/lean_proof_guard/gate.py
set -eu
gate=${1:?usage: sh check-statements.sh path/to/gate.py}

# check <proof file> <statement file> <proved theorem> <stated theorem>
check() {
  python3 "$gate" --project . --no-stubs \
    --allow-import Mathlib --allow-import Definitions --allow-import Solutions \
    --lean-option autoImplicit=false \
    --proof "$1" --stmt "$2" --decl "$3" --stmt-decl "$4"
}

check Solutions/Zorich/TheoremA.lean Theorems/ZorichMap_Main.lean \
  ZorichMap.theorem_A ZorichMap.escapingSet_null
check Solutions/Zorich/Corollary.lean Theorems/ZorichMap_Attractor.lean \
  ZorichMap.corollary_1_1 ZorichMap.ae_attracted
check Solutions/ExpSum/TheoremB.lean Theorems/ExpSum_Main.lean \
  ExpSum.theorem_B ExpSum.log_growth
check Solutions/ExpSum/TheoremD.lean Theorems/ExpSum_Critical.lean \
  ExpSum.theorem_D_prime ExpSum.escaping_null_of_deriv
check Solutions/ExpSum/TwoTerms.lean Theorems/ExpSum_TwoTerms.lean \
  ExpSum.TwoTerms.two_terms ExpSum.escaping_null_two_terms
check Solutions/ExpSum/CriticalSector.lean Theorems/ExpSum_CriticalSector.lean \
  ExpSum.critical_sector ExpSum.escaping_null_of_critical_sector
check Solutions/SlowGrowth/TheoremS.lean Theorems/SlowGrowth_Main.lean \
  SlowGrowth.theorem_S SlowGrowth.escaping_area_of_slow_growth
check Solutions/SlowGrowth/TheoremF.lean Theorems/SlowGrowth_Fast.lean \
  SlowGrowth.theorem_F SlowGrowth.fast_escaping_area_of_slow_growth
