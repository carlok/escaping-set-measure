import Solutions.Zorich.TheoremA
import Solutions.Zorich.Corollary
import Solutions.Zorich.Example
import Solutions.ExpSum.Example
import Solutions.ExpSum.CriticalExample
import Solutions.ExpSum.CriticalFamily
import Solutions.ExpSum.TwoTerms
import Solutions.ExpSum.CriticalSector
import Solutions.ExpSum.SectorExamples
import Solutions.ExpSum.TheoremD
import Solutions.SlowGrowth.TheoremS
import Solutions.SlowGrowth.TheoremF
import Solutions.SlowGrowth.Example

/-! Axioms of the main proved statements. Run `lake env lean Audit.lean`. Every line should list only
`propext`, `Classical.choice` and `Quot.sound`. -/

#print axioms ZorichMap.theorem_A
#print axioms ZorichMap.question_10_4
#print axioms ZorichMap.corollary_1_1
#print axioms ZorichMap.Data.null
#print axioms ZorichMap.isZorichMap_exp
#print axioms ZorichMap.escaping_null_exp
#print axioms ExpSum.theorem_B
#print axioms ExpSum.example_exp_cos
#print axioms ExpSum.escaping_null_of_small_deriv
#print axioms ExpSum.theorem_D_prime
#print axioms ExpSum.CritEx.example_critical
#print axioms ExpSum.CritEx.family_critical
#print axioms ExpSum.TwoTerms.two_terms
#print axioms ExpSum.TwoTerms.two_terms_example
#print axioms ExpSum.critical_sector
#print axioms ExpSum.critical_sector_dir
#print axioms ExpSum.TwoTerms.two_terms_via_sector
#print axioms ExpSum.TwoTerms.critical_sector_example
#print axioms SlowGrowth.theorem_S
#print axioms SlowGrowth.theta_escaping_pos
#print axioms SlowGrowth.theorem_F
