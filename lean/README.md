# Lean files

Lean v4.37.1 with Mathlib v4.37.1 (`58f6e1ab`). The proofs on Prove2Me were accepted with Lean v4.33.1 and Mathlib `0df444a3`, the version it uses. The namespaces are `ZorichMap`, `ExpSum` and `SlowGrowth`. For Zorich maps the space ℝᵈ is `(ι → ℝ) × ℝ` with a finite index type `ι`, so d = |ι| + 1, and the norm is the maximum norm.

| File | Content | `sorry` |
|---|---|---|
| `Definitions/Def_ZorichMap.lean` | `IsZorichMap ρ h F`: F is the Zorich map built from the bi-Lipschitz map h | none |
| `Theorems/ZorichMap_Main.lean` | the statement of Theorem A, as posted on Prove2Me | its proof |
| `Solutions/Zorich/TheoremA.lean` | Theorem A with that statement (`theorem_A`), and Question 10.4 of the survey (`question_10_4`) | none |
| `Theorems/ZorichMap_Attractor.lean`, `Solutions/Zorich/Corollary.lean` | the statement of Corollary 1.1, and its proof (`corollary_1_1`) | only the statement |
| `Definitions/Def_ExpSum.lean` | `expSum`, `sector`, `maxMod`, `fastEscaping`: the terms used in Theorem B | none |
| `Theorems/ExpSum_Main.lean`, `Solutions/ExpSum/TheoremB.lean` | the statement of Theorem B, and its proof (`theorem_B`) | only the statement |
| `Solutions/Zorich/Lattice.lean` | an averaged bound for sums of 1/(1 + y²) over a shifted lattice (Lemma 2.3 of the paper) | none |
| `Solutions/Zorich/Sieve.lean`, `Sieve2.lean` | the large sieve type inequality (Lemma 2.4) | none |
| `Solutions/Zorich/Torus.lean`, `Equi.lean`, `Equi2.lean` | equidistribution on average (Proposition 2.6) | none |
| `Solutions/Zorich/Recursion.lean` | the elementary recursion for the volume | none |
| `Solutions/Zorich/Transfer.lean` | the hypotheses of Theorem C (`Data`), and the transfer inequality (Lemma 2.7) | none |
| `Solutions/Zorich/Main.lean` | the volume is finite, and then zero: Theorem C (`Data.null`) | none |
| `Solutions/Zorich/Density.lean` | the direction of A∘h has bounded density | none |
| `Solutions/Zorich/ZorichMap.lean` | periodicity, continuity and null preimages for Zorich maps | none |
| `Solutions/Zorich/Final.lean` | the two parts of Theorem A | none |
| `Solutions/Zorich/Basin.lean` | the attracting fixed point of F − (0, …, 0, a), and Corollary 1.1 | none |
| `Solutions/Zorich/Example.lean` | for d = 2 the exponential map satisfies `IsZorichMap`; so I(l·eᶻ + b) is a null set for all complex l ≠ 0 and b (known, Eremenko and Lyubich) | none |
| `Solutions/ExpSum/Divided.lean` | exponential sums on small discs: Taylor coefficients and divided differences ((3.4) and (3.5) of the paper) | none |
| `Solutions/ExpSum/Area.lean` | separated points and discs; the change of variables with multiplicity | none |
| `Solutions/ExpSum/Preimage.lean` | sublevel sets, valence, and preimages of small sets with the exponent 1/q (Lemma 3.3) | none |
| `Solutions/ExpSum/Family.lean` | strips, cones and estimates on large discs (parts of Section 3.1) | none |
| `Solutions/ExpSum/Density.lean` | the set of points that stay large has small density (Proposition 3.2) | none |
| `Solutions/ExpSum/Pullback.lean` | one iterate at a time (Lemma 3.5), and the bound O(qⁿ) for q ≥ 2 | none |
| `Solutions/ExpSum/Example.lean` | Theorem B applies to 2eᶻ cos z, and radii R₀ as in the definition of A(f) exist | none |
| `Solutions/ExpSum/CriticalValues.lean` | Proposition 3.7, normalised form: if f′(w) has modulus at least mΛ(w) whenever Λ(w) ≥ L and Λ(f(w)) > M, then I(f) is a null set (`escaping_null_of_small_deriv`); the proof needs no Koebe theorem | none |
| `Theorems/ExpSum_Critical.lean`, `Solutions/ExpSum/TheoremD.lean` | Proposition 3.7: the same for every sum of exponentials which tends to 0 in a sector, without normalisation (`theorem_D_prime`) | only the statement |
| `Solutions/ExpSum/CriticalExample.lean` | example after Corollary 3.9: λ(eᶻ + e^{(1+2πi)z}) with λ chosen so that its critical values −e^{c+k} lie on the negative real axis; they are unbounded, so f is not in class B, and I(f) is a null set (`example_critical`) | none |
| `Solutions/ExpSum/CriticalFamily.lean` | example after Corollary 3.9: the same for μλ(eᶻ + e^{(1+2πi)z}) for all μ with Re μ > 0 and Re((1+2πi)μ) > 0, an open sector of multipliers (`family_critical`) | none |
| `Theorems/ExpSum_TwoTerms.lean`, `Solutions/ExpSum/TwoTerms.lean` | Corollary 3.9: two terms a₁e^{b₁z} + a₂e^{b₂z} with a critical value v such that Re(b₁v) < 0, Re(b₂v) < 0 and Re(b₁/(b₂ − b₁)) ∈ ℤ have a null escaping set (`two_terms`, statement `escaping_null_two_terms`); `two_terms_example` checks that the example above meets the hypotheses | none |
| `Theorems/ExpSum_CriticalSector.lean`, `Solutions/ExpSum/CriticalSector.lean` | Corollary 3.8: any number of terms. If every critical point c with large Λ(c) has \|f(c)\| ≥ κΛ(c) and Re(b_j f(c)) ≤ −δ\|f(c)\| for all j, then I(f) is a null set (`critical_sector`, statement `escaping_null_of_critical_sector`). The critical points near points where \|f′\| is small come from the quantitative open mapping theorem, uniformly over the compact set of normalised coefficients (`exists_zero_uniform`); no Hurwitz theorem is needed | none |
| `Solutions/ExpSum/SectorExamples.lean` | Corollaries 3.8 and 3.9: the hypothesis of `critical_sector` is met. `tendsto_of_dir`: if Re(b_j e^{iθ₀}) < 0 for all j, f tends to 0 in a sector around θ₀; `critical_sector_dir` uses this direction in place of the sector. For two terms: `crit_val` (critical values are positive multiples of each other when Re(b₁/(b₂ − b₁)) ∈ ℤ), `hyp_two_terms`, `two_terms_via_sector`, `critical_sector_example` | none |
| `Theorems/SlowGrowth_Main.lean`, `Solutions/SlowGrowth/TheoremS.lean` | slowly growing entire functions: the points that do not escape have logarithmic area O(log S), and I(f) has infinite logarithmic area and positive area (`theorem_S`) | only the statement |
| `Definitions/Def_FastEscaping.lean` | `maxMod`, `quiteFastEscapingSet`, `fastEscapingSet`: the sets Q(f) and A(f) | none |
| `Theorems/SlowGrowth_Fast.lean`, `Solutions/SlowGrowth/TheoremF.lean` | the same for Q(f), with O(log S), and for A(f), with O((log S)³); A(f) has Hausdorff dimension 2; A(f) ⊆ Q(f) ⊆ I(f) (`theorem_F`) | only the statement |
| `Solutions/SlowGrowth/*.lean` | both proofs, step by step as in [`SLOW_GROWTH.md`](SLOW_GROWTH.md) | none |
| `Solutions/SlowGrowth/Example.lean` | Σ 2^(−n²) zⁿ satisfies the hypotheses (`theta_escaping_pos`) | none |

`Audit.lean` prints the axioms of the main theorems: `propext`, `Classical.choice` and `Quot.sound`. `check-statements.sh` checks that `theorem_A`, `corollary_1_1`, `theorem_B`, `theorem_D_prime`, `two_terms`, `critical_sector`, `theorem_S` and `theorem_F` prove exactly the statements in `Theorems/`.

In Theorem B the hypothesis b_j ≠ 0 of the paper is not needed, since it follows from f → 0 in the sector.

Not formalised: the remarks, and the existence of bi-Lipschitz maps from the cube onto the half-sphere for d ≥ 3, which is standard.
