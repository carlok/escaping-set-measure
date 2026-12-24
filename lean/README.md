# Lean files

Lean v4.33.1 with Mathlib `0df444a3`, the version Prove2Me uses. The namespace is `ZorichMap`. The space ℝᵈ is `(ι → ℝ) × ℝ` with a finite index type `ι`, so d = |ι| + 1, and the norm is the maximum norm.

| File | Content | `sorry` |
|---|---|---|
| `Definitions/Def_ZorichMap.lean` | `IsZorichMap ρ h F`: F is the Zorich map built from the bi-Lipschitz map h | none |
| `Theorems/ZorichMap_Main.lean` | the statement of Theorem A, as posted on Prove2Me | its proof |
| `Solutions/Zorich/TheoremA.lean` | Theorem A with that statement (`theorem_A`), and Question 10.4 of the survey (`question_10_4`) | none |
| `Solutions/Zorich/Lattice.lean` | an averaged bound for sums of 1/(1 + y²) over a shifted lattice (Lemma 2.3 of the paper) | none |
| `Solutions/Zorich/Sieve.lean`, `Sieve2.lean` | the large sieve type inequality (Lemma 2.4) | none |
| `Solutions/Zorich/Torus.lean`, `Equi.lean`, `Equi2.lean` | equidistribution on average (Proposition 2.6) | none |
| `Solutions/Zorich/Recursion.lean` | the elementary recursion for the volume | none |
| `Solutions/Zorich/Transfer.lean` | the hypotheses of Theorem C (`Data`), and the transfer inequality (Lemma 2.7) | none |
| `Solutions/Zorich/Main.lean` | the volume is finite, and then zero: Theorem C (`Data.null`) | none |
| `Solutions/Zorich/Density.lean` | the direction of A∘h has bounded density | none |
| `Solutions/Zorich/ZorichMap.lean` | periodicity, continuity and null preimages for Zorich maps | none |
| `Solutions/Zorich/Final.lean` | the two parts of Theorem A | none |
| `Solutions/Zorich/Example.lean` | for d = 2 the exponential map satisfies `IsZorichMap`; so I(l·eᶻ + b) is a null set for all complex l ≠ 0 and b (known, Eremenko and Lyubich) | none |

`Audit.lean` prints the axioms of the main theorems: `propext`, `Classical.choice` and `Quot.sound`. `check-statements.sh` checks that `theorem_A` proves exactly the statement in `Theorems/`.

Not formalised: Corollary 1.1, Theorem B, the remarks, and the existence of bi-Lipschitz maps from the cube onto the half-sphere for d ≥ 3, which is standard.
