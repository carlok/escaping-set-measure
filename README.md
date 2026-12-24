# The measure of escaping sets

The escaping set I(f) consists of the points whose iterates under f tend to infinity. When does it have Lebesgue measure zero? The paper here answers this for Zorich maps, which are the analogue of the exponential function in higher dimensions, and gives a weaker result for sums of exponentials.

**Paper:** [PDF](paper/escaping-measure.pdf), [source](paper/escaping-measure.tex). C. Perassi, *The measure of the escaping set of Zorich maps and of sums of exponentials*, December 2026.

**Theorem A on Prove2Me:** [statement and accepted proof](https://prove2.me/theorems/c9a704f9-7378-5da4-99fb-751ae5938827), with the [definition of a Zorich map](https://prove2.me/theorems/88fdc4a9-5f82-5ff8-8e83-349e1ca2d1a9).

## The results

- **Theorem A.** Let F be a Zorich map of ℝᵈ, d ≥ 2, let A be an invertible linear map and b a vector, and let f = A∘F + b. Then there is a number R such that liminf |fᵏ(x)| ≤ R for almost every x. In particular I(f) has measure zero.
- **Corollary 1.1.** For large a, almost every point of ℝᵈ is attracted by the attracting fixed point of F − (0, …, 0, a).
- **Theorem B.** Let f be a sum of q exponentials a·e^(bz) that tends to 0 in some sector. Then log |fⁿ(z)| = O(qⁿ) for almost every z in I(f). In particular the fast escaping set A(f) has measure zero.
- **Theorem C.** The general form of Theorem A, for maps eᵗH(x) + b with H periodic. H need not be continuous.

Both questions come from the survey of W. Bergweiler and L. Rempe, *The escaping set in transcendental dynamics* ([arXiv:2507.11370](https://arxiv.org/abs/2507.11370)):

- **Question 10.4:** does I(λF) have measure zero for every Zorich map F and every real λ ≠ 0? Yes, by Theorem A.
- **Question 9.17:** if a sum of exponentials tends to 0 in some sector, does I(f) have measure zero, or at least A(f)? Theorem B gives the statement about A(f). The one about I(f) stays open.

## Critical values that fall into the sector

Section 3.5 of the paper gives a short proof of the results below, using Koebe's theorems. The Lean proofs take a longer route that avoids them.

- **`theorem_D_prime`** ([statement](lean/Theorems/ExpSum_Critical.lean), [proof](lean/Solutions/ExpSum/TheoremD.lean)). Let f be a sum of exponentials that tends to 0 in some sector, and let Λ(w) = maxⱼ |aⱼ e^(bⱼw)|. Suppose that there are m > 0, M and L such that Λ(f(w)) ≤ M whenever Λ(w) ≥ L and |f′(w)| < m Λ(w). Then I(f) has measure zero. The proof does not use Koebe's theorem: on the set of points whose orbits stay large, |f′| is large, so f is injective with bounded distortion on discs of a fixed radius, and the pulled-back discs keep their shape.
- **`family_critical`** ([`CriticalFamily.lean`](lean/Solutions/ExpSum/CriticalFamily.lean)). There is a constant λ₀ such that for every μ with Re μ > 0 and Re((1 + 2πi)μ) > 0, the function μλ₀(eᶻ + e^((1+2πi)z)) has the critical values −μe^(r+k), k = 0, 1, 2, …, for a real constant r. These are unbounded, so the function is not in the Eremenko–Lyubich class B. Its escaping set has measure zero.

- **`two_terms`** ([statement](lean/Theorems/ExpSum_TwoTerms.lean), [proof](lean/Solutions/ExpSum/TwoTerms.lean)). Let f(z) = a₁e^(b₁z) + a₂e^(b₂z) with a₁, a₂ ≠ 0 and b₁ ≠ b₂. Suppose that f has a critical value v with Re(b₁v) < 0 and Re(b₂v) < 0, and that Re(b₁/(b₂ − b₁)) is an integer. Then I(f) has measure zero. The example above meets these hypotheses (`two_terms_example`). All critical values are then positive multiples of v (`crit_val` in [SectorExamples.lean](lean/Solutions/ExpSum/SectorExamples.lean)). One remark is not in Lean: when b₁ and b₂ are not real multiples of each other, the critical values are unbounded, so f is not in class B.
- **`critical_sector`** ([statement](lean/Theorems/ExpSum_CriticalSector.lean), [proof](lean/Solutions/ExpSum/CriticalSector.lean)). Any number of terms. Let f tend to 0 in a sector, and suppose that there are δ, κ > 0 and L such that every critical point c with Λ(c) ≥ L satisfies |f(c)| ≥ κΛ(c) and Re(b_j f(c)) ≤ −δ|f(c)| for all j. In words: the large critical values lie in a closed subsector of the sector where all terms decay, and they are not much smaller than the terms. Then I(f) has measure zero. The proof shows that this hypothesis implies the one of `theorem_D_prime`. Near a point w where |f′(w)| is small compared with Λ(w) there is a critical point. It is found with the quantitative open mapping theorem of Mathlib, uniformly over the compact set of normalised coefficient vectors, so no Hurwitz theorem is needed. The hypothesis is not empty. For two terms, |f(c)| ≥ κΛ(c) holds at every critical point with κ = |1 − b₁/b₂|/(1 + |b₁/b₂|), and the hypotheses of `two_terms` imply the one of `critical_sector` (`hyp_two_terms`). So `two_terms` is a special case (`two_terms_via_sector`), and `critical_sector_example` checks the hypothesis for the example above. `critical_sector_dir` replaces the sector by a single direction θ₀ with Re(b_j e^{iθ₀}) < 0 for all j (`tendsto_of_dir`). All of this is in [SectorExamples.lean](lean/Solutions/ExpSum/SectorExamples.lean).

For these functions the part of Question 9.17 about I(f) has the answer yes. In general it stays open, already for two terms when Re(b₁/(b₂ − b₁)) is not an integer: then the critical values lie on several rays, or their directions are dense.

## Slowly growing functions

**Note:** [PDF](paper/slow-growth.pdf), [source](paper/slow-growth.tex).

**On Prove2Me**, statement and accepted proof: [for I(f)](https://prove2.me/theorems/798ae7c0-efdd-5228-8af8-35c2caf20df2), [for Q(f) and A(f)](https://prove2.me/theorems/734e1f88-2420-5b88-8277-9cb6c5119b1d).

The theorem goes the other way: here the escaping set is large. Let f be entire and not a polynomial, with |f(z)| ≤ exp((log |z|)ᵇ) for all large |z|. Then the points of 1 < |z| < e^S that do not escape have logarithmic area O(log S), while the whole annulus has 2πS. So I(f) has infinite logarithmic area, and positive area. There is no hypothesis on the zeros of f.

- **In Lean, for I(f):** the statement above ([statement](lean/Theorems/SlowGrowth_Main.lean), [proof](lean/Solutions/SlowGrowth/TheoremS.lean)). The example Σ 2^(−n²) zⁿ is checked to satisfy the hypotheses.
- **In Lean, for faster escape:** the same bound for the quite fast escaping set Q(f), the bound O((log S)³) for the fast escaping set A(f), and Hausdorff dimension 2 for A(f) ([definitions](lean/Definitions/Def_FastEscaping.lean), [statement](lean/Theorems/SlowGrowth_Fast.lean), [proof](lean/Solutions/SlowGrowth/TheoremF.lean)). There is one [outline](lean/SLOW_GROWTH.md) for both proofs.
- **On paper only:** the statements about the Julia set.

This gives a growth rate as asked for in Questions 9.10 and 9.19 of the survey. By Bergweiler and Cui ([arXiv:2612.04909](https://arxiv.org/abs/2612.04909)), (log r)ᵇ cannot be replaced by r^ρ for any ρ > 0.

## Lean

All results above, except those marked as on paper only, are proved in Lean 4 with Mathlib, with the standard axioms only. The statements are in separate files: [Theorem A](lean/Theorems/ZorichMap_Main.lean), [Corollary 1.1](lean/Theorems/ZorichMap_Attractor.lean) and [Theorem B](lean/Theorems/ExpSum_Main.lean). The case A = λ·id, b = 0, which is Question 10.4, is `question_10_4` in [`TheoremA.lean`](lean/Solutions/Zorich/TheoremA.lean). It is also checked that the exponential map satisfies the definition of a Zorich map for d = 2, and that Theorem B applies to 2eᶻ cos z. The remarks in the paper are not formalised. See [`lean/README.md`](lean/README.md) for the files.

To build the Lean files:

```bash
cd lean && lake exe cache get && lake build
```

To build the paper, run `latexmk -pdf escaping-measure.tex slow-growth.tex` in `paper/`.

## Status

No human expert has checked the paper. Two Claude instances refereed an earlier version, separately. They found no error in the theorems or their proofs, and their corrections are in the text. They worked in the same environment in which the paper was written, so they were not fully blind. The last step of the proof of Theorem B (Lemmas 3.3 and 3.5) was found later, during the formalisation, and replaces a longer argument. It is proved in Lean, and two more Claude instances have refereed it separately and found no error. Section 3.5 was added last: two others refereed an earlier version and found the statements correct, and the proof of its first proposition was rewritten afterwards. Remark 2.1 has not been refereed.

The note on slowly growing functions was refereed separately by two other Claude instances, who found no error beyond the order of some constants. The Lean proofs came later and are simplified ones, so they have not read them.

No earlier answers to these questions were found in the sources read. Corrections are welcome as issues.

## Authorship

The mathematics, the text and the Lean files were produced by Claude (Anthropic), in a session directed by Carlo Perassi. The last section of the paper says so too.

**Licence.** Apache-2.0.
