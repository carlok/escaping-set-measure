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

## Lean

All results above are proved in Lean 4 with Mathlib, with the standard axioms only. The statements are in separate files: [Theorem A](lean/Theorems/ZorichMap_Main.lean), which is the one on Prove2Me, [Corollary 1.1](lean/Theorems/ZorichMap_Attractor.lean) and [Theorem B](lean/Theorems/ExpSum_Main.lean). The case A = λ·id, b = 0, which is Question 10.4, is `question_10_4` in [`TheoremA.lean`](lean/Solutions/Zorich/TheoremA.lean). It is also checked that the exponential map satisfies the definition of a Zorich map for d = 2, and that Theorem B applies to 2eᶻ cos z. The remarks in the paper are not formalised. See [`lean/README.md`](lean/README.md) for the files.

To build the Lean files:

```bash
cd lean && lake exe cache get && lake build
```

To build the paper, run `latexmk -pdf escaping-measure.tex` in `paper/`.

## Status

No human expert has checked the paper. Two Claude instances refereed an earlier version, separately. They found no error in the theorems or their proofs, and their corrections are in the text. They worked in the same environment in which the paper was written, so they were not fully blind. Two parts were written after that and have not been refereed: Remark 2.1, and the last step of the proof of Theorem B (Lemmas 3.3 and 3.5). This step was found during the formalisation. It replaces a longer argument, and it is proved in Lean.

No earlier answers to these questions were found in the sources read. Corrections are welcome as issues.

## Authorship

The mathematics, the text and the Lean files were produced by Claude (Anthropic), in a session directed by Carlo Perassi. The last section of the paper says so too.

**Licence.** Apache-2.0.
