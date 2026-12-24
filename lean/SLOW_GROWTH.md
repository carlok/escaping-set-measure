# Slow growth: outline of the Lean proof

Statement: [`Theorems/SlowGrowth_Main.lean`](Theorems/SlowGrowth_Main.lean). Proof: [`Solutions/SlowGrowth/`](Solutions/SlowGrowth/), final theorem `theorem_S`.

| Step | File |
|---|---|
| 1 | `Divide`, `Growth`, `Factor` |
| 2 | `Kernel`, `Markov` |
| 3 | `Counts`, `Point` |
| 4 | `Valence` |
| 5 | `Bad` |
| 6 | `Weighted`, `Pull` |
| 7 | `Iterate`, `Core` |
| Translation, final statement | `Main`, `TheoremS` |
| Example Σ 2^(−n²) zⁿ | `Example` |

Not in Lean: the statements about Q(f), A(f), J(f) and the Hausdorff dimension.

Target. Let f be entire and not a polynomial, with |f(z)| ≤ exp((log|z|)^b) for large |z|. Then the escaping set
I(f) has infinite logarithmic area. In particular it has positive Lebesgue measure.

Reduction. Some a has f(a) ≠ a. After conjugation with the translation by a, f(0) ≠ 0. The growth bound survives with a larger b.
We may take b to be a natural number.

Notation. Zeros a_i (i ∈ ι, with multiplicity), Σ 1/|a_i| < ∞, ι infinite. Shell S_s = {e^s ≤ |z| < e^{s+1}}, s ∈ ℕ.
la = logarithmic area, la(S_s) = 2π.
- n(s) = #{i : |a_i| ≤ e^s}
- T(s) = Σ min(1, e^s/|a_i|)
- Φ(s) = log|f(0)| + Σ log(1 + e^s/|a_i|)
All three are at most polynomial in s.

1. **Factor.** f(z) = f(0) ∏ (1 − z/a_i). Divide out the zeros in |z| ≤ ρ; the quotient g is zero-free there and at most
   M(4ρ). Borel–Carathéodory for log g gives g(z) → f(0), because log M(4ρ)/ρ → 0. No Hadamard factorisation theorem is needed.
2. **Kernel.** ∫_{|z|<ρ} |z − a|⁻¹ ≤ 3πρ. So G_s(z) = Σ_{local} e^s/|z − a_i| (local: s−2 < log|a_i| ≤ s+4, L(s) of them)
   has mean at most C·L(s) on S_s.
3. **Pointwise.** On S_s: log|f(z)| ≥ Φ(s) − C·T(s+4) − C·G_s(z), and |zf′/f| ≥ 0.8·n(s−2) − 0.06·T(s+4) − C·G_s(z).
4. **Valence.** By 2 and 3 there is z₀ ∈ S_s with log|f(z₀)| ≥ Φ(s) − C·T(s+4). Jensen's count around z₀, or around a zero
   of f, gives: every value is taken at most C·T(s+4) times in |z| ≤ e^{s+1}.
5. **Bad set W.** In S_s, W consists of the z with |f(z)| < 2|z| or |zf′/f| < c·T(s+4).
   - n(s−2) < T(s+4)/2 forces T(s+4) ≥ 1.15·T(s−3), so 2π ≤ C(log T(s+4) − log T(s−3)).
   - Otherwise the derivative fails on a set of la ≤ C·L/T(s+4) ≤ C(log n(s+4) − log n(s−2)).
   - The pits have la ≤ C·T(s+4)/Φ(s), and Φ(s+5) − Φ(s) ≥ c·T(s+4), so la ≤ C(log Φ(s+5) − log Φ(s)).
   All three telescope: la(W ∩ {e^{s₀} ≤ |z| < e^S}) ≤ C(1 + log S). No counting of shells is needed.
6. **Pullback.** Group shells by 2^k ≤ T(s+4) < 2^{k+1}. Then la(f⁻¹(E) ∖ W, |z| ≥ e^{s₀}) ≤ κ·la(E) with
   κ ≤ C·Σ_{k ≥ k₀} 2^{−k} → 0 as s₀ → ∞.
7. **Iteration.** If z does not escape and z ∉ W, some first f^j(z) is in W, with log|f^j(z)| ≤ S^{b^j} when |z| < e^S. So the
   non-escaping points up to e^S have la ≤ Σ_j κ^j C(1 + b^j log S) = O(log S) once κb ≤ 1/2, while the annulus has 2πS.

Compared with the [paper proof](../paper/slow-growth.pdf): first moments replace the weak-L² bound (step 5, second item) and the exponential pit
bound (third item), and telescoping replaces the two counts. The result is the same, O(log S).
