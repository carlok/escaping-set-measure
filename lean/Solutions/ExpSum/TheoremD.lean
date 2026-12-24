import Mathlib
import Definitions.Def_ExpSum
import Solutions.ExpSum.TheoremB
import Solutions.ExpSum.CriticalValues

/-! Theorem D′ for sums of exponentials which tend to `0` in a sector: the normalised statement
`escaping_null_of_small_deriv` after a rotation, as in the proof of Theorem B. -/

open Complex Set Metric MeasureTheory Filter Bornology
open scoped ENNReal Topology

namespace ExpSum

variable {q : ℕ}

lemma norm_tr_rot (b a : Fin q → ℂ) {ω : ℂ} (hω : ‖ω‖ = 1) (w : ℂ) :
    ‖tr (fun j => b j * ω) (fun j => ω⁻¹ * a j) w‖ = ‖tr b a (ω * w)‖ := by
  have h : ∀ j, ‖tr (fun j => b j * ω) (fun j => ω⁻¹ * a j) w j‖ = ‖tr b a (ω * w) j‖ := fun j => by
    show ‖(ω⁻¹ * a j) * cexp ((b j * ω) * w)‖ = ‖a j * cexp (b j * (ω * w))‖
    rw [norm_mul, norm_mul, norm_mul, norm_inv, hω, inv_one, one_mul, mul_assoc]
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => (h j).le.trans (norm_le_pi_norm _ j))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => (h j).ge.trans (norm_le_pi_norm _ j))

lemma deriv_rot (b a : Fin q → ℂ) {ω : ℂ} (hω0 : ω ≠ 0) (w : ℂ) :
    deriv (es (fun j => b j * ω) (fun j => ω⁻¹ * a j)) w = deriv (es b a) (ω * w) := by
  rw [deriv_es, deriv_es]
  simp only [es]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show b j * ω * w = b j * (ω * w) by ring,
    show b j * ω * (ω⁻¹ * a j) = b j * a j by field_simp]

lemma es_rot (b a : Fin q → ℂ) {ω : ℂ} (hω0 : ω ≠ 0) (w : ℂ) :
    ω * es (fun j => b j * ω) (fun j => ω⁻¹ * a j) w = es b a (ω * w) := by
  simp only [es]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show b j * ω * w = b j * (ω * w) by ring, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hω0, one_mul]

/-- The rotation step: if every `Re (b_j e^{iθ₀})` is negative, then (H′) implies that the
escaping set is a null set. -/
lemma escaping_null_of_dir {a b : Fin q → ℂ} (ha : ∀ j, a j ≠ 0) (hb : Function.Injective b) (hq : 0 < q)
    {θ₀ : ℝ} (hre : ∀ j, (b j * cexp (θ₀ * I)).re < 0)
    (hH : ∃ m M L : ℝ, 0 < m ∧ ∀ w : ℂ, L ≤ ‖tr b a w‖ → ‖deriv (es b a) w‖ < m * ‖tr b a w‖ →
      ‖tr b a (es b a w)‖ ≤ M) :
    volume {z : ℂ | Tendsto (fun n : ℕ => ‖(es b a)^[n] z‖) atTop atTop} = 0 := by
  obtain ⟨m, M, L, hm, H⟩ := hH
  -- rotation
  set ω : ℂ := (Circle.exp (θ₀ + Real.pi) : ℂ) with hω
  have hωu : ω = -cexp (θ₀ * I) := by
    rw [hω, Circle.coe_exp]; push_cast; rw [add_mul, Complex.exp_add, exp_pi_mul_I]; ring
  have hωn : ‖ω‖ = 1 := Circle.norm_coe _
  have hω0 : ω ≠ 0 := norm_pos_iff.mp (by rw [hωn]; exact one_pos)
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j => (b j * ω).re
  have hβ0 : 0 < (b j₀ * ω).re := by rw [hωu, mul_neg, neg_re]; linarith [hre j₀]
  have hbinj : Function.Injective (fun j => b j * ω) := fun i j hij => hb (mul_right_cancel₀ hω0 hij)
  have hc'0 : (fun j => ω⁻¹ * a j) ≠ 0 :=
    Function.ne_iff.mpr ⟨j₀, mul_ne_zero (inv_ne_zero hω0) (ha j₀)⟩
  have H' : ∀ w, L ≤ ‖tr (fun j => b j * ω) (fun j => ω⁻¹ * a j) w‖ →
      ‖deriv (es (fun j => b j * ω) (fun j => ω⁻¹ * a j)) w‖ <
        m * ‖tr (fun j => b j * ω) (fun j => ω⁻¹ * a j) w‖ →
      ‖tr (fun j => b j * ω) (fun j => ω⁻¹ * a j) (es (fun j => b j * ω) (fun j => ω⁻¹ * a j) w)‖ ≤ M := by
    intro w h1 h2
    rw [norm_tr_rot b a hωn] at h1 h2 ⊢
    rw [deriv_rot b a hω0] at h2
    rw [es_rot b a hω0]
    exact H (ω * w) h1 h2
  have hnull := escaping_null_of_small_deriv hbinj hβ0 hj₀ hq hc'0 ⟨m, M, L, hm, H'⟩
  have h1 : ∀ᵐ z, ¬ Tendsto (fun n => ‖(es (fun j => b j * ω) (fun j => ω⁻¹ * a j))^[n] z‖) atTop atTop := by
    rw [ae_iff]; simpa only [not_not] using hnull
  have h3 := (rotation (Circle.exp (θ₀ + Real.pi))⁻¹).measurePreserving.quasiMeasurePreserving.ae h1
  refine measure_mono_null (fun z hz => ?_) (ae_iff.mp h3)
  have h4 : ∀ n, ‖(es (fun j => b j * ω) (fun j => ω⁻¹ * a j))^[n] (rotation (Circle.exp (θ₀ + Real.pi))⁻¹ z)‖ =
      ‖(es b a)^[n] z‖ := fun n => by
    have hsemi : Function.Semiconj (fun z => ω * z) (es (fun j => b j * ω) (fun j => ω⁻¹ * a j)) (es b a) :=
      fun z => es_rot b a hω0 z
    have h5 := (hsemi.iterate_right n) (rotation (Circle.exp (θ₀ + Real.pi))⁻¹ z)
    have h6 : ω * (rotation (Circle.exp (θ₀ + Real.pi))⁻¹ z) = z := by
      rw [rotation_apply, Circle.coe_inv, ← hω, mul_inv_cancel_left₀ hω0]
    rw [h6] at h5
    rw [← h5, norm_mul, hωn, one_mul]
  have hz' : Tendsto (fun n => ‖(es b a)^[n] z‖) atTop atTop := hz
  simp only [mem_ofPred_eq, not_not]
  simpa only [h4] using hz'

/-- **Theorem D′.** Let `f` be a sum of exponentials which tends to `0` in a sector, and
`Λ(w) = max_j |a_j e^{b_j w}|`. Suppose that `Λ(f(w)) ≤ M` at every point `w` with `Λ(w) ≥ L` and
`|f'(w)| < m Λ(w)`. Then the escaping set of `f` is a null set. -/
theorem theorem_D_prime {q : ℕ} (a b : Fin q → ℂ) (ha : ∀ j, a j ≠ 0) (hb : Function.Injective b)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) (h0 : Tendsto (expSum a b) (cobounded ℂ ⊓ 𝓟 (sector θ₁ θ₂)) (𝓝 0))
    (hH : ∃ m M L : ℝ, 0 < m ∧ ∀ w : ℂ, L ≤ ‖fun j => a j * Complex.exp (b j * w)‖ →
      ‖deriv (expSum a b) w‖ < m * ‖fun j => a j * Complex.exp (b j * w)‖ →
      ‖fun j => a j * Complex.exp (b j * expSum a b w)‖ ≤ M) :
    volume {z : ℂ | Tendsto (fun n : ℕ => ‖(expSum a b)^[n] z‖) atTop atTop} = 0 := by
  rw [expSum_eq] at *
  set θ₀ : ℝ := (θ₁ + θ₂) / 2 with hθ₀
  have hre := re_neg_of_tendsto ha hb (θ₁ := θ₁) (θ₀ := θ₀) (θ₂ := θ₂) (by rw [hθ₀]; linarith)
    (by rw [hθ₀]; linarith) h0
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    have h1 : ∀ z, ∀ n : ℕ, (es b a)^[n + 1] z = 0 := fun z n => by
      rw [Function.iterate_succ_apply']; simp [es]
    refine measure_mono_null (fun z hz => ?_) measure_empty
    have hz' : Tendsto (fun n => ‖(es b a)^[n] z‖) atTop atTop := hz
    have h2 := (tendsto_add_atTop_iff_nat 1).mpr hz'
    simp only [h1, norm_zero] at h2
    exact (not_tendsto_const_atTop _ _ h2).elim
  exact escaping_null_of_dir ha hb hq hre hH

end ExpSum
