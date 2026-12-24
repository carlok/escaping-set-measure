import Mathlib
import Solutions.ExpSum.TheoremB

/-! The hypotheses of Theorem B hold for `f z = 2 exp z cos z`, and starting radii `R₀` for the fast escaping set exist. -/

open Complex Set Metric MeasureTheory Filter Bornology
open scoped Topology

namespace ExpSum

/-- For large `R₀` the iterates of the maximum modulus tend to infinity, as the definition of `A(f)` asks. -/
theorem exists_radius {q : ℕ} {a b : Fin q → ℂ} (ha : ∀ j, a j ≠ 0) (hb : Function.Injective b) (hq : 0 < q) {β : ℝ}
    (hβ0 : 0 < β) {ω : ℂ} (hω : ‖ω‖ = 1) (hβ : ∀ j, β ≤ (b j * ω).re) :
    ∃ R₁ : ℝ, ∀ R₀ ≥ R₁, Tendsto (fun n : ℕ => (maxMod (expSum a b))^[n] R₀) atTop atTop := by
  obtain ⟨m, hm, H⟩ := maxMod_ge ha hb hq hω hβ
  have h1 : ∀ᶠ r : ℝ in atTop, r + 1 ≤ m * Real.exp (β * r) := by
    have h2 := (isLittleO_pow_exp_pos_mul_atTop 1 hβ0).bound (show 0 < m / 2 by positivity)
    filter_upwards [h2, eventually_ge_atTop (1:ℝ)] with r hr hr1
    rw [pow_one, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.exp_pos _).le] at hr
    linarith
  obtain ⟨R, hR⟩ := eventually_atTop.mp h1
  refine ⟨max R 1, fun R₀ hR₀ => ?_⟩
  have h3 : ∀ n : ℕ, R₀ + n ≤ (maxMod (expSum a b))^[n] R₀ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set x := (maxMod (expSum a b))^[n] R₀
      have hx : R₀ ≤ x := le_trans (by simp) ih
      have h4 := (hR x ((le_max_left _ _).trans (hR₀.trans hx))).trans (H x ((le_max_right _ _).trans (hR₀.trans hx)))
      rw [expSum_eq]; push_cast; linarith
  exact tendsto_atTop_mono h3 (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

/-- Theorem B for `f z = 2 exp z cos z`. -/
theorem example_exp_cos :
    (∀ᵐ z : ℂ, Tendsto (fun n : ℕ => ‖(fun w => 2 * cexp w * cos w)^[n] z‖) atTop atTop →
      (fun n : ℕ => Real.log ‖(fun w => 2 * cexp w * cos w)^[n] z‖) =O[atTop] fun n : ℕ => (2 : ℝ) ^ n) ∧
    ∃ R₁ : ℝ, ∀ R₀ ≥ R₁, Tendsto (fun n : ℕ => (maxMod fun w => 2 * cexp w * cos w)^[n] R₀) atTop atTop ∧
      volume (fastEscaping (fun w => 2 * cexp w * cos w) R₀) = 0 := by
  set a : Fin 2 → ℂ := ![1, 1] with ha
  set b : Fin 2 → ℂ := ![1 + I, 1 - I] with hb
  have hf : (fun w => 2 * cexp w * cos w) = expSum a b := by
    ext w
    simp only [expSum, ha, hb, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [Complex.cos, add_mul, sub_mul, one_mul, Complex.exp_add, sub_eq_add_neg, Complex.exp_add, mul_comm I w, neg_mul]
    ring
  have ha0 : ∀ j, a j ≠ 0 := by intro j; fin_cases j <;> simp [ha]
  have hbi : Function.Injective b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [hb, Complex.ext_iff] at hij ⊢ <;> norm_num at hij
  have h0 : Tendsto (expSum a b) (cobounded ℂ ⊓ 𝓟 (sector (Real.pi - 1 / 4) (Real.pi + 1 / 4))) (𝓝 0) := by
    have h1 : ∀ z ∈ sector (Real.pi - 1 / 4) (Real.pi + 1 / 4), ‖expSum a b z‖ ≤ 2 * Real.exp (-(1 / 2 * ‖z‖)) := by
      rintro z ⟨r, θ, hr, h1, h2, rfl⟩
      set φ := θ - Real.pi with hφ
      have hφa : |φ| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hcos : Real.cos θ = -Real.cos φ := by rw [hφ, Real.cos_sub_pi, neg_neg]
      have hsin : Real.sin θ = -Real.sin φ := by rw [hφ, Real.sin_sub_pi, neg_neg]
      have h3 : 31 / 32 ≤ Real.cos φ := by
        have h4 := Real.one_sub_sq_div_two_le_cos (x := φ)
        have h5 : φ ^ 2 ≤ (1 / 4) ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hφa).1]) (abs_le.mp hφa).2
        linarith
      have h4 : |Real.sin φ| ≤ 1 / 4 := (Real.abs_sin_le_abs (x := φ)).trans hφa
      have h5 := abs_le.mp h4
      have hn : ‖(r:ℂ) * cexp (θ * I)‖ = r := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have hre : ((r:ℂ) * cexp (θ * I)).re = r * Real.cos θ := by rw [re_ofReal_mul, exp_ofReal_mul_I_re]
      have him : ((r:ℂ) * cexp (θ * I)).im = r * Real.sin θ := by rw [im_ofReal_mul, exp_ofReal_mul_I_im]
      rw [hn]
      set z := (r:ℂ) * cexp (θ * I)
      simp only [expSum, ha, hb, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      have h6 : ‖cexp ((1 + I) * z)‖ ≤ Real.exp (-(1 / 2 * r)) := by
        rw [norm_exp]; refine Real.exp_le_exp.mpr ?_
        have : ((1 + I) * z).re = z.re - z.im := by simp [mul_re]
        rw [this, hre, him, hcos, hsin]; nlinarith [h5.1, h5.2]
      have h7 : ‖cexp ((1 - I) * z)‖ ≤ Real.exp (-(1 / 2 * r)) := by
        rw [norm_exp]; refine Real.exp_le_exp.mpr ?_
        have : ((1 - I) * z).re = z.re + z.im := by simp [mul_re]
        rw [this, hre, him, hcos, hsin]; nlinarith [h5.1, h5.2]
      linarith [norm_add_le (cexp ((1 + I) * z)) (cexp ((1 - I) * z))]
    have h2 : Tendsto (fun z : ℂ => 2 * Real.exp (-(1 / 2 * ‖z‖))) (cobounded ℂ) (𝓝 0) := by
      have h3 : Tendsto (fun z : ℂ => 1 / 2 * ‖z‖) (cobounded ℂ) atTop :=
        tendsto_norm_cobounded_atTop.const_mul_atTop (by norm_num)
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).const_mul 2
    refine squeeze_zero_norm' ?_ (h2.mono_left inf_le_left)
    exact eventually_inf_principal.mpr (Eventually.of_forall h1)
  have hB := theorem_B a b ha0 hbi (by linarith) h0
  obtain ⟨R₁, hR₁⟩ := exists_radius ha0 hbi two_pos one_pos (ω := 1) norm_one (by
    intro j; fin_cases j <;> simp [hb])
  rw [hf]
  exact ⟨by simpa using hB.1, R₁, fun R₀ hR₀ => ⟨hR₁ R₀ hR₀, hB.2 R₀ (hR₁ R₀ hR₀)⟩⟩

end ExpSum
