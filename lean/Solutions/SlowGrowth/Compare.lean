import Solutions.SlowGrowth.Counts

/-! Comparing an orbit with the iterates of the maximum modulus, by convexity. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

variable {ι : Type} {a : ι → ℂ}

lemma convex_log {c : ℝ} (hc : 0 ≤ c) : ConvexOn ℝ univ fun t : ℝ => Real.log (1 + Real.exp t * c) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.log (1 + Real.exp t * c)) (Real.exp t * c / (1 + Real.exp t * c)) t :=
    fun t => (((Real.hasDerivAt_exp t).mul_const c).const_add 1).log (by positivity)
  refine Monotone.convexOn_univ_of_deriv (fun t => (hd t).differentiableAt) fun s t hst => ?_
  rw [(hd s).deriv, (hd t).deriv, div_le_div_iff₀ (by positivity) (by positivity)]
  have : Real.exp s * c ≤ Real.exp t * c := by gcongr
  linarith

/-- `Φ` grows at least linearly along rays, up to a constant. -/
lemma Ph_scale (h : Summable fun i => ‖a i‖⁻¹) {l t : ℝ} (hl : 1 ≤ l) :
    l * (Ph a (t + 1) - Ph a 1) ≤ Ph a (l * t + 1) := by
  have h1 : ∀ i, l * (Real.log (1 + Real.exp (t + 1) / ‖a i‖) - Real.log (1 + Real.exp 1 / ‖a i‖)) ≤
      Real.log (1 + Real.exp (l * t + 1) / ‖a i‖) := fun i => by
    have hl0 : 0 < l := by linarith
    have h2 := (convex_log (inv_nonneg.mpr (norm_nonneg (a i)))).2 (mem_univ (l * t + 1)) (mem_univ 1)
      (inv_nonneg.mpr hl0.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hl)) (by ring)
    have h3 : l⁻¹ • (l * t + 1) + (1 - l⁻¹) • (1:ℝ) = t + 1 := by simp only [smul_eq_mul]; field_simp; ring
    rw [h3] at h2
    simp only [smul_eq_mul, ← div_eq_mul_inv] at h2
    have h4 := log_nn (a := a) 1 i
    have h5 := mul_le_mul_of_nonneg_left h2 hl0.le
    have h6 : l * (l⁻¹ * Real.log (1 + Real.exp (l * t + 1) / ‖a i‖) + (1 - l⁻¹) * Real.log (1 + Real.exp 1 / ‖a i‖)) =
        Real.log (1 + Real.exp (l * t + 1) / ‖a i‖) + (l - 1) * Real.log (1 + Real.exp 1 / ‖a i‖) := by field_simp
    rw [h6] at h5
    linarith
  unfold Ph
  rw [← (summ_Ph h _).tsum_sub (summ_Ph h _), ← tsum_mul_left]
  exact (((summ_Ph h _).sub (summ_Ph h _)).mul_left l).tsum_le_tsum h1 (summ_Ph h _)

/-- If `x (n+1) ≥ (1 - d n) Ψ (x n)` with `∑ d n` small, then `x` stays ahead of the iterates of `Ψ`. -/
theorem compare {Ψ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hmono : Monotone Ψ)
    (hscale : ∀ l t : ℝ, 1 ≤ l → 0 ≤ t → l * (Ψ t - B) ≤ Ψ (l * t)) {x d : ℕ → ℝ}
    (hd : ∀ n : ℕ, d n ≤ 1 / 2 / (n + 1) ^ 2) (hx : ∀ n, (1 - d n) * Ψ (x n) ≤ x (n + 1))
    (h0 : 1 ≤ x 0) (hB0 : 4 * B ≤ x 0) (hbig : ∀ t, x 0 ≤ t → 4 * t ≤ Ψ t) (n : ℕ) :
    (1 + 1 / (n + 1 : ℝ)) * Ψ^[n] (x 0) ≤ x (n + 1) := by
  have hy : ∀ n : ℕ, 4 ^ n * x 0 ≤ Ψ^[n] (x 0) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      have h1 : x 0 ≤ 4 ^ n * x 0 := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
      linarith [hbig _ (h1.trans ih)]
  have hsq : ∀ n : ℕ, ((n:ℝ) + 1 + 1) ^ 2 ≤ 4 ^ (n + 1) := fun n => by
    have h1 : (n + 2 : ℕ) ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self
    have h2 : ((n:ℝ) + 1 + 1) ≤ 2 ^ (n + 1) := by have : ((n + 2 : ℕ):ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast h1
                                                  push_cast at this; linarith
    calc ((n:ℝ) + 1 + 1) ^ 2 ≤ (2 ^ (n + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = 4 ^ (n + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  induction n with
  | zero =>
    have h1 := hbig _ le_rfl
    have h2 := hd 0
    have h3 := hx 0
    norm_num at h2 ⊢
    nlinarith
  | succ n ih =>
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    set y := Ψ^[n] (x 0) with hyd
    set l := 1 + 1 / ((n:ℝ) + 1) with hl
    have hl1 : 1 ≤ l := by rw [hl]; have : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
                           linarith
    have hy0 : 0 ≤ y := le_trans (by positivity) (hy n)
    have hY := hy (n + 1)
    rw [Function.iterate_succ_apply', ← hyd] at hY ⊢
    have h1 : l * (Ψ y - B) ≤ Ψ (x (n + 1)) := (hscale l y hl1 hy0).trans (hmono ih)
    have h2 := hd (n + 1)
    have h3 := hx (n + 1)
    push_cast at h2 ⊢
    set m : ℝ := (n:ℝ) + 1 with hm
    have hm1 : 1 ≤ m := by linarith
    have hm2 : 0 < (m + 1) ^ 2 := by positivity
    have hYp : 0 < Ψ y := lt_of_lt_of_le (by positivity) hY
    have h4 : B ≤ 1 / 4 / (m + 1) ^ 2 * Ψ y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm2]
      have h5 := hsq n
      nlinarith [mul_le_mul_of_nonneg_left h5 hB, mul_le_mul_of_nonneg_left hB0 (show (0:ℝ) ≤ 4 ^ (n + 1) by positivity)]
    set e := 1 / 4 / (m + 1) ^ 2 with he
    have he0 : 0 < e := by positivity
    have he1 : e ≤ 1 / 4 := div_le_self (by norm_num) (one_le_pow₀ (by linarith))
    have hde : d (n + 1) ≤ 2 * e := h2.trans (le_of_eq (by rw [he]; ring))
    have h6 : l * ((1 - e) * Ψ y) ≤ Ψ (x (n + 1)) := le_trans (by gcongr; linarith) h1
    have h7 : (1 - 2 * e) * (l * ((1 - e) * Ψ y)) ≤ (1 - d (n + 1)) * Ψ (x (n + 1)) := by
      have : 0 ≤ l * ((1 - e) * Ψ y) := by have : 0 ≤ 1 - e := by linarith
                                           positivity
      exact mul_le_mul (by linarith) h6 this (by linarith)
    refine le_trans ?_ (h7.trans h3)
    have h8 : 1 + 1 / (m + 1) ≤ (1 - 3 * e) * l := by
      rw [he, hl]
      field_simp
      nlinarith
    calc (1 + 1 / (m + 1)) * Ψ y ≤ (1 - 3 * e) * l * Ψ y := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ l) hYp.le) (sq_nonneg e)]

end SlowGrowth
