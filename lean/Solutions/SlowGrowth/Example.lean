import Solutions.SlowGrowth.Main

/-! The function `∑ 2^(-n²) zⁿ` satisfies the hypotheses of the main theorem. -/

open Complex Set Metric MeasureTheory Filter
open scoped Topology

namespace SlowGrowth

/-- `∑ 2^(-n²) zⁿ`. -/
noncomputable def theta (z : ℂ) : ℂ := ∑' n : ℕ, (1 / 2 : ℂ) ^ (n ^ 2) * z ^ n

lemma theta_term {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    (1 / 2 : ℝ) ^ (n ^ 2) * r ^ n ≤ Real.exp (Real.log r ^ 2) * Real.exp (-(2 / 5)) ^ n := by
  have hr0 : 0 < r := by linarith
  have h1 : (1 / 2 : ℝ) ^ (n ^ 2) = Real.exp (-((n:ℝ) ^ 2 * Real.log 2)) := by
    rw [one_div, inv_pow, Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log two_pos]; norm_cast
  have h2 : r ^ n = Real.exp (n * Real.log r) := by rw [mul_comm, Real.exp_mul, Real.exp_log hr0, Real.rpow_natCast]
  rw [h1, h2, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h3 : (n:ℝ) ≤ (n:ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have h4 := Real.log_two_gt_d9
  nlinarith [sq_nonneg (Real.log r - n / 2), sq_nonneg (n:ℝ)]

lemma geo_lt : Real.exp (-(2 / 5 : ℝ)) ≤ 3 / 4 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (2 / 5 : ℝ)]

lemma summ_bound (A : ℝ) : Summable fun n : ℕ => A * Real.exp (-(2 / 5)) ^ n :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le (geo_lt.trans_lt (by norm_num))).mul_left A

lemma norm_term {z : ℂ} {r : ℝ} (hr : 1 ≤ r) (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖(1 / 2 : ℂ) ^ (n ^ 2) * z ^ n‖ ≤ Real.exp (Real.log r ^ 2) * Real.exp (-(2 / 5)) ^ n := by
  refine le_trans ?_ (theta_term hr n)
  rw [norm_mul, norm_pow, norm_pow]
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [this]; gcongr

theorem theta_differentiable : Differentiable ℂ theta := fun z => by
  have h1 : DifferentiableOn ℂ theta (ball 0 (‖z‖ + 1)) :=
    differentiableOn_tsum_of_summable_norm (summ_bound (Real.exp (Real.log (‖z‖ + 1) ^ 2))) (fun n => by fun_prop)
      isOpen_ball fun n w hw => norm_term (by linarith [norm_nonneg z]) (mem_ball_zero_iff.mp hw).le n
  exact h1.differentiableAt (isOpen_ball.mem_nhds (by simp))

theorem theta_growth (z : ℂ) (hz : Real.exp 2 ≤ ‖z‖) : ‖theta z‖ ≤ Real.exp (Real.log ‖z‖ ^ (3:ℝ)) := by
  have h1 : 1 ≤ ‖z‖ := (Real.one_le_exp (by norm_num)).trans hz
  have h2 : 2 ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le (by linarith)).mpr hz
  have hs := summ_bound (Real.exp (Real.log ‖z‖ ^ 2))
  have h3 := tsum_of_norm_bounded hs.hasSum (norm_term h1 le_rfl)
  have hg := geo_lt
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (hg.trans_lt (by norm_num))] at h3
  have h4 : (1 - Real.exp (-(2 / 5 : ℝ)))⁻¹ ≤ Real.exp 4 := by
    have h5 : (1 - Real.exp (-(2 / 5 : ℝ)))⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    refine h5.trans ?_
    norm_num; linarith [Real.add_one_le_exp (4:ℝ)]
  calc ‖theta z‖ ≤ Real.exp (Real.log ‖z‖ ^ 2) * Real.exp 4 := h3.trans (by gcongr)
    _ = Real.exp (Real.log ‖z‖ ^ 2 + 4) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      refine Real.exp_le_exp.mpr ?_
      rw [show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast]
      nlinarith [sq_nonneg (Real.log ‖z‖)]

theorem theta_not_polynomial : ¬ ∃ p : Polynomial ℂ, ∀ z, theta z = p.eval z := by
  rintro ⟨p, hp⟩
  set d := p.natDegree with hd
  set K := ∑ i ∈ Finset.range (d + 1), ‖p.coeff i‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set q : ℝ := (1 / 2) ^ ((d + 1) ^ 2) with hq
  have hq0 : 0 < q := by positivity
  set x : ℝ := K / q + 1 with hx
  have hx1 : 1 ≤ x := by rw [hx]; linarith [show 0 ≤ K / q by positivity]
  have hx0 : 0 ≤ x := by linarith
  have hsr : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n ^ 2) * x ^ n :=
    (summ_bound _).of_nonneg_of_le (fun n => by positivity) (theta_term hx1)
  have h1 : theta (x:ℂ) = ((∑' n : ℕ, (1 / 2 : ℝ) ^ (n ^ 2) * x ^ n : ℝ) : ℂ) := by
    unfold theta; push_cast; rfl
  have h2 : q * x ^ (d + 1) ≤ ‖theta (x:ℂ)‖ := by
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun n => by positivity)]
    exact hsr.le_tsum (d + 1) fun n _ => by positivity
  have h3 : ‖p.eval (x:ℂ)‖ ≤ K * x ^ d := by
    rw [Polynomial.eval_eq_sum_range, hK, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0]
    gcongr
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hp] at h2
  have h4 := h2.trans h3
  have h5 : q * x = K + q := by rw [hx]; field_simp
  have h6 : 0 < x ^ d := by positivity
  rw [pow_succ] at h4
  nlinarith

/-- The escaping set of `∑ 2^(-n²) zⁿ` has positive area. -/
theorem theta_escaping_pos : 0 < volume {z | Tendsto (fun n => ‖theta^[n] z‖) atTop atTop} :=
  volume_escaping_pos theta_differentiable theta_not_polynomial theta_growth

end SlowGrowth
