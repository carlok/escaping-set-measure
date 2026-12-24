import Solutions.SlowGrowth.Basic

/-! Inequalities between the counting functions of the zeros. -/

open Set Filter
open scoped Topology

namespace SlowGrowth

variable {ι : Type} {a : ι → ℂ}

lemma summ_div (h : Summable fun i => ‖a i‖⁻¹) (s : ℝ) : Summable fun i => Real.exp s / ‖a i‖ := by
  simpa [div_eq_mul_inv] using h.mul_left (Real.exp s)

lemma summ_T (h : Summable fun i => ‖a i‖⁻¹) (s : ℝ) : Summable fun i => min 1 (Real.exp s / ‖a i‖) :=
  (summ_div h s).of_nonneg_of_le (fun _ => by positivity) fun _ => min_le_right _ _

lemma ind_le (ha : ∀ i, a i ≠ 0) (s : ℝ) (i : ι) :
    (if ‖a i‖ ≤ Real.exp s then (1:ℝ) else 0) ≤ min 1 (Real.exp s / ‖a i‖) := by
  have := norm_pos_iff.mpr (ha i)
  split_ifs with h
  · exact le_min le_rfl ((one_le_div this).mpr h)
  · positivity

lemma summ_cnt (ha : ∀ i, a i ≠ 0) (h : Summable fun i => ‖a i‖⁻¹) (s : ℝ) :
    Summable fun i => if ‖a i‖ ≤ Real.exp s then (1:ℝ) else 0 :=
  (summ_T h s).of_nonneg_of_le (fun _ => by positivity) (ind_le ha s)

lemma log_nn (s : ℝ) (i : ι) : 0 ≤ Real.log (1 + Real.exp s / ‖a i‖) :=
  Real.log_nonneg (by linarith [show 0 ≤ Real.exp s / ‖a i‖ by positivity])

lemma summ_Ph (h : Summable fun i => ‖a i‖⁻¹) (s : ℝ) : Summable fun i => Real.log (1 + Real.exp s / ‖a i‖) :=
  (summ_div h s).of_nonneg_of_le (fun i => log_nn s i)
    fun i => by
      have h1 : 0 ≤ Real.exp s / ‖a i‖ := by positivity
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp s / ‖a i‖ by linarith)]

lemma cnt_nonneg (s : ℝ) : 0 ≤ cnt a s := tsum_nonneg fun _ => by positivity
lemma T_nonneg (s : ℝ) : 0 ≤ T a s := tsum_nonneg fun _ => by positivity
lemma Ph_nonneg (s : ℝ) : 0 ≤ Ph a s := tsum_nonneg (log_nn s)

lemma cnt_le_T (ha : ∀ i, a i ≠ 0) (h : Summable fun i => ‖a i‖⁻¹) (s : ℝ) : cnt a s ≤ T a s :=
  (summ_cnt ha h s).tsum_le_tsum (ind_le ha s) (summ_T h s)

lemma T_mono (h : Summable fun i => ‖a i‖⁻¹) : Monotone (T a) := fun s t hst =>
  (summ_T h s).tsum_le_tsum (fun i => min_le_min_left _ (by gcongr)) (summ_T h t)

lemma cnt_mono (ha : ∀ i, a i ≠ 0) (h : Summable fun i => ‖a i‖⁻¹) : Monotone (cnt a) := fun s t hst =>
  (summ_cnt ha h s).tsum_le_tsum (fun i => by
    have := Real.exp_le_exp.mpr hst
    split_ifs <;> linarith) (summ_cnt ha h t)

lemma Ph_mono (h : Summable fun i => ‖a i‖⁻¹) : Monotone (Ph a) := fun s t hst =>
  (summ_Ph h s).tsum_le_tsum (fun i => Real.log_le_log (by positivity) (by gcongr)) (summ_Ph h t)

/-- If few zeros lie in the inner disc, then `T` grows by a definite factor. -/
lemma T_shift (ha : ∀ i, a i ≠ 0) (h : Summable fun i => ‖a i‖⁻¹) (s : ℝ) :
    T a (s - 3) ≤ (1 / 2) * T a (s + 4) + (1 / 2) * cnt a (s - 2) := by
  unfold T cnt
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((summ_T h _).mul_left _).tsum_add ((summ_cnt ha h _).mul_left _)]
  refine (summ_T h _).tsum_le_tsum (fun i => ?_) (((summ_T h _).mul_left _).add ((summ_cnt ha h _).mul_left _))
  have hi := norm_pos_iff.mpr (ha i)
  split_ifs with h1
  · have h2 : (1:ℝ) ≤ Real.exp (s + 4) / ‖a i‖ :=
      (one_le_div hi).mpr (h1.trans (Real.exp_le_exp.mpr (by linarith)))
    rw [min_eq_left h2]; linarith [min_le_left (1:ℝ) (Real.exp (s - 3) / ‖a i‖)]
  · push Not at h1
    have h2 : Real.exp (s - 3) / ‖a i‖ ≤ 1 / 2 := by
      rw [div_le_iff₀ hi]
      have h3 : Real.exp (s - 2) = Real.exp 1 * Real.exp (s - 3) := by rw [← Real.exp_add]; ring_nf
      nlinarith [Real.exp_one_gt_d9, Real.exp_pos (s - 3)]
    have h3 : Real.exp (s - 3) / ‖a i‖ ≤ 1 / 2 * (Real.exp (s + 4) / ‖a i‖) := by
      rw [← mul_div_assoc]
      gcongr
      have h3 : Real.exp (s + 4) = Real.exp 7 * Real.exp (s - 3) := by rw [← Real.exp_add]; ring_nf
      nlinarith [Real.add_one_le_exp 7, Real.exp_pos (s - 3)]
    rcases le_total 1 (Real.exp (s + 4) / ‖a i‖) with h4 | h4
    · rw [min_eq_left h4]; linarith [min_le_right (1:ℝ) (Real.exp (s - 3) / ‖a i‖)]
    · rw [min_eq_right h4]; linarith [min_le_right (1:ℝ) (Real.exp (s - 3) / ‖a i‖)]

lemma log_two_mul_min {x : ℝ} (hx : 0 ≤ x) : (1 / 2) * min 1 x ≤ Real.log (1 + x) := by
  have h1 : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos (by linarith)
  refine le_trans ?_ h1
  have h2 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  rw [h2, le_div_iff₀ (by linarith)]
  rcases le_total 1 x with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; nlinarith

lemma T_le_Ph (h : Summable fun i => ‖a i‖⁻¹) (s : ℝ) : T a s ≤ 2 * Ph a s := by
  unfold T Ph
  rw [← tsum_mul_left]
  exact (summ_T h s).tsum_le_tsum (fun i => by
    linarith [log_two_mul_min (show 0 ≤ Real.exp s / ‖a i‖ by positivity)]) ((summ_Ph h s).mul_left 2)

/-- `Φ` grows at least like `T`. -/
lemma Ph_grow (h : Summable fun i => ‖a i‖⁻¹) (s : ℝ) : Ph a s + (1 / 4) * T a (s + 4) ≤ Ph a (s + 5) := by
  unfold T Ph
  rw [← tsum_mul_left, ← (summ_Ph h s).tsum_add ((summ_T h _).mul_left _)]
  refine ((summ_Ph h s).add ((summ_T h _).mul_left _)).tsum_le_tsum (fun i => ?_) (summ_Ph h _)
  set x := Real.exp s / ‖a i‖ with hx
  have hx0 : 0 ≤ x := by positivity
  have h4 : Real.exp (s + 4) / ‖a i‖ = Real.exp 4 * x := by rw [hx, Real.exp_add]; ring
  have h5 : Real.exp (s + 5) / ‖a i‖ = Real.exp 1 * (Real.exp 4 * x) := by
    rw [hx, show s + 5 = 1 + (4 + s) by ring, Real.exp_add, Real.exp_add]; ring
  rw [h4, h5]
  set y := Real.exp 4 * x with hy
  have he4 : 5 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  have hy0 : 0 ≤ y := by positivity
  have hxy : x ≤ y / 5 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
  have he := Real.exp_one_gt_d9
  have h6 : Real.log (1 + Real.exp 1 * y) = Real.log (1 + x) + Real.log ((1 + Real.exp 1 * y) / (1 + x)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  rw [h6]
  gcongr
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div]
  have h7 : (1 + x) / (1 + Real.exp 1 * y) ≤ (1 + y / 5) / (1 + 2 * y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hy0 hy0, mul_nonneg hx0 hy0]
  refine le_trans ?_ (sub_le_sub_left h7 1)
  rw [show 1 - (1 + y / 5) / (1 + 2 * y) = (9 / 5 * y) / (1 + 2 * y) by field_simp; ring, le_div_iff₀ (by positivity)]
  rcases le_total 1 y with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; nlinarith

/-- `Φ` grows at most like `T`. -/
lemma Ph_le (h : Summable fun i => ‖a i‖⁻¹) (s : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    Ph a (s + k) ≤ Ph a s + Real.exp k * T a (s + 4) := by
  unfold T Ph
  rw [← tsum_mul_left, ← (summ_Ph h s).tsum_add ((summ_T h _).mul_left _)]
  refine (summ_Ph h _).tsum_le_tsum (fun i => ?_) ((summ_Ph h s).add ((summ_T h _).mul_left _))
  set x := Real.exp s / ‖a i‖ with hx
  have hx0 : 0 ≤ x := by positivity
  have h4 : Real.exp (s + 4) / ‖a i‖ = Real.exp 4 * x := by rw [hx, Real.exp_add]; ring
  have h5 : Real.exp (s + k) / ‖a i‖ = Real.exp k * x := by rw [hx, Real.exp_add]; ring
  rw [h4, h5]
  have hk1 : 1 ≤ Real.exp k := Real.one_le_exp hk
  have he4 : 5 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  have h6 : Real.log (1 + Real.exp k * x) = Real.log (1 + x) + Real.log ((1 + Real.exp k * x) / (1 + x)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  rw [h6]
  gcongr
  have h7 : 0 < (1 + Real.exp k * x) / (1 + x) := by positivity
  refine (Real.log_le_sub_one_of_pos h7).trans ?_
  rw [show (1 + Real.exp k * x) / (1 + x) - 1 = (Real.exp k - 1) * (x / (1 + x)) by field_simp; ring]
  have h8 : x / (1 + x) ≤ min 1 (Real.exp 4 * x) := by
    refine le_min ((div_le_one (by positivity)).mpr (by linarith)) ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hx0 hx0]
  have h9 : 0 ≤ x / (1 + x) := by positivity
  nlinarith

end SlowGrowth
