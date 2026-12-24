import Solutions.SlowGrowth.Counts

/-! Pointwise lower bounds for `log |f|` and `z f' / f` on a shell. -/

open Complex Set Filter
open scoped Topology

namespace SlowGrowth

variable {ι : Type} {a : ι → ℂ} {f : ℂ → ℂ}

lemma exp_two_ge : 7 ≤ Real.exp 2 ∧ Real.exp 2 ≤ 9 := by
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor <;> nlinarith

lemma exp_three_ge : 20 ≤ Real.exp 3 := by
  have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 : 7.38 ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  nlinarith

lemma ker_nonneg (s : ℝ) (z : ℂ) (i : ι) : 0 ≤ ker a s z i := by unfold ker; positivity

lemma local_finite (ha : ∀ i, a i ≠ 0) (h : Summable fun i => ‖a i‖⁻¹) (s : ℝ) : {i | ‖a i‖ ≤ Real.exp s}.Finite := by
  have h1 := (summ_cnt ha h s).tendsto_cofinite_zero.eventually_lt_const one_pos
  refine (Filter.eventually_cofinite.mp h1).subset fun i hi => ?_
  simp only [mem_ofPred_eq] at hi ⊢
  rw [if_pos hi]; norm_num

lemma summ_ker (ha : ∀ i, a i ≠ 0) (h : Summable fun i => ‖a i‖⁻¹) (s : ℝ) (z : ℂ) : Summable (ker a s z) :=
  summable_of_hasFiniteSupport ((local_finite ha h (s + 4)).subset fun i hi => by
    by_contra hc
    exact hi (if_neg fun h1 => hc h1.2))

lemma log_term {s : ℝ} {z c : ℂ} (hc : c ≠ 0) (hz : z ≠ c) (h1 : Real.exp s ≤ ‖z‖) (h2 : ‖z‖ < Real.exp (s + 1)) :
    Real.log (1 + Real.exp s / ‖c‖) - 9 * min 1 (Real.exp (s + 4) / ‖c‖)
      - Real.exp 4 * (if Real.exp (s - 2) < ‖c‖ ∧ ‖c‖ ≤ Real.exp (s + 4) then Real.exp s / ‖z - c‖ else 0)
      ≤ Real.log ‖1 - z / c‖ := by
  have hc0 := norm_pos_iff.mpr hc
  have hs := Real.exp_pos s
  have he1 := Real.exp_one_gt_d9
  have he1' := Real.exp_one_lt_d9
  obtain ⟨he2, he2'⟩ := exp_two_ge
  have he3 := exp_three_ge
  have e4 : Real.exp (s + 4) = Real.exp 1 * Real.exp 3 * Real.exp s := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have e2 : Real.exp s = Real.exp 2 * Real.exp (s - 2) := by rw [← Real.exp_add]; ring_nf
  have e1 : Real.exp (s + 1) = Real.exp 1 * Real.exp s := by rw [← Real.exp_add]; ring_nf
  set x := Real.exp s / ‖c‖ with hx
  have hx0 : 0 < x := by positivity
  have hxs : Real.exp (s + 4) / ‖c‖ = Real.exp 1 * Real.exp 3 * x := by rw [e4, hx]; ring
  rw [hxs]
  by_cases hA : ‖c‖ ≤ Real.exp (s - 2)
  · rw [if_neg fun h => absurd hA (not_le.mpr h.1)]
    have h3 : 7 ≤ x := by rw [hx, le_div_iff₀ hc0]; nlinarith
    have h4 : x ≤ ‖z / c‖ := by rw [norm_div, hx]; gcongr
    have h5 : x - 1 ≤ ‖1 - z / c‖ := by
      have := norm_sub_norm_le (z / c) 1
      rw [norm_one, norm_sub_rev] at this; linarith
    have h6 : (1:ℝ) ≤ Real.exp 1 * Real.exp 3 * x := by nlinarith [mul_pos (Real.exp_pos 1) (Real.exp_pos 3)]
    rw [min_eq_left h6]
    have h7 : Real.log (1 + x) ≤ Real.log (Real.exp 1 * ‖1 - z / c‖) := Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp] at h7
    linarith
  · push Not at hA
    have h3 : x < 9 := by rw [hx, div_lt_iff₀ hc0]; nlinarith
    have h4 : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)]
    by_cases hB : ‖c‖ ≤ Real.exp (s + 4)
    · rw [if_pos ⟨hA, hB⟩]
      have h5 : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
      have h6 : (1:ℝ) ≤ Real.exp 1 * Real.exp 3 * x := by rw [← hxs]; exact (one_le_div hc0).mpr hB
      rw [min_eq_left h6]
      have h7 : ‖1 - z / c‖ = ‖z - c‖ / ‖c‖ := by
        rw [← norm_div, ← norm_neg]; congr 1; field_simp; ring
      have h8 := Real.one_sub_inv_le_log_of_pos (show 0 < ‖z - c‖ / ‖c‖ by positivity)
      rw [inv_div] at h8
      have h9 : ‖c‖ / ‖z - c‖ ≤ Real.exp 4 * (Real.exp s / ‖z - c‖) := by
        rw [← mul_div_assoc, ← Real.exp_add, add_comm]; gcongr
      rw [h7]; linarith
    · rw [if_neg fun h => hB h.2]
      push Not at hB
      have h6 : Real.exp 1 * Real.exp 3 * x < 1 := by rw [← hxs]; exact (div_lt_one hc0).mpr hB
      rw [min_eq_right h6.le]
      have h7 : ‖z / c‖ ≤ Real.exp 1 * x := by
        rw [norm_div, hx, ← mul_div_assoc, ← e1]; gcongr
      have hex : 0 < Real.exp 1 * x := by positivity
      have h8 : ‖z / c‖ ≤ 1 / 2 := by nlinarith
      have h9 : 1 - ‖z / c‖ ≤ ‖1 - z / c‖ := by
        have := norm_sub_norm_le 1 (z / c); rwa [norm_one] at this
      have h10 := Real.log_le_log (by linarith) h9
      have h11 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - ‖z / c‖ by linarith)
      have h12 : (1 - ‖z / c‖)⁻¹ ≤ 1 + 2 * ‖z / c‖ := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg (z / c)]
      nlinarith

lemma der_term {s : ℝ} {z c : ℂ} (hc : c ≠ 0) (hz : z ≠ c) (h1 : Real.exp s ≤ ‖z‖) (h2 : ‖z‖ < Real.exp (s + 1)) :
    (4 / 5) * (if ‖c‖ ≤ Real.exp (s - 2) then (1:ℝ) else 0) - (3 / 50) * min 1 (Real.exp (s + 4) / ‖c‖)
      - Real.exp 1 * (if Real.exp (s - 2) < ‖c‖ ∧ ‖c‖ ≤ Real.exp (s + 4) then Real.exp s / ‖z - c‖ else 0)
      ≤ (z * (z - c)⁻¹).re := by
  have hc0 := norm_pos_iff.mpr hc
  have hs := Real.exp_pos s
  have hzc : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  obtain ⟨he2, he2'⟩ := exp_two_ge
  have he3 := exp_three_ge
  have e4 : Real.exp (s + 4) = Real.exp 3 * Real.exp (s + 1) := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp s = Real.exp 2 * Real.exp (s - 2) := by rw [← Real.exp_add]; ring_nf
  have e1 : Real.exp (s + 1) = Real.exp 1 * Real.exp s := by rw [← Real.exp_add]; ring_nf
  have hm : 0 ≤ min 1 (Real.exp (s + 4) / ‖c‖) := by positivity
  have hre : -(‖z‖ / ‖z - c‖) ≤ (z * (z - c)⁻¹).re := by
    have := neg_le_of_abs_le (Complex.abs_re_le_norm (z * (z - c)⁻¹))
    rwa [norm_mul, norm_inv, ← div_eq_mul_inv] at this
  by_cases hA : ‖c‖ ≤ Real.exp (s - 2)
  · rw [if_pos hA, if_neg fun h => absurd hA (not_le.mpr h.1)]
    have h3 : 6 * ‖c‖ ≤ ‖z‖ := by nlinarith [Real.exp_pos (s - 2)]
    have h4 : 5 * ‖c‖ ≤ ‖z - c‖ := by linarith [norm_sub_norm_le z c]
    have h5 : z * (z - c)⁻¹ = 1 + c * (z - c)⁻¹ := by
      have : z - c ≠ 0 := sub_ne_zero.mpr hz
      field_simp; ring
    have h6 := neg_le_of_abs_le (Complex.abs_re_le_norm (c * (z - c)⁻¹))
    rw [norm_mul, norm_inv, ← div_eq_mul_inv] at h6
    have h7 : ‖c‖ / ‖z - c‖ ≤ 1 / 5 := by rw [div_le_div_iff₀ hzc (by norm_num)]; linarith
    rw [h5, Complex.add_re, Complex.one_re]; linarith
  · rw [if_neg hA]
    push Not at hA
    refine le_trans ?_ hre
    by_cases hB : ‖c‖ ≤ Real.exp (s + 4)
    · rw [if_pos ⟨hA, hB⟩]
      have h3 : ‖z‖ / ‖z - c‖ ≤ Real.exp 1 * (Real.exp s / ‖z - c‖) := by
        rw [← mul_div_assoc, ← e1]; gcongr
      linarith
    · rw [if_neg fun h => hB h.2]
      push Not at hB
      rw [min_eq_right ((div_le_one hc0).mpr hB.le)]
      have h3 : 20 * ‖z‖ ≤ ‖c‖ := by nlinarith [norm_nonneg z]
      have h4 : (19 / 20) * ‖c‖ ≤ ‖z - c‖ := by
        have := norm_sub_norm_le c z; rw [norm_sub_rev] at this; linarith
      have h5 : ‖z‖ / ‖z - c‖ ≤ (3 / 50) * (Real.exp (s + 4) / ‖c‖) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hzc hc0]
        have h6 : 20 * ‖z‖ ≤ Real.exp (s + 4) := by nlinarith [norm_nonneg z]
        nlinarith [mul_le_mul h6 h4 (by positivity) (Real.exp_pos (s + 4)).le]
      linarith

theorem log_lower (H : Factored f a) {s : ℝ} {z : ℂ} (hz : z ∈ ann s (s + 1)) (h0 : f z ≠ 0) :
    Real.log ‖f 0‖ + Ph a s - 9 * T a (s + 4) - Real.exp 4 * G a s z ≤ Real.log ‖f z‖ := by
  have h1 := H.log_norm z h0
  have h2 : HasSum (fun i => Real.log (1 + Real.exp s / ‖a i‖) - 9 * min 1 (Real.exp (s + 4) / ‖a i‖)
      - Real.exp 4 * ker a s z i) (Ph a s - 9 * T a (s + 4) - Real.exp 4 * G a s z) :=
    ((summ_Ph H.summ s).hasSum.sub ((summ_T H.summ _).hasSum.mul_left 9)).sub
      ((summ_ker H.ne H.summ s z).hasSum.mul_left _)
  have := hasSum_le (fun i => log_term (H.ne i) (fun h => h0 (by rw [h]; exact H.root i)) hz.1 hz.2) h2 h1
  linarith

theorem der_lower (H : Factored f a) {s : ℝ} {z : ℂ} (hz : z ∈ ann s (s + 1)) (h0 : f z ≠ 0) :
    ((4 / 5) * cnt a (s - 2) - (3 / 50) * T a (s + 4) - Real.exp 1 * G a s z) * ‖f z‖ ≤ ‖z‖ * ‖deriv f z‖ := by
  have h1 := Complex.hasSum_re ((H.log_deriv z h0).mul_left z)
  have h2 : HasSum (fun i => (4 / 5) * (if ‖a i‖ ≤ Real.exp (s - 2) then (1:ℝ) else 0)
      - (3 / 50) * min 1 (Real.exp (s + 4) / ‖a i‖) - Real.exp 1 * ker a s z i)
      ((4 / 5) * cnt a (s - 2) - (3 / 50) * T a (s + 4) - Real.exp 1 * G a s z) :=
    (((summ_cnt H.ne H.summ _).hasSum.mul_left _).sub ((summ_T H.summ _).hasSum.mul_left _)).sub
      ((summ_ker H.ne H.summ s z).hasSum.mul_left _)
  have h3 := hasSum_le (fun i => der_term (H.ne i) (fun h => h0 (by rw [h]; exact H.root i)) hz.1 hz.2) h2 h1
  have h4 := h3.trans (Complex.re_le_norm _)
  have h5 := norm_pos_iff.mpr h0
  rw [norm_mul, norm_div, ← mul_div_assoc, le_div_iff₀ h5] at h4
  exact h4

end SlowGrowth
