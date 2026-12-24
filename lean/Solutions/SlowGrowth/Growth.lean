import Solutions.SlowGrowth.Counts

/-! Growth of the counting functions. -/

open Set Filter
open scoped Topology

namespace SlowGrowth

variable {ι : Type} {a : ι → ℂ}

/-- The number of zeros in `|z| ≤ e^s` is at most `C (1 + s)^b`. -/
def Few (a : ι → ℂ) (C : ℝ) (b : ℕ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ J : Finset ι, (∀ i ∈ J, ‖a i‖ ≤ Real.exp s) → (J.card : ℝ) ≤ C * (1 + s) ^ b

lemma summ_exp_pow (b : ℕ) : Summable fun k : ℕ => Real.exp (-k) * (1 + (k:ℝ)) ^ b := by
  have h1 := (Real.summable_pow_mul_exp_neg_nat_mul b one_pos)
  have h2 := ((summable_nat_add_iff 1).mpr h1).mul_left (Real.exp 1)
  refine h2.congr fun k => ?_
  push_cast
  rw [show Real.exp 1 * (((k:ℝ) + 1) ^ b * Real.exp (-1 * ((k:ℝ) + 1))) =
    (Real.exp 1 * Real.exp (-1 * ((k:ℝ) + 1))) * ((k:ℝ) + 1) ^ b by ring, ← Real.exp_add]
  ring_nf

/-- The sum of `e^s / |a i|` over zeros outside `|z| ≤ e^s`. -/
lemma far_sum {C : ℝ} (hC : 1 ≤ C) {b : ℕ} (H : Few a C b) : ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℝ, 0 ≤ s → ∀ J : Finset ι,
    (∀ i ∈ J, Real.exp s < ‖a i‖) → ∑ i ∈ J, Real.exp s / ‖a i‖ ≤ K * (1 + s) ^ b := by
  classical
  have hS := summ_exp_pow b
  set S := ∑' k : ℕ, Real.exp (-k) * (1 + (k:ℝ)) ^ b with hSd
  have hS0 : 0 ≤ S := tsum_nonneg fun k => by positivity
  refine ⟨Real.exp 1 * C * S + 1, by nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos 1).le (by linarith : 0 ≤ C)) hS0],
    fun s hs J hJ => ?_⟩
  set w : ι → ℕ → ℝ := fun i k => if ‖a i‖ ≤ Real.exp (s + k) then Real.exp (-k) else 0 with hw
  have hwb : ∀ i k, 0 ≤ w i k := fun i k => by simp only [hw]; positivity
  have hws : ∀ i, Summable (w i) := fun i => by
    refine (summ_exp_pow 0).of_nonneg_of_le (hwb i) fun k => ?_
    simp only [hw, pow_zero, mul_one]; split_ifs
    · exact le_rfl
    · positivity
  have h1 : ∀ i ∈ J, Real.exp s / ‖a i‖ ≤ Real.exp 1 * ∑' k, w i k := fun i hi => by
    have hai : 0 < ‖a i‖ := (Real.exp_pos s).trans (hJ i hi)
    set k := ⌈Real.log ‖a i‖ - s⌉₊ with hk
    have h2 : Real.log ‖a i‖ - s ≤ k := Nat.le_ceil _
    have h3 : (k:ℝ) < Real.log ‖a i‖ - s + 1 := Nat.ceil_lt_add_one (by
      have := (Real.lt_log_iff_exp_lt hai).mpr (hJ i hi); linarith)
    have h4 : w i k = Real.exp (-k) := if_pos (by
      rw [← Real.log_le_iff_le_exp hai]; linarith)
    calc Real.exp s / ‖a i‖ = Real.exp (s - Real.log ‖a i‖) := by rw [Real.exp_sub, Real.exp_log hai]
      _ ≤ Real.exp 1 * Real.exp (-k) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by rw [← h4]; gcongr; exact (hws i).le_tsum k fun j _ => hwb i j
  calc ∑ i ∈ J, Real.exp s / ‖a i‖ ≤ ∑ i ∈ J, Real.exp 1 * ∑' k, w i k := Finset.sum_le_sum h1
    _ = Real.exp 1 * ∑' k, ∑ i ∈ J, w i k := by
        rw [← Finset.mul_sum, Summable.tsum_finsetSum fun i _ => hws i]
    _ ≤ Real.exp 1 * ∑' k : ℕ, C * (1 + s) ^ b * (Real.exp (-k) * (1 + (k:ℝ)) ^ b) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
        refine (summable_sum fun i _ => hws i).tsum_le_tsum (fun k => ?_) (hS.mul_left _)
        have h5 : ∑ i ∈ J, w i k = (J.filter fun i => ‖a i‖ ≤ Real.exp (s + k)).card * Real.exp (-k) := by
          simp only [hw]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [h5]
        have h6 := H (s + k) (by positivity) (J.filter fun i => ‖a i‖ ≤ Real.exp (s + k)) fun i hi =>
          (Finset.mem_filter.mp hi).2
        have h7 : (1 + (s + k)) ^ b ≤ (1 + s) ^ b * (1 + (k:ℝ)) ^ b := by
          rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ b
          nlinarith [mul_nonneg hs (Nat.cast_nonneg (α := ℝ) k)]
        calc _ ≤ C * ((1 + s) ^ b * (1 + (k:ℝ)) ^ b) * Real.exp (-k) := by
              gcongr; exact h6.trans (by gcongr)
          _ = _ := by ring
    _ = Real.exp 1 * C * S * (1 + s) ^ b := by rw [tsum_mul_left]; ring
    _ ≤ _ := by gcongr; linarith

/-- Zeros bounded away from `0`, and few of them: the sum of `1 / |a i|` converges. -/
lemma summable_of_few {C : ℝ} (hC : 1 ≤ C) {b : ℕ} (H : Few a C b) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ i, δ ≤ ‖a i‖) :
    Summable fun i => ‖a i‖⁻¹ := by
  classical
  obtain ⟨K, hK, HK⟩ := far_sum hC H
  refine summable_of_sum_le (c := δ⁻¹ * C + K) (fun i => by positivity) fun J => ?_
  rw [← Finset.sum_filter_add_sum_filter_not J fun i => ‖a i‖ ≤ Real.exp 0]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ i ∈ J.filter fun i => ‖a i‖ ≤ Real.exp 0, δ⁻¹ := Finset.sum_le_sum fun i _ => inv_anti₀ hδ (hd i)
      _ = δ⁻¹ * (J.filter fun i => ‖a i‖ ≤ Real.exp 0).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by
        gcongr
        simpa using H 0 le_rfl (J.filter fun i => ‖a i‖ ≤ Real.exp 0) fun i hi => (Finset.mem_filter.mp hi).2
  · simpa [div_eq_mul_inv] using HK 0 le_rfl (J.filter fun i => ¬ ‖a i‖ ≤ Real.exp 0) fun i hi =>
      not_le.mp (Finset.mem_filter.mp hi).2

lemma Ph_growth {C : ℝ} (hC : 1 ≤ C) {b : ℕ} (H : Few a C b) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ i, δ ≤ ‖a i‖) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℝ, 0 ≤ s → Ph a s ≤ K * (1 + s) ^ (b + 1) := by
  classical
  obtain ⟨K, hK, HK⟩ := far_sum hC H
  set D := 1 + |Real.log δ| with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith [abs_nonneg (Real.log δ)]
  refine ⟨C * D + K, by nlinarith, fun s hs => ?_⟩
  have hsb : (1 + s) ^ b ≤ (1 + s) ^ (b + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ b)
  refine Real.tsum_le_of_sum_le (log_nn s) fun J => ?_
  rw [← Finset.sum_filter_add_sum_filter_not J fun i => ‖a i‖ ≤ Real.exp s, add_mul]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ i ∈ J.filter fun i => ‖a i‖ ≤ Real.exp s, D * (1 + s) := Finset.sum_le_sum fun i hi => by
          have hi' := (Finset.mem_filter.mp hi).2
          have hai := hδ.trans_le (hd i)
          have h1 : 1 ≤ Real.exp s / ‖a i‖ := (one_le_div hai).mpr hi'
          calc Real.log (1 + Real.exp s / ‖a i‖) ≤ Real.log (2 * (Real.exp s / ‖a i‖)) :=
                Real.log_le_log (by positivity) (by linarith)
            _ = Real.log 2 + (s - Real.log ‖a i‖) := by
                rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity) hai.ne', Real.log_exp]
            _ ≤ 1 + (s + |Real.log δ|) := by
                have := Real.log_le_log hδ (hd i)
                have := Real.log_two_lt_d9
                have := neg_abs_le (Real.log δ)
                linarith
            _ ≤ _ := by rw [hD]; nlinarith [mul_nonneg (abs_nonneg (Real.log δ)) hs]
      _ = (J.filter fun i => ‖a i‖ ≤ Real.exp s).card * (D * (1 + s)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C * (1 + s) ^ b * (D * (1 + s)) := by
          gcongr
          exact H s hs _ fun i hi => (Finset.mem_filter.mp hi).2
      _ = _ := by ring
  · calc _ ≤ ∑ i ∈ J.filter fun i => ¬ ‖a i‖ ≤ Real.exp s, Real.exp s / ‖a i‖ := Finset.sum_le_sum fun i _ => by
          have h1 : 0 ≤ Real.exp s / ‖a i‖ := by positivity
          linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp s / ‖a i‖ by linarith)]
      _ ≤ K * (1 + s) ^ b := HK s hs _ fun i hi => not_le.mp (Finset.mem_filter.mp hi).2
      _ ≤ _ := by gcongr

/-- `Φ` grows faster than any multiple of `s`. -/
lemma Ph_superlinear [Infinite ι] (ha : ∀ i, a i ≠ 0) (h : Summable fun i => ‖a i‖⁻¹) (N : ℕ) :
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ s, s₀ ≤ s → N * s ≤ Ph a s := by
  obtain ⟨J, hJ⟩ := Infinite.exists_subset_card_eq ι (N + 1)
  set B := ∑ i ∈ J, Real.log ‖a i‖ with hB
  refine ⟨|B|, abs_nonneg _, fun s hs => ?_⟩
  have h1 : ∑ i ∈ J, (s - Real.log ‖a i‖) ≤ Ph a s := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans ((summ_Ph h s).sum_le_tsum J fun i _ => log_nn s i)
    have hai := norm_pos_iff.mpr (ha i)
    rw [← Real.log_exp s, ← Real.log_div (Real.exp_pos _).ne' hai.ne', Real.log_exp]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [Finset.sum_sub_distrib, Finset.sum_const, hJ, nsmul_eq_mul, ← hB] at h1
  push_cast at h1
  linarith [le_abs_self B]

lemma cnt_unbounded [Infinite ι] (ha : ∀ i, a i ≠ 0) (h : Summable fun i => ‖a i‖⁻¹) (N : ℕ) :
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ s, s₀ ≤ s → N ≤ cnt a s := by
  classical
  obtain ⟨J, hJ⟩ := Infinite.exists_subset_card_eq ι N
  refine ⟨∑ i ∈ J, |Real.log ‖a i‖|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun s hs => ?_⟩
  refine le_trans ?_ ((summ_cnt ha h s).sum_le_tsum J fun i _ => by positivity)
  rw [Finset.sum_congr rfl fun i hi => if_pos ?_, Finset.sum_const, hJ, nsmul_eq_mul, mul_one]
  rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr (ha i))]
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |Real.log ‖a i‖|)
    (fun i _ => abs_nonneg _) hi).trans hs)

end SlowGrowth
