import Solutions.SlowGrowth.Valence

/-! The bad set is small. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

variable {ι : Type} {a : ι → ℂ} {f : ℂ → ℂ}

lemma floor_ann {s : ℕ} {z : ℂ} (hz : z ∈ ann s (s + 1)) : ⌊Real.log ‖z‖⌋₊ = s := by
  have h0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz.1
  have h1 : (s:ℝ) ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le h0).mpr hz.1
  have h2 : Real.log ‖z‖ < s + 1 := (Real.log_lt_iff_lt_exp h0).mpr hz.2
  exact (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) s])).mpr ⟨h1, h2⟩

/-- The increments that control the bad set in the shell `s`. -/
noncomputable def inc (a : ι → ℂ) (s : ℝ) : ℝ :=
  (Real.log (T a (s + 4)) - Real.log (T a (s - 3))) + (Real.log (cnt a (s + 4)) - Real.log (cnt a (s - 2)))
    + (Real.log (Ph a (s + 5)) - Real.log (Ph a s))

theorem bad_shell (H : Factored f a) : ∃ s₀ : ℝ, 3 ≤ s₀ ∧ (∀ s, s₀ ≤ s → 1 ≤ T a (s - 3) ∧ 1 ≤ cnt a (s - 2) ∧ 1 ≤ Ph a s) ∧
    ∀ s : ℕ, s₀ ≤ s → la (bad f a (1 / 10) ∩ ann s (s + 1)) ≤ ENNReal.ofReal (40000 * Real.pi * inc a s) := by
  have := H.inf
  obtain ⟨s₁, hs1, h1⟩ := cnt_unbounded H.ne H.summ 1
  obtain ⟨s₂, hs2, h2⟩ := Ph_superlinear H.ne H.summ 5
  have hlf := abs_nonneg (Real.log ‖f 0‖)
  have hall : ∀ s, s₁ + s₂ + 4 * (2 + |Real.log ‖f 0‖|) ≤ s → 1 ≤ T a (s - 3) ∧ 1 ≤ cnt a (s - 2) ∧ 1 ≤ Ph a s := by
    intro s hs
    refine ⟨?_, ?_, ?_⟩
    · have := (h1 (s - 3) (by linarith)).trans (cnt_le_T H.ne H.summ _); simpa using this
    · simpa using h1 (s - 2) (by linarith)
    · have := h2 s (by linarith); push_cast at this; linarith
  refine ⟨s₁ + s₂ + 4 * (2 + |Real.log ‖f 0‖|), by linarith, hall, fun n hs => ?_⟩
  obtain ⟨hT3, hn2, hP1⟩ := hall n hs
  have hP5 := h2 n (by linarith)
  push_cast at hP5
  set s : ℝ := (n:ℝ) with hsd
  have hpi := Real.pi_pos
  set T4 := T a (s + 4) with hT4
  have hTm : T a (s - 3) ≤ T4 := T_mono H.summ (by linarith)
  have hcm : cnt a (s - 2) ≤ cnt a (s + 4) := cnt_mono H.ne H.summ (by linarith)
  have hcT : cnt a (s + 4) ≤ T4 := cnt_le_T H.ne H.summ _
  have hPg : Ph a s + 1 / 4 * T4 ≤ Ph a (s + 5) := Ph_grow H.summ s
  have hT41 : 1 ≤ T4 := hT3.trans hTm
  -- the three increments are nonnegative
  have i1 : 0 ≤ Real.log T4 - Real.log (T a (s - 3)) := sub_nonneg.mpr (Real.log_le_log (by linarith) hTm)
  have i2 : 0 ≤ Real.log (cnt a (s + 4)) - Real.log (cnt a (s - 2)) := sub_nonneg.mpr (Real.log_le_log (by linarith) hcm)
  have hlog : ∀ x y : ℝ, 0 < x → 0 < y → 1 - x / y ≤ Real.log y - Real.log x := fun x y hx hy => by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < y / x by positivity)
    rwa [inv_div, Real.log_div hy.ne' hx.ne'] at this
  have i3 : 0 ≤ Real.log (Ph a (s + 5)) - Real.log (Ph a s) := sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  have hfull : la (bad f a (1 / 10) ∩ ann s (s + 1)) ≤ ENNReal.ofReal (2 * Real.pi) := by
    refine (measure_mono inter_subset_right).trans ?_
    rw [la_ann (by linarith)]; simp
  unfold inc
  by_cases hA : cnt a (s - 2) < T4 / 2
  · -- few zeros inside
    refine hfull.trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 := T_shift H.ne H.summ s
    have h4 := hlog (T a (s - 3)) T4 (by linarith) (by linarith)
    have h5 : T a (s - 3) / T4 ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  push Not at hA
  by_cases hB : Ph a s ≤ 36 * T4
  · refine hfull.trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 := hlog (Ph a s) (Ph a (s + 5)) (by linarith) (by linarith)
    have h5 : Ph a s / Ph a (s + 5) ≤ 144 / 145 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  push Not at hB
  have he4 : Real.exp 4 ≤ 81 := by
    have h5 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [h5]; nlinarith [exp_two_ge.1, exp_two_ge.2]
  have hker := summ_ker H.ne H.summ
  have hG0 : ∀ z, 0 ≤ G a s z := fun z => tsum_nonneg fun i => ker_nonneg s z i
  have hsub : bad f a (1 / 10) ∩ ann s (s + 1) ⊆ {z | f z = 0} ∪
      ({z | z ∈ ann s (s + 1) ∧ 2 / 25 * T4 ≤ G a s z} ∪ {z | z ∈ ann s (s + 1) ∧ Ph a s / 162 ≤ G a s z}) := by
    rintro z ⟨hzb, hz⟩
    by_cases h0 : f z = 0
    · exact Or.inl h0
    refine Or.inr ?_
    have hp := norm_pos_iff.mpr h0
    rcases hzb with hzb | hzb
    · right
      refine ⟨hz, ?_⟩
      have h3 := log_lower H hz h0
      have h4 : Real.log ‖f z‖ ≤ s + 2 := by
        have h5 := Real.log_le_log hp hzb.le
        have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz.1
        rw [Real.log_mul two_ne_zero hz0.ne'] at h5
        have := (Real.log_lt_iff_lt_exp hz0).mpr hz.2
        linarith [Real.log_two_lt_d9]
      have h5 := neg_abs_le (Real.log ‖f 0‖)
      have h6 : Real.exp 4 * G a s z ≤ 81 * G a s z := mul_le_mul_of_nonneg_right he4 (hG0 z)
      rw [div_le_iff₀ (by norm_num)]
      linarith
    · left
      refine ⟨hz, ?_⟩
      rw [floor_ann (s := n) hz] at hzb
      have h3 := lt_of_mul_lt_mul_right ((der_lower H hz h0).trans_lt hzb) hp.le
      have h6 : Real.exp 1 * G a s z ≤ 2.8 * G a s z := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (hG0 z)
      linarith
  set L := cnt a (s + 4) - cnt a (s - 2) with hL
  have hL0 : 0 ≤ L := by linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [la_zeros H.diff H.zero, zero_add]
  refine (measure_union_le _ _).trans ((add_le_add (markov H.ne H.summ hker s (by linarith))
    (markov H.ne H.summ hker s (by linarith))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : L / T4 ≤ Real.log (cnt a (s + 4)) - Real.log (cnt a (s - 2)) := by
    refine le_trans ?_ (hlog _ _ (by linarith) (by linarith))
    rw [one_sub_div (by linarith), ← hL]; gcongr; linarith
  have h4 : T4 / Ph a s ≤ 8 * (Real.log (Ph a (s + 5)) - Real.log (Ph a s)) := by
    have h5 : Real.log (Ph a s + 1 / 4 * T4) ≤ Real.log (Ph a (s + 5)) := Real.log_le_log (by linarith) hPg
    have h6 := hlog (Ph a s) (Ph a s + 1 / 4 * T4) (by linarith) (by linarith)
    have h7 : 1 / 8 * (T4 / Ph a s) ≤ 1 - Ph a s / (Ph a s + 1 / 4 * T4) := by
      rw [one_sub_div (by linarith), ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  have h5 : 9 * Real.pi * L / (2 / 25 * T4) = 112.5 * Real.pi * (L / T4) := by field_simp; ring
  have h6 : 9 * Real.pi * L / (Ph a s / 162) ≤ 1458 * Real.pi * (T4 / Ph a s) := by
    rw [show 9 * Real.pi * L / (Ph a s / 162) = 1458 * Real.pi * (L / Ph a s) by field_simp; ring]
    gcongr; linarith
  rw [h5]
  nlinarith [mul_le_mul_of_nonneg_left h3 hpi.le, mul_le_mul_of_nonneg_left h4 hpi.le, mul_nonneg hpi.le i1,
    mul_nonneg hpi.le i2, mul_nonneg hpi.le i3]

lemma telescope {u : ℕ → ℝ} {m : ℕ} (hu : ∀ k, m ≤ k → u k ≤ u (k + 1)) (h0 : ∀ k, m ≤ k → 0 ≤ u k) (p : ℕ) {n : ℕ}
    (hn : m ≤ n) : ∑ s ∈ Finset.Ico m n, (u (s + p) - u s) ≤ p * u (n + p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h1 : ∑ s ∈ Finset.Ico m n, (u (s + (p + 1)) - u s) =
        ∑ s ∈ Finset.Ico m n, (u (s + p) - u s) + ∑ s ∈ Finset.Ico m n, (u (s + 1 + p) - u (s + p)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [show s + (p + 1) = s + 1 + p by ring]; ring
    have h2 := Finset.sum_Ico_sub (fun s => u (s + p)) hn
    have h3 := hu (n + p) (by omega)
    have h4 := h0 (m + p) (by omega)
    have h5 := h0 (n + p) (by omega)
    rw [h1, h2, show n + (p + 1) = n + p + 1 by ring]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) p)]

end SlowGrowth
