import Solutions.SlowGrowth.Valence
import Solutions.SlowGrowth.Weighted

/-! Pulling back shrinks logarithmic area outside the bad set. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

variable {ι : Type} {a : ι → ℂ} {f : ℂ → ℂ}

lemma meas_shell (u : ℕ → ℝ) : Measurable fun z : ℂ => u ⌊Real.log ‖z‖⌋₊ :=
  (measurable_from_nat (f := u)).comp (Nat.measurable_floor.comp (Real.measurable_log.comp measurable_norm))

lemma meas_bad (hf : Differentiable ℂ f) (c : ℝ) : MeasurableSet (bad f a c) := by
  have h1 := meas_shell fun n => T a (n + 4)
  have h2 := hf.continuous.measurable
  have h3 : Measurable (deriv f) := measurable_deriv f
  exact (measurableSet_lt h2.norm (measurable_norm.const_mul 2)).union
    (measurableSet_lt (measurable_norm.mul h3.norm) ((h1.const_mul c).mul h2.norm))

lemma ann_floor {z : ℂ} (hz : 1 ≤ ‖z‖) : z ∈ ann (⌊Real.log ‖z‖⌋₊ : ℝ) (⌊Real.log ‖z‖⌋₊ + 1) := by
  have h0 : 0 < ‖z‖ := by linarith
  exact ⟨(Real.le_log_iff_exp_le h0).mp (Nat.floor_le (Real.log_nonneg hz)),
    (Real.log_lt_iff_lt_exp h0).mp (Nat.lt_floor_add_one _)⟩

theorem pull (H : Factored f a) {κ : ℝ} (hκ : 0 < κ) : ∃ s₁ : ℝ, 0 ≤ s₁ ∧ ∀ s, s₁ ≤ s → ∀ E : Set ℂ, MeasurableSet E →
    la {z | Real.exp s ≤ ‖z‖ ∧ z ∉ bad f a (1 / 10) ∧ f z ∈ E} ≤ ENNReal.ofReal κ * la E := by
  have := H.inf
  obtain ⟨s₀, K, hs0, hK, hval⟩ := valence H
  obtain ⟨k₁, hk1⟩ := exists_nat_gt (800 * K / κ)
  have hk2 : (k₁:ℝ) < 2 ^ k₁ := by exact_mod_cast Nat.lt_two_pow_self
  obtain ⟨s₂, hs2, hcnt⟩ := cnt_unbounded H.ne H.summ (2 ^ k₁)
  refine ⟨s₀ + s₂ + 1, by linarith, fun s hs E hE => ?_⟩
  set sh : ℂ → ℕ := fun z => ⌊Real.log ‖z‖⌋₊ with hsh
  have hTm : Measurable fun z => T a ((sh z : ℝ) + 4) := meas_shell fun n => T a (n + 4)
  set A : ℕ → Set ℂ := fun j => {z | (Real.exp s ≤ ‖z‖ ∧ z ∉ bad f a (1 / 10) ∧ f z ∈ E) ∧
    2 ^ (k₁ + j) ≤ T a ((sh z : ℝ) + 4) ∧ T a ((sh z : ℝ) + 4) < 2 ^ (k₁ + j + 1)} with hA
  have hAm : ∀ j, MeasurableSet (A j) := fun j =>
    ((measurableSet_le measurable_const measurable_norm).inter ((meas_bad H.diff _).compl.inter
      (H.diff.continuous.measurable hE))).inter
      ((measurableSet_le measurable_const hTm).inter (measurableSet_lt hTm measurable_const))
  have hz1 : ∀ z : ℂ, Real.exp s ≤ ‖z‖ → 1 ≤ ‖z‖ ∧ s₀ ≤ sh z ∧ s₂ ≤ sh z := fun z hz => by
    have h0 : 0 < ‖z‖ := (Real.exp_pos s).trans_le hz
    have h1 : s ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le h0).mpr hz
    have h2 : Real.log ‖z‖ < sh z + 1 := Nat.lt_floor_add_one _
    exact ⟨(Real.one_le_exp (by linarith)).trans hz, by linarith, by linarith⟩
  have hsub : {z | Real.exp s ≤ ‖z‖ ∧ z ∉ bad f a (1 / 10) ∧ f z ∈ E} ⊆ ⋃ j, A j := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hz1 z hz.1
    have h4 : (2:ℝ) ^ k₁ ≤ T a ((sh z : ℝ) + 4) := by
      have := (hcnt (sh z + 4) (by linarith)).trans (cnt_le_T H.ne H.summ _); exact_mod_cast this
    obtain ⟨k, h5, h6⟩ := exists_nat_pow_near ((one_le_pow₀ (one_le_two)).trans h4) (one_lt_two (α := ℝ))
    have h7 : k₁ ≤ k := Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp (h4.trans_lt h6))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h7
    exact mem_iUnion.mpr ⟨j, hz, h5, h6⟩
  have hAj : ∀ j, la (A j) ≤ ENNReal.ofReal (400 * K / 2 ^ k₁ * (1 / 2) ^ j) * la E := fun j => by
    set m : ℝ := 2 ^ (k₁ + j) with hm
    have hm0 : 0 < m := by positivity
    have hm1 : 1 ≤ m := one_le_pow₀ one_le_two
    have hnb : ∀ z ∈ A j, 2 * ‖z‖ ≤ ‖f z‖ ∧ 1 / 10 * T a ((sh z : ℝ) + 4) * ‖f z‖ ≤ ‖z‖ * ‖deriv f z‖ := fun z hz => by
      have := hz.1.2.1
      simp only [bad, mem_ofPred_eq, not_or, not_lt] at this
      exact this
    have h1 := la_preimage_le H.diff (hAm j) hE (fun z hz => hz.1.2.2) (m := m / 10) (by positivity)
      (fun z hz h0 => by
        have h2 := (hnb z hz).1
        rw [h0, norm_zero] at h2; linarith [(hz1 z hz.1.1).1])
      (fun z hz => by
        refine le_trans ?_ (hnb z hz).2
        gcongr; linarith [hz.2.1])
      (q := ⌈2 * K * m⌉₊) (fun w J hJ => by
        rcases J.eq_empty_or_nonempty with rfl | hJne
        · simp
        obtain ⟨y, hy, hmax⟩ := J.exists_max_image sh hJne
        have hyA := (hJ y hy).1
        have h3 := hval (sh y) (hz1 y hyA.1.1).2.1 w J fun z hz => by
          refine ⟨?_, (hJ z hz).2⟩
          have h4 := (ann_floor (hz1 z (hJ z hz).1.1.1).1).2.le
          exact h4.trans (Real.exp_le_exp.mpr (by have : (sh z : ℝ) ≤ sh y := by exact_mod_cast hmax z hz
                                                  linarith))
        have h5 : (J.card : ℝ) ≤ 2 * K * m := by
          have h6 := hyA.2.2
          rw [pow_succ, ← hm] at h6
          nlinarith
        exact_mod_cast h5.trans (Nat.le_ceil _))
    refine h1.trans ?_
    gcongr
    have h7 : (⌈2 * K * m⌉₊ : ℝ) ≤ 4 * K * m := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 2 * K * m by positivity)
      nlinarith
    calc (⌈2 * K * m⌉₊ : ℝ) / (m / 10) ^ 2 ≤ 4 * K * m / (m / 10) ^ 2 := by gcongr
      _ = 400 * K / m := by field_simp; ring
      _ = _ := by rw [hm, pow_add, one_div, inv_pow]; field_simp
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hAj).trans ?_))
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (summable_geometric_two.mul_left _),
    tsum_mul_left, tsum_geometric_two]
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hκ] at hk1
  nlinarith

end SlowGrowth
