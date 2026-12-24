import Solutions.SlowGrowth.Markov

/-! From a small bad set and a contracting pullback to few non-escaping points. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

/-- Points of the annulus whose orbit enters `W` for the first time at step `j`. The radii grow along `P`. -/
def hit (f : ℂ → ℂ) (W : Set ℂ) (s₁ : ℝ) (P : ℝ → ℝ) : ℕ → ℝ → Set ℂ
  | 0, S => {z | z ∈ ann s₁ S ∧ z ∈ W}
  | j + 1, S => {z | z ∈ ann s₁ S ∧ z ∉ W ∧ f z ∈ hit f W s₁ P j (P S)}

variable {f : ℂ → ℂ} {W : Set ℂ} {s₁ : ℝ} {P : ℝ → ℝ}

lemma meas_hit (hf : Measurable f) (hW : MeasurableSet W) (j : ℕ) : ∀ S, MeasurableSet (hit f W s₁ P j S) := by
  induction j with
  | zero => exact fun S => (meas_ann s₁ S).inter hW
  | succ j ih => exact fun S => (meas_ann s₁ S).inter (hW.compl.inter (hf (ih (P S))))

theorem escape (hf : Measurable f) (hW : MeasurableSet W) (h2 : ∀ z, z ∉ W → 2 * ‖z‖ ≤ ‖f z‖)
    (hP : ∀ S, s₁ ≤ S → s₁ ≤ P S ∧ ∀ z ∈ ann s₁ S, ‖f z‖ < Real.exp (P S))
    {ℓ : ℝ → ℝ} (hl : ∀ S, s₁ ≤ S → 0 ≤ ℓ S) {β κ : ℝ} (hκ : 0 ≤ κ) (hβκ : κ * β ≤ 1 / 2)
    (hlP : ∀ S, s₁ ≤ S → ℓ (P S) ≤ β * ℓ S) (h0 : ∀ S, s₁ ≤ S → la (W ∩ ann s₁ S) ≤ ENNReal.ofReal (ℓ S))
    (hpull : ∀ E, MeasurableSet E → la {z | Real.exp s₁ ≤ ‖z‖ ∧ z ∉ W ∧ f z ∈ E} ≤ ENNReal.ofReal κ * la E)
    {S : ℝ} (hS : s₁ ≤ S) :
    la {z | z ∈ ann s₁ S ∧ ¬ Tendsto (fun n => ‖f^[n] z‖) atTop atTop} ≤ ENNReal.ofReal (2 * ℓ S) := by
  have hj : ∀ j : ℕ, ∀ S, s₁ ≤ S → la (hit f W s₁ P j S) ≤ ENNReal.ofReal ((1 / 2) ^ j * ℓ S) := by
    intro j
    induction j with
    | zero => 
      intro S hS
      refine (measure_mono fun z hz => ?_).trans ((h0 S hS).trans (by simp))
      exact ⟨hz.2, hz.1⟩
    | succ j ih =>
      intro S hS
      refine (measure_mono fun z hz => ?_).trans ((hpull _ (meas_hit (s₁ := s₁) (P := P) hf hW j (P S))).trans ?_)
      · exact ⟨hz.1.1, hz.2.1, hz.2.2⟩
      · refine (mul_le_mul_right (ih (P S) (hP S hS).1) _).trans ?_
        rw [← ENNReal.ofReal_mul hκ]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 := hlP S hS
        have h4 := hl S hS
        have h5 : κ * ℓ (P S) ≤ 1 / 2 * ℓ S := by nlinarith
        calc κ * ((1 / 2) ^ j * ℓ (P S)) = (1 / 2) ^ j * (κ * ℓ (P S)) := by ring
          _ ≤ (1 / 2) ^ j * (1 / 2 * ℓ S) := by gcongr
          _ = _ := by ring
  have hes := Real.exp_pos s₁
  have hin : ∀ j : ℕ, ∀ S, s₁ ≤ S → ∀ z ∈ ann s₁ S, (∀ i < j, f^[i] z ∉ W) → f^[j] z ∈ W → z ∈ hit f W s₁ P j S := by
    intro j
    induction j with
    | zero => exact fun S _ z hz _ h => ⟨hz, h⟩
    | succ j ih =>
      intro S hS z hz h3 h4
      have h5 : z ∉ W := h3 0 (Nat.succ_pos j)
      refine ⟨hz, h5, ih (P S) (hP S hS).1 (f z) ⟨?_, (hP S hS).2 z hz⟩ (fun i hi => ?_) h4⟩
      · linarith [h2 z h5, hz.1]
      · exact h3 (i + 1) (Nat.succ_lt_succ hi)
  have hsub : {z | z ∈ ann s₁ S ∧ ¬ Tendsto (fun n => ‖f^[n] z‖) atTop atTop} ⊆ ⋃ j, hit f W s₁ P j S := by
    rintro z ⟨hz, hne⟩
    have h3 : ∃ j, f^[j] z ∈ W := by
      by_contra hc
      push Not at hc
      refine hne ?_
      have h4 : ∀ n : ℕ, 2 ^ n * ‖z‖ ≤ ‖f^[n] z‖ := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', pow_succ]
          linarith [h2 _ (hc n)]
      exact tendsto_atTop_mono h4 ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (hes.trans_le hz.1))
    classical
    exact mem_iUnion.mpr ⟨Nat.find h3, hin _ S hS z hz (fun i hi => Nat.find_min h3 hi) (Nat.find_spec h3)⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun j => hj j S hS).trans ?_))
  have hsm : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j * ℓ S := summable_geometric_two.mul_right _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by positivity) (hl S hS)) hsm, tsum_mul_right, tsum_geometric_two]

end SlowGrowth
