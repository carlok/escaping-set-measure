import Solutions.SlowGrowth.Kernel
import Solutions.SlowGrowth.Counts

/-! Logarithmic area of annuli, and the set where the local kernel sum is large. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

lemma meas_ann (s t : ℝ) : MeasurableSet (ann s t) :=
  (measurableSet_le measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)

lemma la_ann {s t : ℝ} (hst : s ≤ t) : la (ann s t) = ENNReal.ofReal (2 * Real.pi * (t - s)) := by
  unfold la
  have hes := Real.exp_pos s
  rw [withDensity_apply _ (meas_ann s t), ← lintegral_indicator (meas_ann s t), ← Complex.lintegral_comp_polarCoord_symm]
  have h1 : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • (ann s t).indicator (fun z => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹))
      (Complex.polarCoord.symm p) = (Ico (Real.exp s) (Real.exp t) ×ˢ univ).indicator
        (fun p : ℝ × ℝ => ENNReal.ofReal (p.1⁻¹)) p := fun p hp => by
    have hp1 : 0 < p.1 := by simpa [polarCoord] using hp.1
    have h2 : ‖Complex.polarCoord.symm p‖ = p.1 := by rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    by_cases h : Real.exp s ≤ p.1 ∧ p.1 < Real.exp t
    · rw [indicator_of_mem (by simpa [ann, h2, abs_of_pos hp1] using h), indicator_of_mem (by simpa using h), h2, smul_eq_mul,
        ← ENNReal.ofReal_mul hp1.le]
      congr 1; field_simp
    · rw [indicator_of_notMem (by simpa [ann, h2, abs_of_pos hp1] using h), indicator_of_notMem (by simpa using h)]; simp
  have hmt : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hms : MeasurableSet (Ico (Real.exp s) (Real.exp t) ×ˢ (univ : Set ℝ)) := measurableSet_Ico.prod MeasurableSet.univ
  rw [setLIntegral_congr_fun hmt h1, lintegral_indicator hms, Measure.restrict_restrict hms]
  have h3 : (Ico (Real.exp s) (Real.exp t) ×ˢ univ) ∩ polarCoord.target =
      Ico (Real.exp s) (Real.exp t) ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p; simp only [polarCoord, mem_inter_iff, mem_prod, mem_univ, and_true, mem_Ioi]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hes.trans_le h.1.1, h.2⟩⟩
  have h4 : ∫⁻ x in Ico (Real.exp s) (Real.exp t), ENNReal.ofReal x⁻¹ = ENNReal.ofReal (t - s) := by
    have hle := Real.exp_le_exp.mpr hst
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Icc (Real.exp s) (Real.exp t)) :=
      continuousOn_inv₀.mono fun x hx => (hes.trans_le hx.1).ne'
    rw [setLIntegral_congr Ico_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun x hx => (inv_pos.mpr (hes.trans hx.1)).le)),
      ← intervalIntegral.integral_of_le hle, integral_inv_of_pos hes (Real.exp_pos t), ← Real.exp_sub, Real.log_exp]
  rw [h3, Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, h4, ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

variable {ι : Type} {a : ι → ℂ}

lemma countable_index (ha : ∀ i, a i ≠ 0) (h : Summable fun i => ‖a i‖⁻¹) : Countable ι := by
  have h1 := h.countable_support
  rw [show Function.support (fun i => ‖a i‖⁻¹) = univ by ext i; simp [ha i]] at h1
  exact countable_univ_iff.mp h1

/-- The set where the local sum is at least `t` has small logarithmic area. -/
theorem markov (ha : ∀ i, a i ≠ 0) (h : Summable fun i => ‖a i‖⁻¹) (hk : ∀ s z, Summable (ker a s z)) (s : ℝ) {t : ℝ}
    (ht : 0 < t) : la {z | z ∈ ann s (s + 1) ∧ t ≤ G a s z} ≤
      ENNReal.ofReal (9 * Real.pi * (cnt a (s + 4) - cnt a (s - 2)) / t) := by
  have := countable_index ha h
  have hk0 : ∀ z i, 0 ≤ ker a s z i := fun z i => by unfold ker; positivity
  have hkm : ∀ i, Measurable fun z => ENNReal.ofReal (ker a s z i) := fun i => by
    unfold ker; split_ifs <;> fun_prop
  have hsum : Summable fun i => (if ‖a i‖ ≤ Real.exp (s + 4) then (1:ℝ) else 0) -
      (if ‖a i‖ ≤ Real.exp (s - 2) then (1:ℝ) else 0) := (summ_cnt ha h _).sub (summ_cnt ha h _)
  have hnn : ∀ i, 0 ≤ (if ‖a i‖ ≤ Real.exp (s + 4) then (1:ℝ) else 0) -
      (if ‖a i‖ ≤ Real.exp (s - 2) then (1:ℝ) else 0) := fun i => by
    have := Real.exp_le_exp.mpr (show s - 2 ≤ s + 4 by linarith)
    split_ifs <;> linarith
  have hint : ∫⁻ z in ann s (s + 1), ∑' i, ENNReal.ofReal (ker a s z i) ∂la ≤
      ENNReal.ofReal (9 * Real.pi * (cnt a (s + 4) - cnt a (s - 2))) := by
    rw [lintegral_tsum fun i => (hkm i).aemeasurable]
    unfold cnt
    rw [← (summ_cnt ha h _).tsum_sub (summ_cnt ha h _), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_tsum_of_nonneg hnn hsum, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    unfold ker
    by_cases h1 : Real.exp (s - 2) < ‖a i‖ ∧ ‖a i‖ ≤ Real.exp (s + 4)
    · simp only [if_pos h1, if_pos h1.2, if_neg (not_le.mpr h1.1), sub_zero, ENNReal.ofReal_one, mul_one]
      exact lint_la_inv (a i) s
    · simp [if_neg h1]
  have hm : Measurable fun z => ∑' i, ENNReal.ofReal (ker a s z i) := Measurable.ennreal_tsum hkm
  have h2 := mul_meas_ge_le_lintegral (μ := la.restrict (ann s (s + 1))) hm (ENNReal.ofReal t)
  have h3 : la {z | z ∈ ann s (s + 1) ∧ t ≤ G a s z} ≤
      (la.restrict (ann s (s + 1))) {z | ENNReal.ofReal t ≤ ∑' i, ENNReal.ofReal (ker a s z i)} := by
    rw [Measure.restrict_apply (measurableSet_le measurable_const hm)]
    refine measure_mono fun z hz => ⟨?_, hz.1⟩
    show ENNReal.ofReal t ≤ _
    rw [← ENNReal.ofReal_tsum_of_nonneg (hk0 z) (hk s z)]
    exact ENNReal.ofReal_le_ofReal hz.2
  rw [ENNReal.ofReal_div_of_pos ht, ENNReal.le_div_iff_mul_le (.inl (by simpa using ht)) (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (mul_le_mul_right h3 _).trans (h2.trans hint)

end SlowGrowth
