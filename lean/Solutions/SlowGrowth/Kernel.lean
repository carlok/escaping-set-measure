import Solutions.SlowGrowth.Basic

/-! The mean of `1 / |z - a|` over a disc. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

lemma vol_ball (a : ℂ) {r : ℝ} (hr : 0 ≤ r) : volume (ball a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, mul_comm Real.pi, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr]
  congr 1
  rw [ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_pos.le]; rfl

lemma lint_inv_ball_zero {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in ball (0:ℂ) r, ENNReal.ofReal (‖z‖⁻¹) = ENNReal.ofReal (2 * Real.pi * r) := by
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  have h1 : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • (ball (0:ℂ) r).indicator (fun z => ENNReal.ofReal (‖z‖⁻¹))
      (Complex.polarCoord.symm p) = (Iio r ×ˢ univ).indicator (1 : ℝ × ℝ → ℝ≥0∞) p := fun p hp => by
    have hp1 : 0 < p.1 := by simpa [polarCoord] using hp.1
    have h2 : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    by_cases h : p.1 < r
    · rw [indicator_of_mem (by simpa [h2, abs_of_pos hp1] using h), indicator_of_mem (by simpa using h), h2, smul_eq_mul,
        ← ENNReal.ofReal_mul hp1.le, mul_inv_cancel₀ hp1.ne']
      simp
    · rw [indicator_of_notMem (by simpa [h2, abs_of_pos hp1] using h), indicator_of_notMem (by simpa using h)]; simp
  have hmt : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  rw [setLIntegral_congr_fun hmt h1, lintegral_indicator_one (measurableSet_Iio.prod MeasurableSet.univ),
    Measure.restrict_apply (measurableSet_Iio.prod MeasurableSet.univ)]
  have h3 : (Iio r ×ˢ univ) ∩ polarCoord.target = Ioo 0 r ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p; simp [polarCoord]; tauto
  rw [h3, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

lemma lint_inv_ball (a : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in ball (0:ℂ) r, ENNReal.ofReal (‖z - a‖⁻¹) ≤ ENNReal.ofReal (3 * Real.pi * r) := by
  have h1 : ∫⁻ z in ball a r, ENNReal.ofReal (‖z - a‖⁻¹) = ENNReal.ofReal (2 * Real.pi * r) := by
    rw [← lint_inv_ball_zero hr, ← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← lintegral_sub_right_eq_self ((ball (0:ℂ) r).indicator fun z => ENNReal.ofReal (‖z‖⁻¹)) a]
    refine lintegral_congr fun z => ?_
    by_cases h : z ∈ ball a r
    · rw [indicator_of_mem h, indicator_of_mem (by simpa [dist_eq_norm] using h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (by simpa [dist_eq_norm] using h)]
  calc ∫⁻ z in ball (0:ℂ) r, ENNReal.ofReal (‖z - a‖⁻¹)
      ≤ ∫⁻ z in ball a r ∪ (ball 0 r \ ball a r), ENNReal.ofReal (‖z - a‖⁻¹) :=
        lintegral_mono_set (by intro z hz; by_cases h : z ∈ ball a r <;> simp_all)
    _ ≤ (∫⁻ z in ball a r, ENNReal.ofReal (‖z - a‖⁻¹)) + ∫⁻ z in ball 0 r \ ball a r, ENNReal.ofReal (‖z - a‖⁻¹) :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (2 * Real.pi * r) + ∫⁻ _z in ball (0:ℂ) r \ ball a r, ENNReal.ofReal r⁻¹ := by
        rw [h1]
        refine add_le_add le_rfl (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun z hz => ?_)
        refine ENNReal.ofReal_le_ofReal (inv_anti₀ hr ?_)
        simpa [dist_eq_norm] using hz.2
    _ ≤ ENNReal.ofReal (2 * Real.pi * r) + ENNReal.ofReal r⁻¹ * ENNReal.ofReal (Real.pi * r ^ 2) := by
        rw [setLIntegral_const, ← vol_ball 0 hr.le]
        gcongr; exact sdiff_subset
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp; ring

/-- On the shell `e^s ≤ |z| < e^(s+1)`, the kernel `e^s / |z - a|` has bounded logarithmic integral. -/
lemma lint_la_inv (a : ℂ) (s : ℝ) :
    ∫⁻ z in ann s (s + 1), ENNReal.ofReal (Real.exp s / ‖z - a‖) ∂la ≤ ENNReal.ofReal (9 * Real.pi) := by
  have hA : MeasurableSet (ann s (s + 1)) :=
    (measurableSet_le measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)
  have hs := Real.exp_pos s
  unfold la
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) hA]
  calc _ ≤ ∫⁻ z in ann s (s + 1), ENNReal.ofReal (Real.exp s)⁻¹ * ENNReal.ofReal (‖z - a‖⁻¹) := by
        refine setLIntegral_mono' hA fun z hz => ?_
        simp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (‖z‖ ^ 2)⁻¹ ≤ (Real.exp s ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hs.le hz.1 2)
        calc (‖z‖ ^ 2)⁻¹ * (Real.exp s / ‖z - a‖) ≤ (Real.exp s ^ 2)⁻¹ * (Real.exp s / ‖z - a‖) := by gcongr
          _ = _ := by field_simp
    _ = ENNReal.ofReal (Real.exp s)⁻¹ * ∫⁻ z in ann s (s + 1), ENNReal.ofReal (‖z - a‖⁻¹) := by
        rw [lintegral_const_mul']; exact ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp s)⁻¹ * ENNReal.ofReal (3 * Real.pi * Real.exp (s + 1)) := by
        gcongr
        refine (lintegral_mono_set fun z hz => ?_).trans (lint_inv_ball a (Real.exp_pos _))
        simpa using hz.2
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.exp_add]
        have := Real.exp_one_lt_d9
        field_simp
        nlinarith [Real.pi_pos]

end SlowGrowth
