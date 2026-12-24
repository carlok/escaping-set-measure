import Definitions.Def_FastEscaping

open MeasureTheory Filter
open scoped ENNReal

theorem SlowGrowth.fast_escaping_area_of_slow_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) {b R₀ : ℝ}
    (hg : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖f z‖ ≤ Real.exp (Real.log ‖z‖ ^ b)) :
    (∃ C : ℝ, ∀ S : ℝ, 2 ≤ S →
      (volume.withDensity fun z : ℂ => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹))
        {z | 1 < ‖z‖ ∧ ‖z‖ < Real.exp S ∧ z ∉ SlowGrowth.quiteFastEscapingSet f} ≤ ENNReal.ofReal (C * Real.log S)) ∧
    (∃ C : ℝ, ∀ S : ℝ, 2 ≤ S →
      (volume.withDensity fun z : ℂ => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹))
        {z | 1 < ‖z‖ ∧ ‖z‖ < Real.exp S ∧ z ∉ SlowGrowth.fastEscapingSet f} ≤ ENNReal.ofReal (C * Real.log S ^ 3)) ∧
    (volume.withDensity fun z : ℂ => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)) (SlowGrowth.fastEscapingSet f) = ⊤ ∧
    0 < volume (SlowGrowth.fastEscapingSet f) ∧ dimH (SlowGrowth.fastEscapingSet f) = 2 ∧
    SlowGrowth.fastEscapingSet f ⊆ SlowGrowth.quiteFastEscapingSet f ∧
    SlowGrowth.quiteFastEscapingSet f ⊆ {z | Tendsto (fun n => ‖f^[n] z‖) atTop atTop} := by sorry
