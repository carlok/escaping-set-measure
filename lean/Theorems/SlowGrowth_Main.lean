import Mathlib

open MeasureTheory Filter
open scoped ENNReal

/-- Let `f` be entire and not a polynomial, with `|f z| ≤ exp ((log |z|)^b)` for all large `|z|`. Then the points of
`1 < |z| < e^S` that do not escape have logarithmic area `O(log S)`. Hence the escaping set has infinite logarithmic
area and positive area. -/
theorem SlowGrowth.escaping_area_of_slow_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) {b R₀ : ℝ}
    (hg : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖f z‖ ≤ Real.exp (Real.log ‖z‖ ^ b)) :
    (∃ C : ℝ, ∀ S : ℝ, 2 ≤ S →
      (volume.withDensity fun z : ℂ => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹))
        {z | 1 < ‖z‖ ∧ ‖z‖ < Real.exp S ∧ ¬ Tendsto (fun n => ‖f^[n] z‖) atTop atTop} ≤ ENNReal.ofReal (C * Real.log S)) ∧
    (volume.withDensity fun z : ℂ => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)) {z | Tendsto (fun n => ‖f^[n] z‖) atTop atTop} = ⊤ ∧
    0 < volume {z | Tendsto (fun n => ‖f^[n] z‖) atTop atTop} := by sorry
