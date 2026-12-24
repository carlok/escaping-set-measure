import Definitions.Def_ZorichMap

open MeasureTheory Filter Topology

namespace ZorichMap

theorem escapingSet_null {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {ρ : ℝ}
    {h : (ι → ℝ) → (ι → ℝ) × ℝ} {F : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ} (hF : IsZorichMap ρ h F)
    (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) (b : (ι → ℝ) × ℝ) :
    (∃ R : ℝ, ∀ᵐ z : (ι → ℝ) × ℝ, ∃ᶠ n : ℕ in atTop, ‖(fun w => A (F w) + b)^[n] z‖ ≤ R) ∧
      volume {z : (ι → ℝ) × ℝ |
        Tendsto (fun n : ℕ => ‖(fun w => A (F w) + b)^[n] z‖) atTop atTop} = 0 := by sorry

end ZorichMap
