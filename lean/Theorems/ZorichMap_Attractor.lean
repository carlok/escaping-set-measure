import Definitions.Def_ZorichMap

open MeasureTheory Filter Topology

namespace ZorichMap

theorem ae_attracted {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {ρ : ℝ}
    {h : (ι → ℝ) → (ι → ℝ) × ℝ} {F : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ} (hF : IsZorichMap ρ h F) :
    ∃ a₀ : ℝ, ∀ a ≥ a₀, ∃ ξ : (ι → ℝ) × ℝ, F ξ - (0, a) = ξ ∧
      (∀ᶠ z in 𝓝 ξ, Tendsto (fun n : ℕ => (fun w => F w - (0, a))^[n] z) atTop (𝓝 ξ)) ∧
      ∀ᵐ z : (ι → ℝ) × ℝ, Tendsto (fun n : ℕ => (fun w => F w - (0, a))^[n] z) atTop (𝓝 ξ) := by sorry

end ZorichMap
