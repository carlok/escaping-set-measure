import Solutions.Zorich.Basin

open MeasureTheory Filter Topology

namespace ZorichMap

/-- **Corollary 1.1.** For large `a` the map `F - (0, …, 0, a)` has a fixed point which attracts a neighbourhood of
itself and almost every point of the space. -/
theorem corollary_1_1 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {ρ : ℝ}
    {h : (ι → ℝ) → (ι → ℝ) × ℝ} {F : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ} (hF : IsZorichMap ρ h F) :
    ∃ a₀ : ℝ, ∀ a ≥ a₀, ∃ ξ : (ι → ℝ) × ℝ, F ξ - (0, a) = ξ ∧
      (∀ᶠ z in 𝓝 ξ, Tendsto (fun n : ℕ => (fun w => F w - (0, a))^[n] z) atTop (𝓝 ξ)) ∧
      ∀ᵐ z : (ι → ℝ) × ℝ, Tendsto (fun n : ℕ => (fun w => F w - (0, a))^[n] z) atTop (𝓝 ξ) :=
  hF.ae_attracted

end ZorichMap
