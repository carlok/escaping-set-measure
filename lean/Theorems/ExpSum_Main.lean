import Definitions.Def_ExpSum

open MeasureTheory Filter Bornology Topology

namespace ExpSum

theorem log_growth {q : ℕ} (a b : Fin q → ℂ) (ha : ∀ j, a j ≠ 0) (hb : Function.Injective b) {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂)
    (h0 : Tendsto (expSum a b) (cobounded ℂ ⊓ 𝓟 (sector θ₁ θ₂)) (𝓝 0)) :
    (∀ᵐ z : ℂ, Tendsto (fun n : ℕ => ‖(expSum a b)^[n] z‖) atTop atTop →
      (fun n : ℕ => Real.log ‖(expSum a b)^[n] z‖) =O[atTop] fun n : ℕ => (q : ℝ) ^ n) ∧
    ∀ R₀ : ℝ, Tendsto (fun n : ℕ => (maxMod (expSum a b))^[n] R₀) atTop atTop →
      volume (fastEscaping (expSum a b) R₀) = 0 := by sorry

end ExpSum
