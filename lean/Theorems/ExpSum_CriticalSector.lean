import Definitions.Def_ExpSum

open MeasureTheory Filter Bornology Topology

namespace ExpSum

theorem escaping_null_of_critical_sector {q : ℕ} (a b : Fin q → ℂ) (ha : ∀ j, a j ≠ 0)
    (hb : Function.Injective b)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) (h0 : Tendsto (expSum a b) (cobounded ℂ ⊓ 𝓟 (sector θ₁ θ₂)) (𝓝 0))
    (hS : ∃ δ κ L : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ c : ℂ, deriv (expSum a b) c = 0 →
      L ≤ ‖fun j => a j * Complex.exp (b j * c)‖ →
      κ * ‖fun j => a j * Complex.exp (b j * c)‖ ≤ ‖expSum a b c‖ ∧
      ∀ j, (b j * expSum a b c).re ≤ -(δ * ‖expSum a b c‖)) :
    volume {z : ℂ | Tendsto (fun n : ℕ => ‖(expSum a b)^[n] z‖) atTop atTop} = 0 := by sorry

end ExpSum
