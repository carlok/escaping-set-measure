import Definitions.Def_ExpSum

open MeasureTheory Filter Bornology Topology

namespace ExpSum

theorem escaping_null_of_deriv {q : ℕ} (a b : Fin q → ℂ) (ha : ∀ j, a j ≠ 0) (hb : Function.Injective b)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) (h0 : Tendsto (expSum a b) (cobounded ℂ ⊓ 𝓟 (sector θ₁ θ₂)) (𝓝 0))
    (hH : ∃ m M L : ℝ, 0 < m ∧ ∀ w : ℂ, L ≤ ‖fun j => a j * Complex.exp (b j * w)‖ →
      ‖deriv (expSum a b) w‖ < m * ‖fun j => a j * Complex.exp (b j * w)‖ →
      ‖fun j => a j * Complex.exp (b j * expSum a b w)‖ ≤ M) :
    volume {z : ℂ | Tendsto (fun n : ℕ => ‖(expSum a b)^[n] z‖) atTop atTop} = 0 := by sorry

end ExpSum
