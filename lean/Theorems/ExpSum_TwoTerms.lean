import Definitions.Def_ExpSum

open MeasureTheory Filter

namespace ExpSum

theorem escaping_null_two_terms {a₁ a₂ b₁ b₂ c : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb : b₁ ≠ b₂)
    (hc : deriv (expSum ![a₁, a₂] ![b₁, b₂]) c = 0)
    (hv₁ : (b₁ * expSum ![a₁, a₂] ![b₁, b₂] c).re < 0)
    (hv₂ : (b₂ * expSum ![a₁, a₂] ![b₁, b₂] c).re < 0)
    (hp : ∃ p : ℤ, (b₁ / (b₂ - b₁)).re = p) :
    volume {z : ℂ | Tendsto (fun n : ℕ => ‖(expSum ![a₁, a₂] ![b₁, b₂])^[n] z‖) atTop atTop} = 0 := by sorry

end ExpSum
