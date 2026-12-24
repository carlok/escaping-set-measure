import Mathlib

/-! Definitions for the statement on sums of exponentials. -/

open Set Metric

namespace ExpSum

/-- The sum of exponentials `a₁ exp (b₁ z) + … + a_q exp (b_q z)`. -/
noncomputable def expSum {q : ℕ} (a b : Fin q → ℂ) (z : ℂ) : ℂ := ∑ j, a j * Complex.exp (b j * z)

/-- The open sector `θ₁ < arg z < θ₂` with vertex `0`. -/
def sector (θ₁ θ₂ : ℝ) : Set ℂ := {z | ∃ r θ : ℝ, 0 < r ∧ θ₁ < θ ∧ θ < θ₂ ∧ z = r * Complex.exp (θ * Complex.I)}

/-- The maximum modulus `M(r, f)`. -/
noncomputable def maxMod (f : ℂ → ℂ) (r : ℝ) : ℝ := sSup ((fun z => ‖f z‖) '' closedBall 0 r)

/-- The fast escaping set `A(f)`: for some `ℓ`, `|f^{n+ℓ}(z)| ≥ Mⁿ(R₀, f)` for all `n`. -/
noncomputable def fastEscaping (f : ℂ → ℂ) (R₀ : ℝ) : Set ℂ :=
  {z | ∃ ℓ : ℕ, ∀ n : ℕ, (maxMod f)^[n] R₀ ≤ ‖f^[n + ℓ] z‖}

end ExpSum
