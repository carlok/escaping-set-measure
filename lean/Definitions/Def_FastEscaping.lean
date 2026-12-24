import Mathlib

/-! The maximum modulus, the fast escaping set and the quite fast escaping set of an entire function. -/

open Set Metric

namespace SlowGrowth

/-- The maximum modulus `M(r, f)`. -/
noncomputable def maxMod (f : ℂ → ℂ) (r : ℝ) : ℝ := sSup ((fun z => ‖f z‖) '' closedBall 0 r)

/-- The points whose orbit grows at least as fast as the iterates of `μ(r) = M(r, f)^ε`. As usual, these start at a radius
`R` such that `μ(r) > r` for `r ≥ R`. -/
def level (f : ℂ → ℂ) (ε : ℝ) : Set ℂ :=
  {z | ∃ R : ℝ, 0 < R ∧ (∀ r, R ≤ r → r < maxMod f r ^ ε) ∧
    ∃ l : ℕ, ∀ n : ℕ, (fun r => maxMod f r ^ ε)^[n] R ≤ ‖f^[n + l] z‖}

/-- The fast escaping set `A(f)`. -/
def fastEscapingSet (f : ℂ → ℂ) : Set ℂ := level f 1

/-- The quite fast escaping set `Q(f)` of Rippon and Stallard. -/
def quiteFastEscapingSet (f : ℂ → ℂ) : Set ℂ := {z | ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ z ∈ level f ε}

end SlowGrowth
