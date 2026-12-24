import Mathlib

/-! Slowly growing entire functions: notation. The zeros of `f` are `a i`, `i : ι`, with multiplicity. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

/-- Logarithmic area. -/
noncomputable def la : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)

/-- The annulus `e^s ≤ |z| < e^t`. -/
def ann (s t : ℝ) : Set ℂ := {z | Real.exp s ≤ ‖z‖ ∧ ‖z‖ < Real.exp t}

variable {ι : Type} (a : ι → ℂ)

/-- The number of zeros in `|z| ≤ e^s`. -/
noncomputable def cnt (s : ℝ) : ℝ := ∑' i, if ‖a i‖ ≤ Real.exp s then (1 : ℝ) else 0

/-- The smoothed number of zeros. -/
noncomputable def T (s : ℝ) : ℝ := ∑' i, min 1 (Real.exp s / ‖a i‖)

/-- `log ∏ (1 + e^s / |a i|)`. -/
noncomputable def Ph (s : ℝ) : ℝ := ∑' i, Real.log (1 + Real.exp s / ‖a i‖)

/-- The kernel of the zeros with `e^(s-2) < |a i| ≤ e^(s+4)`. -/
noncomputable def ker (s : ℝ) (z : ℂ) (i : ι) : ℝ :=
  if Real.exp (s - 2) < ‖a i‖ ∧ ‖a i‖ ≤ Real.exp (s + 4) then Real.exp s / ‖z - a i‖ else 0

/-- The sum of the local kernels. -/
noncomputable def G (s : ℝ) (z : ℂ) : ℝ := ∑' i, ker a s z i

/-- `f` is entire, `f 0 ≠ 0`, and `f` is `f 0 * ∏ (1 - z / a i)`, in the form of its logarithm and its logarithmic
derivative. There are infinitely many zeros, and their number grows like a power of `log r`. -/
structure Factored (f : ℂ → ℂ) (a : ι → ℂ) : Prop where
  diff : Differentiable ℂ f
  zero : f 0 ≠ 0
  ne : ∀ i, a i ≠ 0
  root : ∀ i, f (a i) = 0
  inf : Infinite ι
  summ : Summable fun i => ‖a i‖⁻¹
  log_norm : ∀ z, f z ≠ 0 → HasSum (fun i => Real.log ‖1 - z / a i‖) (Real.log ‖f z‖ - Real.log ‖f 0‖)
  log_deriv : ∀ z, f z ≠ 0 → HasSum (fun i => (z - a i)⁻¹) (deriv f z / f z)
  growth : ∃ C : ℝ, ∃ b : ℕ, 1 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ∀ J : Finset ι, (∀ i ∈ J, ‖a i‖ ≤ Real.exp s) →
    (J.card : ℝ) ≤ C * (1 + s) ^ b

/-- The bad set: `|f z| < 2 |z|`, or the logarithmic derivative is small. -/
def bad (f : ℂ → ℂ) (a : ι → ℂ) (c : ℝ) : Set ℂ :=
  {z | ‖f z‖ < 2 * ‖z‖ ∨ ‖z‖ * ‖deriv f z‖ < c * T a (⌊Real.log ‖z‖⌋₊ + 4) * ‖f z‖}

end SlowGrowth
