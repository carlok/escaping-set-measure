import Mathlib

namespace ZorichMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reflection of `x` in the hyperplane `x i = c`. -/
def reflAt (i : ι) (c : ℝ) (x : ι → ℝ) : ι → ℝ := Function.update x i (2 * c - x i)

/-- Reflection of `ℝ^ι × ℝ` in the hyperplane of height zero. -/
def reflHeight (w : (ι → ℝ) × ℝ) : (ι → ℝ) × ℝ := (w.1, -w.2)

/-- The cube `[-ρ, ρ]^ι`. -/
def cubeQ (ι : Type*) (ρ : ℝ) : Set (ι → ℝ) := {x | ∀ i, |x i| ≤ ρ}

/-- `F` is the Zorich map of `ℝ^ι × ℝ` built from `h`. Here `h` is a bi-Lipschitz map of the cube `[-ρ, ρ]^ι`
onto the closed upper half of the Euclidean unit sphere, `F (x, t) = eᵗ h(x)` for `x` in the cube, and `F` is
continued to the whole space by reflections in the faces of the beam over the cube (in the domain) and in the
hyperplane of height zero (in the range). The Lipschitz conditions are written with the maximum norm, which is
equivalent to the Euclidean norm. -/
structure IsZorichMap (ρ : ℝ) (h : (ι → ℝ) → (ι → ℝ) × ℝ) (F : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ) : Prop where
  ρ_pos : 0 < ρ
  upper : ∃ L : ℝ, ∀ x ∈ cubeQ ι ρ, ∀ y ∈ cubeQ ι ρ, ‖h x - h y‖ ≤ L * ‖x - y‖
  lower : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ cubeQ ι ρ, ∀ y ∈ cubeQ ι ρ, c * ‖x - y‖ ≤ ‖h x - h y‖
  image : h '' cubeQ ι ρ = {w | (∑ i, w.1 i ^ 2) + w.2 ^ 2 = 1 ∧ 0 ≤ w.2}
  beam : ∀ x ∈ cubeQ ι ρ, ∀ t, F (x, t) = Real.exp t • h x
  refl_pos : ∀ i x t, F (reflAt i ρ x, t) = reflHeight (F (x, t))
  refl_neg : ∀ i x t, F (reflAt i (-ρ) x, t) = reflHeight (F (x, t))

end ZorichMap
