import Solutions.Zorich.Final

/-! Theorem A of the paper, with the statement of `Theorems/ZorichMap_Main.lean`. -/

open MeasureTheory Filter Topology

namespace ZorichMap

theorem theorem_A {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {ρ : ℝ}
    {h : (ι → ℝ) → (ι → ℝ) × ℝ} {F : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ} (hF : IsZorichMap ρ h F)
    (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) (b : (ι → ℝ) × ℝ) :
    (∃ R : ℝ, ∀ᵐ z : (ι → ℝ) × ℝ, ∃ᶠ n : ℕ in atTop, ‖(fun w => A (F w) + b)^[n] z‖ ≤ R) ∧
      volume {z : (ι → ℝ) × ℝ |
        Tendsto (fun n : ℕ => ‖(fun w => A (F w) + b)^[n] z‖) atTop atTop} = 0 :=
  ⟨hF.recurrent_linear A b, hF.escaping_null_linear A b⟩

/-- Question 10.4 in the survey of Bergweiler and Rempe: the escaping set of `l F` is a null set for every real
`l ≠ 0`. -/
theorem question_10_4 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {ρ : ℝ}
    {h : (ι → ℝ) → (ι → ℝ) × ℝ} {F : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ} (hF : IsZorichMap ρ h F) {l : ℝ} (hl : l ≠ 0) :
    volume {z : (ι → ℝ) × ℝ | Tendsto (fun n : ℕ => ‖(fun w => l • F w)^[n] z‖) atTop atTop} = 0 := by
  have := hF.escaping_null hl 0
  simpa only [add_zero] using this

end ZorichMap
