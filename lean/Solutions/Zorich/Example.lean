import Mathlib
import Solutions.Zorich.Final

/-! The definition of a Zorich map is satisfiable: in dimension two the exponential map is an example. -/

open MeasureTheory Set Real Filter
open scoped BigOperators ENNReal Topology NNReal

namespace ZorichMap

/-- The parametrisation of the upper half circle. -/
noncomputable def hExp (x : Fin 1 → ℝ) : (Fin 1 → ℝ) × ℝ := (fun _ => Real.sin (x 0), Real.cos (x 0))

/-- `(x,t) ↦ eᵗ (sin x, cos x)`, the exponential map in real coordinates. -/
noncomputable def FExp (z : (Fin 1 → ℝ) × ℝ) : (Fin 1 → ℝ) × ℝ := rexp z.2 • hExp z.1

lemma norm_fin1 (v : Fin 1 → ℝ) : ‖v‖ = |v 0| := by
  rw [Pi.norm_def]; simp

theorem isZorichMap_exp : IsZorichMap (π / 2) hExp FExp where
  ρ_pos := by positivity
  upper := by
    refine ⟨1, fun x _ y _ => ?_⟩
    have h1 : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| := by
      have := Real.lipschitzWith_sin.dist_le_mul (x 0) (y 0); simpa [Real.dist_eq] using this
    have h2 : |Real.cos (x 0) - Real.cos (y 0)| ≤ |x 0 - y 0| := by
      have := Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0); simpa [Real.dist_eq] using this
    rw [one_mul, norm_fin1 (x - y)]
    refine max_le ?_ ?_
    · rw [norm_fin1]; simpa [hExp] using h1
    · rw [Real.norm_eq_abs]; simpa [hExp] using h2
  lower := by
    refine ⟨1 / π, by positivity, fun x hx y hy => ?_⟩
    set d := x 0 - y 0 with hd
    have hdπ : |d| ≤ π := by
      have h1 := abs_le.mp (hx 0); have h2 := abs_le.mp (hy 0)
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h1 := Real.cos_le_one_sub_mul_cos_sq hdπ
    have h2 : Real.cos d = Real.cos (x 0) * Real.cos (y 0) + Real.sin (x 0) * Real.sin (y 0) := Real.cos_sub _ _
    set m := ‖hExp x - hExp y‖ with hm
    have hs : |Real.sin (x 0) - Real.sin (y 0)| ≤ m := by
      have := norm_fst_le (hExp x - hExp y); rw [norm_fin1] at this; exact this
    have hc : |Real.cos (x 0) - Real.cos (y 0)| ≤ m := by
      have := norm_snd_le (hExp x - hExp y); rw [Real.norm_eq_abs] at this; exact this
    have hm0 : 0 ≤ m := norm_nonneg _
    have hs2 : (Real.sin (x 0) - Real.sin (y 0)) ^ 2 ≤ m ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    have hc2 : (Real.cos (x 0) - Real.cos (y 0)) ^ 2 ≤ m ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    have h3 : 2 / π ^ 2 * d ^ 2 ≤ m ^ 2 := by
      have e1 := Real.sin_sq_add_cos_sq (x 0)
      have e2 := Real.sin_sq_add_cos_sq (y 0)
      nlinarith
    rw [norm_fin1]
    refine abs_le_of_sq_le_sq' ?_ hm0 |>.2
    have h4 : (1 / π * |(x - y) 0|) ^ 2 = 1 / π ^ 2 * d ^ 2 := by
      rw [mul_pow, sq_abs]; simp [hd]
    rw [h4]
    refine le_trans ?_ h3
    gcongr; norm_num
  image := by
    ext w
    simp only [mem_image, mem_ofPred_eq, Fin.sum_univ_one]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Real.sin_sq_add_cos_sq _, Real.cos_nonneg_of_mem_Icc ?_⟩
      have := abs_le.mp (hx 0); exact ⟨by linarith [this.1], this.2⟩
    · rintro ⟨h1, h2⟩
      have h3 : -1 ≤ w.1 0 := by nlinarith [sq_nonneg w.2]
      have h4 : w.1 0 ≤ 1 := by nlinarith [sq_nonneg w.2]
      refine ⟨fun _ => Real.arcsin (w.1 0), fun _ => ?_, ?_⟩
      · rw [abs_le]; exact ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      · refine Prod.ext ?_ ?_
        · ext i; rw [Subsingleton.elim i 0]; simp [hExp, Real.sin_arcsin h3 h4]
        · simp only [hExp]
          rw [Real.cos_arcsin, show 1 - w.1 0 ^ 2 = w.2 ^ 2 by linarith, Real.sqrt_sq h2]
  beam := fun x _ t => rfl
  refl_pos := fun i x t => by
    have hi : i = 0 := Subsingleton.elim _ _
    have h1 : reflAt i (π / 2) x 0 = π - x 0 := by rw [hi]; simp [reflAt]; ring
    refine Prod.ext ?_ ?_
    · ext j; simp [FExp, hExp, reflHeight, h1, Real.sin_pi_sub]
    · simp [FExp, hExp, reflHeight, h1, Real.cos_pi_sub]
  refl_neg := fun i x t => by
    have hi : i = 0 := Subsingleton.elim _ _
    have h1 : reflAt i (-(π / 2)) x 0 = -(x 0 + π) := by rw [hi]; simp [reflAt]; ring
    have h2 : Real.sin (reflAt i (-(π / 2)) x 0) = Real.sin (x 0) := by
      rw [h1, Real.sin_neg, Real.sin_add_pi, neg_neg]
    have h3 : Real.cos (reflAt i (-(π / 2)) x 0) = -Real.cos (x 0) := by
      rw [h1, Real.cos_neg, Real.cos_add_pi]
    refine Prod.ext ?_ ?_
    · ext j; simp [FExp, hExp, reflHeight, h2]
    · simp [FExp, hExp, reflHeight, h3]

/-- Coordinates: `z ↦ (im z, re z)`. -/
noncomputable def coord : ℂ ≃L[ℝ] (Fin 1 → ℝ) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (fun _ => z.im, z.re)
      invFun := fun w => ⟨w.2, w.1 0⟩
      map_add' := fun z w => by ext <;> simp
      map_smul' := fun c z => by ext <;> simp
      left_inv := fun z => rfl
      right_inv := fun w => by
        refine Prod.ext ?_ rfl
        ext i; rw [Subsingleton.elim i 0] }

lemma coord_exp (z : ℂ) : coord (Complex.exp z) = FExp (coord z) := by
  refine Prod.ext ?_ ?_
  · ext i; simp [coord, FExp, hExp, Complex.exp_im]
  · simp [coord, FExp, hExp, Complex.exp_re]

/-- Multiplication by `l` in the coordinates. -/
noncomputable def mulL {l : ℂ} (hl : l ≠ 0) : ((Fin 1 → ℝ) × ℝ) ≃L[ℝ] ((Fin 1 → ℝ) × ℝ) :=
  (coord.symm.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 l hl) : ℂ ≃L[ℝ] ℂ)).trans coord

/-- The classical case, due to Eremenko and Lyubich: the escaping set of `z ↦ l exp z + b` is null. -/
theorem escaping_null_exp {l : ℂ} (hl : l ≠ 0) (b : ℂ) :
    volume {z : ℂ | Tendsto (fun k => ‖(fun w => l * Complex.exp w + b)^[k] z‖) atTop atTop} = 0 := by
  have h := isZorichMap_exp.escaping_null_linear (mulL hl) (coord b)
  set g : (Fin 1 → ℝ) × ℝ → (Fin 1 → ℝ) × ℝ := fun w => mulL hl (FExp w) + coord b with hg
  set f : ℂ → ℂ := fun w => l * Complex.exp w + b with hf
  have hconj : ∀ z, coord (f z) = g (coord z) := fun z => by
    simp only [hf, hg, map_add, ← coord_exp]
    congr 1
  have hiter : ∀ k z, coord (f^[k] z) = g^[k] (coord z) := fun k z =>
    (Function.Semiconj.iterate_right (f := coord) hconj k) z
  have hsub : {z : ℂ | Tendsto (fun k => ‖f^[k] z‖) atTop atTop}
      ⊆ coord ⁻¹' {w | Tendsto (fun k => ‖g^[k] w‖) atTop atTop} := by
    intro z hz
    simp only [mem_preimage, mem_ofPred_eq, ← hiter]
    -- `‖z‖ ≤ 2 ‖coord z‖`
    have h2 : ∀ w : ℂ, ‖w‖ / 2 ≤ ‖coord w‖ := fun w => by
      have h3 := Complex.norm_le_abs_re_add_abs_im w
      have h4 : |w.re| ≤ ‖coord w‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le (coord w)
      have h5 : |w.im| ≤ ‖coord w‖ := by
        have := norm_fst_le (coord w); rw [norm_fin1] at this; exact this
      linarith
    exact tendsto_atTop_mono (fun k => h2 _) (hz.atTop_div_const (by norm_num))
  refine measure_mono_null hsub ?_
  have h1 : MeasurePreserving coord (volume : Measure ℂ) volume := by
    have e1 := Complex.volume_preserving_equiv_real_prod
    have e2 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
      rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    have e3 := (volume_preserving_funUnique (Fin 1) ℝ).symm
    have e4 : MeasurePreserving (Prod.map (MeasurableEquiv.funUnique (Fin 1) ℝ).symm id)
        (volume : Measure (ℝ × ℝ)) (volume : Measure ((Fin 1 → ℝ) × ℝ)) := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact e3.prod (MeasurePreserving.id _)
    exact (e4.comp e2).comp e1
  exact h1.quasiMeasurePreserving.preimage_null h

end ZorichMap
