import Mathlib
import Solutions.Zorich.Sieve2
import Solutions.Zorich.Torus

/-! Equidistribution on average of dilated measures in the torus. -/

open MeasureTheory Set Real Complex Filter
open scoped BigOperators ENNReal ComplexConjugate Topology

attribute [local instance] instMeasureSpaceUnitAddCircle
  instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

namespace ZorichMap

variable {ι : Type*} [Fintype ι]

section mu
variable {μ : Measure (ι → ℝ)} {K : ℝ}
  (hμ : μ ≤ ENNReal.ofReal K • (volume.withDensity fun v : ι → ℝ => ENNReal.ofReal (W v)))
include hμ

lemma lint_mu (F : (ι → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ v, F v ∂μ ≤ ENNReal.ofReal K * ∫⁻ v, ENNReal.ofReal (W v) * F v := by
  have hWm : Measurable (fun v : ι → ℝ => ENNReal.ofReal (W v)) :=
    ENNReal.measurable_ofReal.comp continuous_W.measurable
  refine (lintegral_mono' hμ le_rfl).trans (le_of_eq ?_)
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hWm hF]
  rfl

lemma torus_mu (hK : 0 ≤ K) {s : ℝ} (hs : 1 ≤ s) (g : UnitAddTorus ι → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ v, g (tor (s • v)) ∂μ ≤ ENNReal.ofReal (K * CP ι) * ∫⁻ x, g x := by
  have hm : Measurable (fun v : ι → ℝ => g (tor (s • v))) :=
    hg.comp (continuous_tor.measurable.comp (measurable_const_smul s))
  refine (lint_mu hμ _ hm).trans ?_
  rw [ENNReal.ofReal_mul hK, mul_assoc]
  gcongr
  exact torus_bound hs g hg

/-- The trigonometric polynomial case. -/
lemma trig [IsFiniteMeasure μ] (hK : 0 ≤ K) (Λ : Finset (ι → ℤ)) (h0 : (0 : ι → ℤ) ∉ Λ) (c : (ι → ℤ) → ℝ → ℂ)
    (hc : ∀ κ, Measurable (c κ)) {B : ℝ} (hB : ∀ κ s, ‖c κ s‖ ≤ B) {S : ℝ} (hS : 1 ≤ S)
    {l : ℝ} (hl : 0 < l) :
    ‖∑ κ ∈ Λ, ∫ s in Ioc S (2 * S), ∫ v, c κ s * UnitAddTorus.mFourier κ (tor (s • v)) ∂μ‖
      ≤ K * (l * (CW ι * ∑ κ ∈ Λ, ∫ s in Ioc S (2 * S), ‖c κ s‖ ^ 2) + l⁻¹ * ∫ v : ι → ℝ, W v) := by
  classical
  have hS2 : S ≤ 2 * S := by linarith
  set ρ : Measure ℝ := volume.restrict (Ioc S (2 * S)) with hρ
  have : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
  let _ : MeasurableSpace Λ := ⊤
  have : MeasurableSingletonClass Λ := ⟨fun _ => trivial⟩
  set ν : Measure (Λ × ℝ) := (Measure.count : Measure Λ).prod ρ with hν
  have hνint : ∀ f : Λ × ℝ → ℂ, Integrable f ν → ∫ x, f x ∂ν = ∑ κ : Λ, ∫ s, f (κ, s) ∂ρ := by
    intro f hf
    rw [hν, integral_prod _ hf, integral_fintype Integrable.of_finite]
    simp
  have hνintR : ∀ f : Λ × ℝ → ℝ, Integrable f ν → ∫ x, f x ∂ν = ∑ κ : Λ, ∫ s, f (κ, s) ∂ρ := by
    intro f hf
    rw [hν, integral_prod _ hf, integral_fintype Integrable.of_finite]
    simp
  set b : Λ × ℝ → ℂ := fun p => c p.1 p.2 with hb
  have hbm : Measurable b := measurable_from_prod_countable_right fun κ => hc κ
  have hbB : ∀ x, ‖b x‖ ≤ B := fun x => hB _ _
  set ξ : Λ × ℝ → ι → ℝ := fun p i => p.2 * (p.1.1 i : ℝ) with hξ
  have hξm : Measurable ξ := measurable_from_prod_countable_right fun κ => by
    refine measurable_pi_lambda _ fun i => ?_
    simp only [hξ]; fun_prop
  have hdot : ∀ (κ : Λ) (s : ℝ) (v : ι → ℝ),
      UnitAddTorus.mFourier κ.1 (tor (s • v)) = e (dot (ξ (κ, s)) v) := by
    intro κ s v
    rw [mFourier_tor]; congr 1
    unfold dot; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hξ, Pi.smul_apply, smul_eq_mul]; ring
  have hΘ : ∀ u : ι → ℝ, ∫ x, ∏ i, q (ξ x i - u i) ∂ν ≤ C3 ι := by
    intro u
    have hqi : Integrable (fun x => ∏ i, q (ξ x i - u i)) ν := by
      refine Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
        (continuous_q.measurable.comp (((measurable_pi_apply i).comp hξm).sub_const _)).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => q_nonneg _)]
      exact Finset.prod_le_one (fun i _ => q_nonneg _) fun i _ => q_le_one _
    rw [hνintR _ hqi]
    refine le_trans (le_of_eq ?_) (sum_integral_prod hS u Λ h0)
    rw [← Finset.sum_coe_sort Λ]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [intervalIntegral.integral_of_le hS2]
  have hws := weight_schur ν b hbm hbB ξ hξm hΘ
  set J : (ι → ℝ) → ℂ := fun v => ∫ x, b x * e (dot (ξ x) v) ∂ν with hJ
  have hJm : Measurable J := (measurable_J ν b hbm ξ hξm).measurable
  have hWJ := integrable_WJ ν b hbm hbB ξ hξm
  -- the left side is `∫ J dμ`
  have hmdot : Measurable (fun p : (ι → ℝ) × (Λ × ℝ) => dot (ξ p.2) p.1) :=
    continuous_dot.measurable.comp ((hξm.comp measurable_snd).prodMk measurable_fst)
  have hJint : ∀ v, J v = ∑ κ : Λ, ∫ s, c κ s * e (dot (ξ (κ, s)) v) ∂ρ := by
    intro v
    refine hνint (fun x => b x * e (dot (ξ x) v)) ?_
    refine Integrable.of_bound (hbm.mul (continuous_e.measurable.comp
      (hmdot.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_e, mul_one]; exact hbB x
  have hprod : ∀ κ : Λ, Integrable (fun p : ℝ × (ι → ℝ) => c κ p.1 * e (dot (ξ (κ, p.1)) p.2)) (ρ.prod μ) := by
    intro κ
    refine Integrable.of_bound (((hc κ).comp measurable_fst).mul (continuous_e.measurable.comp
      (hmdot.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))))).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_e, mul_one]; exact hB _ _
  have hL : ∑ κ ∈ Λ, ∫ s in Ioc S (2 * S), ∫ v, c κ s * UnitAddTorus.mFourier κ (tor (s • v)) ∂μ
      = ∫ v, J v ∂μ := by
    simp_rw [hJint]
    rw [integral_finsetSum _ fun κ _ => (hprod κ).integral_prod_right, ← Finset.sum_coe_sort Λ]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [← integral_integral_swap (f := fun s v => c κ s * e (dot (ξ (κ, s)) v)) (hprod κ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [hdot]
  have hN : ∫ x, ‖b x‖ ^ 2 ∂ν = ∑ κ ∈ Λ, ∫ s in Ioc S (2 * S), ‖c κ s‖ ^ 2 := by
    rw [hνintR (fun x => ‖b x‖ ^ 2), ← Finset.sum_coe_sort Λ]
    refine Integrable.of_bound (hbm.norm.pow_const 2).aestronglyMeasurable (B ^ 2)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbB x) 2
  rw [hL, ← hN]
  -- pass from `μ` to `W dv`
  have hR0 : 0 ≤ K * (l * (CW ι * ∫ x, ‖b x‖ ^ 2 ∂ν) + l⁻¹ * ∫ v : ι → ℝ, W v) := by
    have h1 := CW_nonneg (ι := ι)
    have h2 : 0 ≤ ∫ x, ‖b x‖ ^ 2 ∂ν := integral_nonneg fun x => by positivity
    have h3 : 0 ≤ ∫ v : ι → ℝ, W v := integral_nonneg fun v => (W_pos v).le
    positivity
  have hmaj : Integrable (fun v : ι → ℝ => l * (W v * ‖J v‖ ^ 2) + l⁻¹ * W v) :=
    (hWJ.const_mul l).add (integrable_W.const_mul _)
  rw [← ENNReal.ofReal_le_ofReal_iff hR0, ENNReal.ofReal_mul hK]
  calc ENNReal.ofReal ‖∫ v, J v ∂μ‖ ≤ ∫⁻ v, ENNReal.ofReal ‖J v‖ ∂μ := by
        rw [ofReal_norm]
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        simp_rw [ofReal_norm]
    _ ≤ ENNReal.ofReal K * ∫⁻ v, ENNReal.ofReal (W v) * ENNReal.ofReal ‖J v‖ :=
        lint_mu hμ _ (ENNReal.measurable_ofReal.comp hJm.norm)
    _ ≤ ENNReal.ofReal K * ∫⁻ v, ENNReal.ofReal (l * (W v * ‖J v‖ ^ 2) + l⁻¹ * W v) := by
        gcongr with v
        have hW := W_pos v
        rw [← ENNReal.ofReal_mul hW.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ‖J v‖ ≤ l * ‖J v‖ ^ 2 + l⁻¹ := by
          have h2 : l * l⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
          have h3 : 0 < l⁻¹ := inv_pos.mpr hl
          nlinarith [sq_nonneg (l * ‖J v‖ - 1), norm_nonneg (J v), mul_nonneg h3.le (sq_nonneg (l * ‖J v‖ - 1))]
        calc W v * ‖J v‖ ≤ W v * (l * ‖J v‖ ^ 2 + l⁻¹) := mul_le_mul_of_nonneg_left h1 hW.le
          _ = _ := by ring
    _ ≤ _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hmaj (Filter.Eventually.of_forall fun v => by
          have hW := W_pos v; positivity)]
        gcongr
        rw [integral_add (hWJ.const_mul l) (integrable_W.const_mul _), integral_const_mul, integral_const_mul]
        gcongr

end mu

end ZorichMap
