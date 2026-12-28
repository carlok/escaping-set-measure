import Mathlib
import Solutions.Zorich.Sieve

open MeasureTheory Set Real Complex
open scoped BigOperators ENNReal ComplexConjugate

namespace ZorichMap

variable {ι : Type*} [Fintype ι]

section general
variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]

lemma measurable_J (b : α → ℂ) (hb : Measurable b) (ξ : α → ι → ℝ) (hξ : Measurable ξ) :
    StronglyMeasurable (fun v : ι → ℝ => ∫ x, b x * e (dot (ξ x) v) ∂ν) := by
  have hmdot : Measurable (fun p : (ι → ℝ) × α => dot (ξ p.2) p.1) :=
    continuous_dot.measurable.comp ((hξ.comp measurable_snd).prodMk measurable_fst)
  have : Measurable (fun p : (ι → ℝ) × α => b p.2 * e (dot (ξ p.2) p.1)) :=
    (hb.comp measurable_snd).mul (continuous_e.measurable.comp hmdot)
  exact this.stronglyMeasurable.integral_prod_right

lemma norm_J_le (b : α → ℂ) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B) (ξ : α → ι → ℝ) (v : ι → ℝ) :
    ‖∫ x, b x * e (dot (ξ x) v) ∂ν‖ ≤ B * ν.real univ :=
  norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => by
    rw [norm_mul, norm_e, mul_one]; exact hB x)

lemma integrable_WJ (b : α → ℂ) (hb : Measurable b) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B)
    (ξ : α → ι → ℝ) (hξ : Measurable ξ) :
    Integrable (fun v : ι → ℝ => W v * ‖∫ x, b x * e (dot (ξ x) v) ∂ν‖ ^ 2) := by
  refine (integrable_W.mul_const ((B * ν.real univ) ^ 2)).mono'
    ((continuous_W.aestronglyMeasurable).mul
      ((measurable_J ν b hb ξ hξ).norm.pow 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v => ?_)
  have := W_pos v
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_J_le ν b hB ξ v) 2) this.le

/-- The sieve inequality with the weight `W`, for a general measure. -/
lemma weight_schur (b : α → ℂ) (hb : Measurable b) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B)
    (ξ : α → ι → ℝ) (hξ : Measurable ξ)
    (hΘ : ∀ u : ι → ℝ, ∫ x, ∏ i, q (ξ x i - u i) ∂ν ≤ C3 ι) :
    ∫ v : ι → ℝ, W v * ‖∫ x, b x * e (dot (ξ x) v) ∂ν‖ ^ 2 ≤ CW ι * ∫ x, ‖b x‖ ^ 2 ∂ν := by
  have hπ := pi_pos
  have hΓ : 0 < Real.Gamma (hd ι) := Real.Gamma_pos_of_pos hd_pos
  set J : (ι → ℝ) → ℂ := fun v => ∫ x, b x * e (dot (ξ x) v) ∂ν with hJ
  set N : ℝ := ∫ x, ‖b x‖ ^ 2 ∂ν with hN
  have hN0 : 0 ≤ N := integral_nonneg fun x => by positivity
  have hmJ := measurable_J ν b hb ξ hξ
  have hθ : ∀ r : ℝ, 0 < r → ∫ v : ι → ℝ, rexp (-r * sq v) * ‖J v‖ ^ 2 ≤
      ((π / r) ^ ((Fintype.card ι : ℝ) / 2) * (1 + r) ^ Fintype.card ι * C3 ι) * N := by
    intro r hr
    refine gauss_schur ν hr b hb hB ξ hξ fun u => ?_
    have hqi : Integrable (fun x => ∏ i, q (ξ x i - u i)) ν := by
      refine Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
        (continuous_q.measurable.comp (((measurable_pi_apply i).comp hξ).sub_const _)).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => q_nonneg _)]
      exact Finset.prod_le_one₀ (fun i _ => q_nonneg _) fun i _ => q_le_one _
    calc ∫ x, gHat r (ξ x - u) ∂ν ≤ ∫ x, (π / r) ^ ((Fintype.card ι : ℝ) / 2) * (1 + r) ^ Fintype.card ι *
          ∏ i, q (ξ x i - u i) ∂ν :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => gHat_nonneg hr _)
            (hqi.const_mul _) (Filter.Eventually.of_forall fun x => gHat_le hr _)
      _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hΘ u) (by positivity)
  have hint := integrable_WJ ν b hb hB ξ hξ
  have hsqm : Measurable (sq : (ι → ℝ) → ℝ) := continuous_sq.measurable
  have hmain : ENNReal.ofReal (Real.Gamma (hd ι) * ∫ v, W v * ‖J v‖ ^ 2)
      ≤ ENNReal.ofReal ((∫ r in Ioi (0:ℝ), r ^ (hd ι - 1) * rexp (-r) *
        ((π / r) ^ ((Fintype.card ι : ℝ) / 2) * (1 + r) ^ Fintype.card ι * C3 ι)) * N) := by
    have hC := C3_nonneg (ι := ι)
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (Filter.Eventually.of_forall fun v => by have := W_pos v; positivity),
      ← integral_mul_const, ofReal_integral_eq_lintegral_ofReal (integrableOn_CW.mul_const N)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun r hr => by
        have hr0 : (0:ℝ) < r := hr
        positivity))]
    calc ∫⁻ v, ENNReal.ofReal (Real.Gamma (hd ι) * (W v * ‖J v‖ ^ 2))
        = ∫⁻ v, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal
            (r ^ (hd ι - 1) * rexp (-((1 + sq v) * r)) * ‖J v‖ ^ 2) := by
          refine lintegral_congr fun v => ?_
          have hW := W_pos v
          have h1 : IntegrableOn (fun r : ℝ => r ^ (hd ι - 1) * rexp (-((1 + sq v) * r))) (Ioi 0) := by
            by_contra h
            have h2 := mixture v
            rw [integral_undef h] at h2
            have : 0 < W v * Real.Gamma (hd ι) := by positivity
            linarith
          rw [← ofReal_integral_eq_lintegral_ofReal (h1.mul_const _)
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun r hr => by
              have hr0 : (0:ℝ) < r := hr
              positivity)), integral_mul_const, mixture]
          congr 1; ring
      _ = ∫⁻ r in Ioi (0:ℝ), ∫⁻ v : ι → ℝ, ENNReal.ofReal
            (r ^ (hd ι - 1) * rexp (-((1 + sq v) * r)) * ‖J v‖ ^ 2) := by
          refine lintegral_lintegral_swap ?_
          refine Measurable.aemeasurable ?_
          refine ENNReal.measurable_ofReal.comp (((measurable_snd.pow_const _).fun_mul ?_).fun_mul ?_)
          · exact Real.measurable_exp.comp
              (((measurable_const.add (hsqm.comp measurable_fst)).mul measurable_snd).neg)
          · exact (hmJ.measurable.norm.pow_const 2).comp measurable_fst
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
          have hr0 : (0:ℝ) < r := hr
          have hgi : Integrable (fun v : ι → ℝ => rexp (-r * sq v) * ‖J v‖ ^ 2) := by
            refine ((integrable_gauss (ι := ι) hr0).mul_const ((B * ν.real univ) ^ 2)).mono'
              ((Real.measurable_exp.comp (hsqm.const_mul _)).aestronglyMeasurable.mul
                (hmJ.norm.pow 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun v => ?_)
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (norm_J_le ν b hB ξ v) 2) (Real.exp_pos _).le
          have h2 : ∀ v : ι → ℝ, r ^ (hd ι - 1) * rexp (-((1 + sq v) * r)) * ‖J v‖ ^ 2
              = r ^ (hd ι - 1) * rexp (-r) * (rexp (-r * sq v) * ‖J v‖ ^ 2) := by
            intro v
            rw [show -((1 + sq v) * r) = -r + -r * sq v by ring, Real.exp_add]; ring
          simp_rw [h2]
          rw [← ofReal_integral_eq_lintegral_ofReal (hgi.const_mul _)
            (Filter.Eventually.of_forall fun v => by positivity), integral_const_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_assoc (r ^ (hd ι - 1) * rexp (-r))]
          exact mul_le_mul_of_nonneg_left (hθ r hr0) (by positivity)
  have hR0 : 0 ≤ (∫ r in Ioi (0:ℝ), r ^ (hd ι - 1) * rexp (-r) *
        ((π / r) ^ ((Fintype.card ι : ℝ) / 2) * (1 + r) ^ Fintype.card ι * C3 ι)) * N := by
    refine mul_nonneg (setIntegral_nonneg measurableSet_Ioi fun r hr => ?_) hN0
    have hr0 : (0:ℝ) < r := hr
    have := C3_nonneg (ι := ι)
    positivity
  have h3 := (ENNReal.ofReal_le_ofReal_iff hR0).mp hmain
  unfold CW
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hΓ]
  linarith

end general

end ZorichMap
