import Mathlib
import Solutions.Zorich.Equi

/-! Equidistribution on average: from trigonometric polynomials to bounded functions. -/

open MeasureTheory Set Real Complex Filter
open scoped BigOperators ENNReal ComplexConjugate Topology

attribute [local instance] instMeasureSpaceUnitAddCircle
  instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

namespace ZorichMap

lemma orth_id {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : κ → E}
    (hv : Orthonormal ℂ v) (x : E) (s : Finset κ) :
    ‖x - ∑ i ∈ s, (inner ℂ (v i) x) • v i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖inner ℂ (v i) x‖ ^ 2 := by
  set u := ∑ i ∈ s, (inner ℂ (v i) x) • v i with hu
  have h1 : ∀ i ∈ s, inner ℂ (v i) u = inner ℂ (v i) x := fun i hi =>
    hv.inner_right_sum (fun i => inner ℂ (v i) x) hi
  have h2 : inner ℂ u (x - u) = 0 := by
    conv_lhs => rw [hu, sum_inner]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [inner_smul_left, inner_sub_right, h1 i hi, sub_self, mul_zero]
  have h3 : ‖x‖ * ‖x‖ = ‖u‖ * ‖u‖ + ‖x - u‖ * ‖x - u‖ := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u (x - u) h2
    rwa [add_sub_cancel] at this
  have h4 : ‖u‖ ^ 2 = ∑ i ∈ s, ‖inner ℂ (v i) x‖ ^ 2 := by
    have h5 : (inner ℂ u u) = ∑ i ∈ s, ((‖inner ℂ (v i) x‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hu, sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_smul_left, h1 i hi, Complex.conj_mul']; push_cast; rfl
    rw [inner_self_eq_norm_sq_to_K] at h5
    have h6 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ((∑ i ∈ s, ‖inner ℂ (v i) x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; simpa using h5
    exact_mod_cast h6
  rw [← h4]; nlinarith

variable {ι : Type*} [Fintype ι]

lemma L2sq (h : Lp ℂ 2 (volume : Measure (UnitAddTorus ι))) : ‖h‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 := by
  have h1 := (L2.inner_def (𝕜 := ℂ) h h)
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ∫ x, inner ℂ (h x) (h x) = ((∫ x, ‖h x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h2] at h1
  have h3 : ((‖h‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖h x‖ ^ 2 : ℝ) : ℂ) := by push_cast at h1 ⊢; simpa using h1
  exact_mod_cast h3

section slice
variable (g : UnitAddTorus ι → ℂ) (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B)
include hg hB

lemma memLp_g : MemLp g 2 (volume : Measure (UnitAddTorus ι)) :=
  MemLp.of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

lemma coeff_toLp (κ : ι → ℤ) :
    UnitAddTorus.mFourierCoeff ((memLp_g g hg hB).toLp g) κ = UnitAddTorus.mFourierCoeff g κ :=
  integral_congr_ae (by
    filter_upwards [(memLp_g g hg hB).coeFn_toLp] with x hx
    rw [hx])

lemma slice_hasSum : HasSum (fun κ => ‖UnitAddTorus.mFourierCoeff g κ‖ ^ 2) (∫ x, ‖g x‖ ^ 2) := by
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff ((memLp_g g hg hB).toLp g)
  simp_rw [coeff_toLp g hg hB] at h
  convert! h using 1
  refine integral_congr_ae ?_
  filter_upwards [(memLp_g g hg hB).coeFn_toLp] with x hx
  rw [hx]

lemma slice_id (Λ : Finset (ι → ℤ)) :
    ∫ x, ‖g x - ∑ κ ∈ Λ, UnitAddTorus.mFourierCoeff g κ * UnitAddTorus.mFourier κ x‖ ^ 2
      = (∫ x, ‖g x‖ ^ 2) - ∑ κ ∈ Λ, ‖UnitAddTorus.mFourierCoeff g κ‖ ^ 2 := by
  set f := (memLp_g g hg hB).toLp g with hf
  have hcoe := (memLp_g g hg hB).coeFn_toLp
  have hin : ∀ κ, inner ℂ (UnitAddTorus.mFourierLp 2 κ) f = UnitAddTorus.mFourierCoeff g κ := by
    intro κ
    rw [← coeff_toLp g hg hB, ← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_apply_apply,
      UnitAddTorus.coe_mFourierBasis]
  have h := orth_id (UnitAddTorus.orthonormal_mFourier (d := ι)) f Λ
  simp_rw [hin] at h
  have hsum : ∑ κ ∈ Λ, UnitAddTorus.mFourierCoeff g κ • UnitAddTorus.mFourierLp 2 κ
      = ContinuousMap.toLp (E := ℂ) 2 volume ℂ
        (∑ κ ∈ Λ, UnitAddTorus.mFourierCoeff g κ • UnitAddTorus.mFourier κ) := by
    rw [map_sum]; simp only [map_smul]
  rw [hsum, L2sq, L2sq] at h
  have e1 : ∫ x, ‖f x‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := integral_congr_ae (by
    filter_upwards [hcoe] with x hx
    rw [hf, hx])
  rw [e1] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hcoe, Lp.coeFn_sub f (ContinuousMap.toLp (E := ℂ) 2 volume ℂ
        (∑ κ ∈ Λ, UnitAddTorus.mFourierCoeff g κ • UnitAddTorus.mFourier κ)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume
      (∑ κ ∈ Λ, UnitAddTorus.mFourierCoeff g κ • UnitAddTorus.mFourier κ)] with x h1 h2 h3
  rw [h2, Pi.sub_apply, h3, hf, h1]
  simp

end slice

section main
variable {μ : Measure (ι → ℝ)} {K : ℝ}
  (hμ : μ ≤ ENNReal.ofReal K • (volume.withDensity fun v : ι → ℝ => ENNReal.ofReal (W v)))
include hμ

/-- The remainder is controlled by its `L²` norm. -/
lemma remainder [IsFiniteMeasure μ] (hK : 0 ≤ K) (R : ℝ × UnitAddTorus ι → ℂ) (hR : Measurable R) {B : ℝ}
    (hB : ∀ p, ‖R p‖ ≤ B) {S : ℝ} (hS : 1 ≤ S) {δ : ℝ} (hδ : 0 < δ) :
    ‖∫ s in Ioc S (2 * S), ∫ v, R (s, tor (s • v)) ∂μ‖
      ≤ K * CP ι * (δ⁻¹ * (∫ s in Ioc S (2 * S), ∫ x, ‖R (s, x)‖ ^ 2) + δ * S) := by
  have hKC : 0 ≤ K * CP ι := mul_nonneg hK CP_nonneg
  have hB2 : ∀ p, ‖R p‖ ^ 2 ≤ B ^ 2 := fun p => pow_le_pow_left₀ (norm_nonneg _) (hB p) 2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, 0))
  have hin : ∀ s, Integrable (fun x => ‖R (s, x)‖ ^ 2) (volume : Measure (UnitAddTorus ι)) := fun s =>
    Integrable.of_bound ((hR.comp measurable_prodMk_left).norm.pow_const 2).aestronglyMeasurable (B ^ 2)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact hB2 _)
  have hEm : StronglyMeasurable (fun s => ∫ x, ‖R (s, x)‖ ^ 2 ∂(volume : Measure (UnitAddTorus ι))) :=
    (hR.norm.pow_const 2).stronglyMeasurable.integral_prod_right'
  have hEb : ∀ s, ‖∫ x, ‖R (s, x)‖ ^ 2 ∂(volume : Measure (UnitAddTorus ι))‖ ≤ B ^ 2 := fun s => by
    refine (norm_integral_le_of_norm_le_const (C := B ^ 2) (Filter.Eventually.of_forall fun x => ?_)).trans (by simp)
    rw [Real.norm_of_nonneg (by positivity)]; exact hB2 _
  have hEi : Integrable (fun s => ∫ x, ‖R (s, x)‖ ^ 2 ∂(volume : Measure (UnitAddTorus ι)))
      (volume.restrict (Ioc S (2 * S))) :=
    Integrable.of_bound hEm.aestronglyMeasurable (B ^ 2) (Filter.Eventually.of_forall hEb)
  have hE0 : ∀ s, 0 ≤ ∫ x, ‖R (s, x)‖ ^ 2 ∂(volume : Measure (UnitAddTorus ι)) := fun s =>
    integral_nonneg fun x => by positivity
  have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hpt : ∀ s ∈ Ioc S (2 * S), ‖∫ v, R (s, tor (s • v)) ∂μ‖
      ≤ K * CP ι * (δ⁻¹ * (∫ x, ‖R (s, x)‖ ^ 2) + δ) := by
    intro s hs
    have hs1 : 1 ≤ s := hS.trans hs.1.le
    have hr0 : 0 ≤ K * CP ι * (δ⁻¹ * (∫ x, ‖R (s, x)‖ ^ 2) + δ) := by have := hE0 s; positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hr0]
    calc ENNReal.ofReal ‖∫ v, R (s, tor (s • v)) ∂μ‖
        ≤ ∫⁻ v, ENNReal.ofReal ‖R (s, tor (s • v))‖ ∂μ := by
          rw [ofReal_norm]
          refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
          simp_rw [ofReal_norm]
      _ ≤ ENNReal.ofReal (K * CP ι) * ∫⁻ x, ENNReal.ofReal ‖R (s, x)‖ :=
          torus_mu hμ hK hs1 (fun x => ENNReal.ofReal ‖R (s, x)‖)
            (ENNReal.measurable_ofReal.comp (hR.comp measurable_prodMk_left).norm)
      _ ≤ ENNReal.ofReal (K * CP ι) * ∫⁻ x : UnitAddTorus ι, ENNReal.ofReal (δ⁻¹ * ‖R (s, x)‖ ^ 2 + δ) := by
          gcongr with x
          have h2 : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
          nlinarith [norm_nonneg (R (s, x)), mul_nonneg hδi.le (sq_nonneg (‖R (s, x)‖ - δ))]
      _ = _ := by
          have hi3 : Integrable (fun x : UnitAddTorus ι => δ⁻¹ * ‖R (s, x)‖ ^ 2 + δ) :=
            ((hin s).const_mul _).add (integrable_const _)
          rw [← ofReal_integral_eq_lintegral_ofReal hi3
            (Filter.Eventually.of_forall fun x => by positivity), ← ENNReal.ofReal_mul hKC,
            integral_add ((hin s).const_mul _) (integrable_const _), integral_const_mul]
          simp
  calc ‖∫ s in Ioc S (2 * S), ∫ v, R (s, tor (s • v)) ∂μ‖
      ≤ ∫ s in Ioc S (2 * S), K * CP ι * (δ⁻¹ * (∫ x, ‖R (s, x)‖ ^ 2) + δ) :=
        norm_integral_le_of_norm_le (((hEi.const_mul _).add (integrable_const _)).const_mul _)
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hpt))
    _ = _ := by
        rw [integral_const_mul, integral_add (hEi.const_mul _) (integrable_const _), integral_const_mul]
        have : S ≤ 2 * S := by linarith
        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
          Real.volume_real_Ioc_of_le this, smul_eq_mul]
        ring

/-- **Equidistribution on average.** -/
theorem equi [IsFiniteMeasure μ] (hK : 0 ≤ K) (G : ℝ × UnitAddTorus ι → ℝ) (hG : Measurable G) {B : ℝ}
    (hBpos : 0 < B) (hB : ∀ p, |G p| ≤ B) {S : ℝ} (hS : 1 ≤ S) :
    |(∫ s in Ioc S (2 * S), ∫ v, G (s, tor (s • v)) ∂μ)
        - μ.real univ * ∫ s in Ioc S (2 * S), ∫ x, G (s, x)|
      ≤ K * (CW ι + ∫ v : ι → ℝ, W v) * (B * √S) := by
  have hS0 : 0 < S := by linarith
  have hS2 : S ≤ 2 * S := by linarith
  have hKC : 0 ≤ K * CP ι := mul_nonneg hK CP_nonneg
  set ρ : Measure ℝ := volume.restrict (Ioc S (2 * S)) with hρ
  have hρu : ρ.real univ = S := by
    rw [hρ]
    simp only [MeasurableSet.univ, measureReal_restrict_apply, univ_inter, Real.volume_real_Ioc_of_le hS2]
    ring
  set Gc : ℝ × UnitAddTorus ι → ℂ := fun p => (G p : ℂ) with hGc
  have hGm : Measurable Gc := Complex.measurable_ofReal.comp hG
  have hGb : ∀ p, ‖Gc p‖ ≤ B := fun p => by simp only [hGc, Complex.norm_real]; exact hB p
  have hsm : ∀ s, Measurable (fun x => Gc (s, x)) := fun s => hGm.comp measurable_prodMk_left
  set c : (ι → ℤ) → ℝ → ℂ := fun κ s => UnitAddTorus.mFourierCoeff (fun x => Gc (s, x)) κ with hc
  have hcm : ∀ κ, Measurable (c κ) := by
    intro κ
    have : Measurable (fun p : ℝ × UnitAddTorus ι => UnitAddTorus.mFourier (-κ) p.2 • Gc p) :=
      ((UnitAddTorus.mFourier (-κ)).continuous.measurable.comp measurable_snd).smul hGm
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  have hmF : ∀ (κ : ι → ℤ) x, ‖UnitAddTorus.mFourier κ x‖ ≤ 1 := fun κ x =>
    ((UnitAddTorus.mFourier κ).norm_coe_le_norm x).trans UnitAddTorus.mFourier_norm.le
  have hcB : ∀ κ s, ‖c κ s‖ ≤ B := by
    intro κ s
    refine (norm_integral_le_of_norm_le_const (C := B) (Filter.Eventually.of_forall fun x => ?_)).trans (by simp)
    rw [norm_smul]
    calc _ ≤ 1 * B := mul_le_mul (hmF _ _) (hGb _) (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  set R : Finset (ι → ℤ) → ℝ × UnitAddTorus ι → ℂ := fun Λ p =>
    Gc p - ∑ κ ∈ Λ, c κ p.1 * UnitAddTorus.mFourier κ p.2 with hR
  have hRm : ∀ Λ, Measurable (R Λ) := fun Λ => hGm.sub (Finset.measurable_fun_sum _ fun κ _ =>
    ((hcm κ).comp measurable_fst).mul ((UnitAddTorus.mFourier κ).continuous.measurable.comp measurable_snd))
  have hterm : ∀ κ s x, ‖c κ s * UnitAddTorus.mFourier κ x‖ ≤ B := fun κ s x => by
    rw [norm_mul]
    calc _ ≤ B * 1 := mul_le_mul (hcB _ _) (hmF _ _) (norm_nonneg _) hBpos.le
      _ = B := mul_one B
  have hRb : ∀ Λ p, ‖R Λ p‖ ≤ B + ∑ κ ∈ Λ, B := fun Λ p => by
    refine (norm_sub_le _ _).trans (add_le_add (hGb p) ?_)
    exact norm_sum_le_of_le _ fun κ _ => hterm κ _ _
  -- energy of the remainder
  set en : ℝ → ℝ := fun s => ∫ x, ‖Gc (s, x)‖ ^ 2 with hen
  have hslice : ∀ Λ s, ∫ x, ‖R Λ (s, x)‖ ^ 2 = en s - ∑ κ ∈ Λ, ‖c κ s‖ ^ 2 := fun Λ s =>
    slice_id (fun x => Gc (s, x)) (hsm s) (fun x => hGb _) Λ
  have henm : Measurable en := ((hGm.norm.pow_const 2).stronglyMeasurable.integral_prod_right').measurable
  have hen0 : ∀ s, 0 ≤ en s := fun s => integral_nonneg fun x => by positivity
  have henB : ∀ s, en s ≤ B ^ 2 := by
    intro s
    have h1 : ‖en s‖ ≤ B ^ 2 := by
      refine (norm_integral_le_of_norm_le_const (C := B ^ 2) (Filter.Eventually.of_forall fun x => ?_)).trans (by simp)
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hGb _) 2
    exact (le_abs_self _).trans h1
  have hrem0 : ∀ Λ s, 0 ≤ en s - ∑ κ ∈ Λ, ‖c κ s‖ ^ 2 := fun Λ s => by
    rw [← hslice]; exact integral_nonneg fun x => by positivity
  have hsumm : ∀ Λ : Finset (ι → ℤ), Measurable (fun s => ∑ κ ∈ Λ, ‖c κ s‖ ^ 2) := fun Λ =>
    Finset.measurable_fun_sum _ fun κ _ => (hcm κ).norm.pow_const 2
  have hE : Tendsto (fun Λ : Finset (ι → ℤ) => ∫ s, (en s - ∑ κ ∈ Λ, ‖c κ s‖ ^ 2) ∂ρ) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := ρ)
      (F := fun (Λ : Finset (ι → ℤ)) s => en s - ∑ κ ∈ Λ, ‖c κ s‖ ^ 2) (f := fun _ => (0:ℝ)) (l := atTop)
      (fun _ => B ^ 2) (Filter.Eventually.of_forall fun Λ => (henm.sub (hsumm Λ)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun Λ => Filter.Eventually.of_forall fun s => by
        rw [Real.norm_of_nonneg (hrem0 Λ s)]
        have : 0 ≤ ∑ κ ∈ Λ, ‖c κ s‖ ^ 2 := Finset.sum_nonneg fun κ _ => by positivity
        linarith [henB s])
      (integrable_const _)
      (Filter.Eventually.of_forall fun s => by
        have h1 := slice_hasSum (fun x => Gc (s, x)) (hsm s) (fun x => hGb _)
        have h2 : Tendsto (fun Λ : Finset (ι → ℤ) => ∑ κ ∈ Λ, ‖c κ s‖ ^ 2) atTop (𝓝 (en s)) := h1
        simpa using h2.const_sub (en s))
    simpa using h
  set A : ℂ := (((∫ s, ∫ v, G (s, tor (s • v)) ∂μ ∂ρ) - μ.real univ * ∫ s, (∫ x, G (s, x)) ∂ρ : ℝ) : ℂ) with hA
  have hAn : |(∫ s, ∫ v, G (s, tor (s • v)) ∂μ ∂ρ) - μ.real univ * ∫ s, (∫ x, G (s, x)) ∂ρ| = ‖A‖ := by
    rw [hA, Complex.norm_real, Real.norm_eq_abs]
  rw [hAn]
  have hW0 : 0 ≤ ∫ v : ι → ℝ, W v := integral_nonneg fun v => (W_pos v).le
  -- measurability of the pullback
  have htor : Measurable (fun p : ℝ × (ι → ℝ) => (p.1, tor (p.1 • p.2))) :=
    measurable_fst.prodMk (continuous_tor.measurable.comp (measurable_fst.smul measurable_snd))
  have hpi : ∀ (F : ℝ × UnitAddTorus ι → ℂ), Measurable F → ∀ D : ℝ, (∀ p, ‖F p‖ ≤ D) →
      Integrable (fun p : ℝ × (ι → ℝ) => F (p.1, tor (p.1 • p.2))) (ρ.prod μ) := fun F hF D hD =>
    Integrable.of_bound (hF.comp htor).aestronglyMeasurable D (Filter.Eventually.of_forall fun p => hD _)
  have key : ∀ Λ : Finset (ι → ℤ), (0 : ι → ℤ) ∈ Λ → ∀ δ : ℝ, 0 < δ →
      ‖A‖ ≤ K * CP ι * (δ⁻¹ * (∫ s, (en s - ∑ κ ∈ Λ, ‖c κ s‖ ^ 2) ∂ρ) + δ * S)
        + K * (CW ι + ∫ v : ι → ℝ, W v) * (B * √S) := by
    intro Λ h0 δ hδ
    have hTm : ∀ κ, Measurable (fun p : ℝ × UnitAddTorus ι => c κ p.1 * UnitAddTorus.mFourier κ p.2) := fun κ =>
      ((hcm κ).comp measurable_fst).mul ((UnitAddTorus.mFourier κ).continuous.measurable.comp measurable_snd)
    have hTi := fun κ => hpi _ (hTm κ) B (fun p => hterm κ _ _)
    have hdec : A = (∫ s, ∫ v, R Λ (s, tor (s • v)) ∂μ ∂ρ)
        + ∑ κ ∈ Λ.erase 0, ∫ s, ∫ v, c κ s * UnitAddTorus.mFourier κ (tor (s • v)) ∂μ ∂ρ := by
      have h1 : ∫ s, ∫ v, Gc (s, tor (s • v)) ∂μ ∂ρ = (∫ s, ∫ v, R Λ (s, tor (s • v)) ∂μ ∂ρ)
          + ∑ κ ∈ Λ, ∫ s, ∫ v, c κ s * UnitAddTorus.mFourier κ (tor (s • v)) ∂μ ∂ρ := by
        have hRi := hpi _ (hRm Λ) _ (hRb Λ)
        rw [← integral_prod _ hRi, ← integral_prod _ (hpi Gc hGm B hGb)]
        have h2 : ∀ κ ∈ Λ, ∫ s, ∫ v, c κ s * UnitAddTorus.mFourier κ (tor (s • v)) ∂μ ∂ρ
            = ∫ p, c κ p.1 * UnitAddTorus.mFourier κ (tor (p.1 • p.2)) ∂(ρ.prod μ) := fun κ _ =>
          (integral_prod _ (hTi κ)).symm
        rw [Finset.sum_congr rfl h2, ← integral_finsetSum _ (fun κ _ => hTi κ),
          ← integral_add hRi (integrable_finsetSum _ fun κ _ => hTi κ)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        simp only [hR]; ring
      have h3 : ∫ s, ∫ v, c 0 s * UnitAddTorus.mFourier 0 (tor (s • v)) ∂μ ∂ρ
          = ((μ.real univ * ∫ s, (∫ x, G (s, x)) ∂ρ : ℝ) : ℂ) := by
        have h4 : ∀ s, c 0 s = ((∫ x, G (s, x) : ℝ) : ℂ) := fun s => by
          simp only [hc, UnitAddTorus.mFourierCoeff, neg_zero, UnitAddTorus.mFourier_zero, hGc,
            ContinuousMap.one_apply, one_smul]
          exact integral_complex_ofReal
        simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, mul_one, integral_const, h4]
        rw [integral_smul, integral_complex_ofReal, Complex.real_smul]
        push_cast; rfl
      have h5 : ((∫ s, ∫ v, G (s, tor (s • v)) ∂μ ∂ρ : ℝ) : ℂ) = ∫ s, ∫ v, Gc (s, tor (s • v)) ∂μ ∂ρ := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        exact integral_complex_ofReal.symm
      rw [hA, Complex.ofReal_sub, h5, h1, ← Finset.add_sum_erase _ _ h0, h3]
      ring
    rw [hdec]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have h := remainder hμ hK (R Λ) (hRm Λ) (hRb Λ) hS hδ
      simp only [hslice] at h
      exact h
    · have hBS : 0 < B * √S := mul_pos hBpos (Real.sqrt_pos.mpr hS0)
      have h := trig hμ hK (Λ.erase 0) (Finset.notMem_erase _ _) c hcm hcB hS (inv_pos.mpr hBS)
      refine h.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK
      have hN : ∑ κ ∈ Λ.erase 0, ∫ s in Ioc S (2 * S), ‖c κ s‖ ^ 2 ≤ B ^ 2 * S := by
        have hci : ∀ κ, Integrable (fun s => ‖c κ s‖ ^ 2) ρ := fun κ =>
          Integrable.of_bound ((hcm κ).norm.pow_const 2).aestronglyMeasurable (B ^ 2)
            (Filter.Eventually.of_forall fun s => by
              rw [Real.norm_of_nonneg (by positivity)]
              exact pow_le_pow_left₀ (norm_nonneg _) (hcB _ _) 2)
        rw [← integral_finsetSum _ (fun κ _ => hci κ)]
        calc ∫ s, ∑ κ ∈ Λ.erase 0, ‖c κ s‖ ^ 2 ∂ρ ≤ ∫ _s, B ^ 2 ∂ρ :=
              integral_mono (integrable_finsetSum _ fun κ _ => hci κ) (integrable_const _)
                (fun s => by have := hrem0 (Λ.erase 0) s; have := henB s; simp only; linarith)
          _ = B ^ 2 * S := by rw [integral_const, hρu, smul_eq_mul, mul_comm]
      have h6 : (B * √S)⁻¹ * (B ^ 2 * S) = B * √S := by
        have h7 : B ^ 2 * S = (B * √S) * (B * √S) := by
          have := Real.mul_self_sqrt hS0.le
          calc B ^ 2 * S = B ^ 2 * (√S * √S) := by rw [this]
            _ = _ := by ring
        rw [h7, inv_mul_cancel_left₀ hBS.ne']
      have hCW := CW_nonneg (ι := ι)
      rw [inv_inv, add_mul]
      refine add_le_add ?_ (le_of_eq (mul_comm _ _))
      calc (B * √S)⁻¹ * (CW ι * ∑ κ ∈ Λ.erase 0, ∫ s in Ioc S (2 * S), ‖c κ s‖ ^ 2)
          ≤ (B * √S)⁻¹ * (CW ι * (B ^ 2 * S)) := by gcongr
        _ = CW ι * ((B * √S)⁻¹ * (B ^ 2 * S)) := by ring
        _ = CW ι * (B * √S) := by rw [h6]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε / (K * CP ι * (1 + S) + 1) with hδdef
  have hden : 0 < K * CP ι * (1 + S) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨Λ, hΛ1, hΛ2⟩ : ∃ Λ : Finset (ι → ℤ), (0 : ι → ℤ) ∈ Λ ∧
      ∫ s, (en s - ∑ κ ∈ Λ, ‖c κ s‖ ^ 2) ∂ρ < δ ^ 2 := by
    have h1 := (hE.eventually_lt_const (show (0:ℝ) < δ ^ 2 by positivity)).and
      (eventually_ge_atTop ({0} : Finset (ι → ℤ)))
    obtain ⟨Λ, h2, h3⟩ := h1.exists
    exact ⟨Λ, h3 (Finset.mem_singleton_self _), h2⟩
  have h8 : δ⁻¹ * (∫ s, (en s - ∑ κ ∈ Λ, ‖c κ s‖ ^ 2) ∂ρ) ≤ δ := by
    calc _ ≤ δ⁻¹ * δ ^ 2 := by gcongr
      _ = δ := by field_simp
  have h9 : K * CP ι * (δ⁻¹ * (∫ s, (en s - ∑ κ ∈ Λ, ‖c κ s‖ ^ 2) ∂ρ) + δ * S) ≤ ε := by
    calc _ ≤ K * CP ι * (δ + δ * S) := by gcongr
      _ = δ * (K * CP ι * (1 + S)) := by ring
      _ ≤ δ * (K * CP ι * (1 + S) + 1) := by gcongr; linarith
      _ = ε := by rw [hδdef]; field_simp
  linarith [key Λ hΛ1 δ hδ]

end main

end ZorichMap
