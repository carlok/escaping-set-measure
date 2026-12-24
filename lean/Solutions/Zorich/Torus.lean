import Mathlib
import Solutions.Zorich.Sieve

/-! Pulling functions on the torus back by `v ↦ s v`. -/

open MeasureTheory Set Real Complex
open scoped BigOperators ENNReal ComplexConjugate

attribute [local instance] instMeasureSpaceUnitAddCircle
  instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

namespace ZorichMap

variable {ι : Type*} [Fintype ι]

/-- The projection to the torus. -/
def tor (y : ι → ℝ) : UnitAddTorus ι := fun i => (y i : UnitAddCircle)

omit [Fintype ι] in
lemma continuous_tor : Continuous (tor : (ι → ℝ) → UnitAddTorus ι) :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)

omit [Fintype ι] in
lemma tor_sub (y z : ι → ℝ) : tor (y - z) = tor y - tor z := by ext i; simp [tor]
omit [Fintype ι] in
lemma tor_add (y z : ι → ℝ) : tor (y + z) = tor y + tor z := by ext i; simp [tor]

lemma mFourier_tor (κ : ι → ℤ) (y : ι → ℝ) :
    UnitAddTorus.mFourier κ (tor y) = e (dot (fun i => (κ i : ℝ)) y) := by
  unfold UnitAddTorus.mFourier tor e dot
  simp only [ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Comparison constant for the weight. -/
noncomputable def cW (ι : Type*) [Fintype ι] : ℝ := (2 * (Fintype.card ι : ℝ) + 2) ^ hd ι

lemma sq_le_card (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) : sq z ≤ Fintype.card ι := by
  unfold sq
  calc ∑ i, z i ^ 2 ≤ ∑ _i : ι, (1:ℝ) := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hz i)
    _ = Fintype.card ι := by simp

lemma sq_add_le (v z : ι → ℝ) : sq (v + z) ≤ 2 * sq v + 2 * sq z := by
  unfold sq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]; nlinarith [sq_nonneg (v i - z i)]

lemma W_shift (v z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) : W v ≤ cW ι * W (v + z) := by
  unfold W cW
  have h1 := sq_nonneg' v
  have h2 := sq_nonneg' (v + z)
  have h3 := sq_add_le v z
  have h4 := sq_le_card z hz
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hd_pos.le
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (0:ℝ) ≤ Fintype.card ι := by positivity
  nlinarith [mul_nonneg h5 h1]

/-- The constant in the uniform bound for the density on the torus. -/
noncomputable def CP (ι : Type*) [Fintype ι] : ℝ := cW ι * ∫ v : ι → ℝ, W v

lemma cW_nonneg : 0 ≤ cW ι := by unfold cW; positivity
lemma CP_nonneg : 0 ≤ CP ι := mul_nonneg cW_nonneg (integral_nonneg fun v => (W_pos v).le)

/-- For `s ≥ 1` the image of `W dv` in the torus under `v ↦ s v` has density at most `CP`. -/
lemma torus_bound {s : ℝ} (hs : 1 ≤ s) (g : UnitAddTorus ι → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ v : ι → ℝ, ENNReal.ofReal (W v) * g (tor (s • v)) ≤ ENNReal.ofReal (CP ι) * ∫⁻ x, g x := by
  have hs0 : 0 < s := by linarith
  set Q : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} with hQ
  have hQm : MeasurableSet Q := by
    have : Q = Set.pi univ (fun i => Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)) := by ext; simp [hQ]
    rw [this]; exact MeasurableSet.univ_pi fun i => measurableSet_Ioc
  have hint : ∀ f : UnitAddTorus ι → ℝ≥0∞, ∫⁻ x, f x = ∫⁻ x in Q, f (tor x) := fun f =>
    UnitAddTorus.lintegral_preimage f 0
  have hvol : volume Q = 1 := by
    have h := hint 1
    simpa using h.symm
  have hWm : Measurable (fun v : ι → ℝ => ENNReal.ofReal (W v)) :=
    ENNReal.measurable_ofReal.comp continuous_W.measurable
  have htm : Measurable (tor : (ι → ℝ) → UnitAddTorus ι) := continuous_tor.measurable
  calc ∫⁻ v : ι → ℝ, ENNReal.ofReal (W v) * g (tor (s • v))
      = ∫⁻ v : ι → ℝ, ∫⁻ _z in Q, ENNReal.ofReal (W v) * g (tor (s • v)) := by
        simp [hvol]
    _ ≤ ∫⁻ v : ι → ℝ, ∫⁻ z in Q, ENNReal.ofReal (cW ι) * (ENNReal.ofReal (W (v - s⁻¹ • z)) * g (tor (s • v))) := by
        refine lintegral_mono fun v => setLIntegral_mono' hQm fun z hz => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul cW_nonneg]
        rw [sub_eq_add_neg]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (W_shift v _ fun i => ?_)) _
        have h1 := hz i
        simp only [Pi.zero_apply, zero_add, mem_Ioc] at h1
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        rw [abs_neg, abs_of_nonneg (mul_nonneg (by positivity) h1.1.le)]
        exact mul_le_one₀ (inv_le_one_of_one_le₀ hs) h1.1.le h1.2
    _ = ∫⁻ z in Q, ∫⁻ v : ι → ℝ, ENNReal.ofReal (cW ι) * (ENNReal.ofReal (W (v - s⁻¹ • z)) * g (tor (s • v))) := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        refine measurable_const.mul ((hWm.comp ?_).mul (hg.comp (htm.comp ?_)))
        · fun_prop
        · fun_prop
    _ = ∫⁻ z in Q, ∫⁻ v : ι → ℝ, ENNReal.ofReal (cW ι) * (ENNReal.ofReal (W v) * g (tor (s • v) + tor z)) := by
        refine lintegral_congr fun z => ?_
        rw [← lintegral_sub_right_eq_self (μ := (volume : Measure (ι → ℝ)))
          (fun v => ENNReal.ofReal (cW ι) * (ENNReal.ofReal (W v) * g (tor (s • v) + tor z))) (s⁻¹ • z)]
        refine lintegral_congr fun v => ?_
        rw [← tor_add, smul_sub, smul_inv_smul₀ hs0.ne', sub_add_cancel]
    _ = ∫⁻ v : ι → ℝ, ∫⁻ z in Q, ENNReal.ofReal (cW ι) * (ENNReal.ofReal (W v) * g (tor (s • v) + tor z)) := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        refine measurable_const.mul ((hWm.comp measurable_snd).mul (hg.comp ?_))
        have h1 : Measurable (fun a : (ι → ℝ) × (ι → ℝ) => s • a.2) := by fun_prop
        exact (htm.comp h1).add (htm.comp measurable_fst)
    _ = ∫⁻ v : ι → ℝ, ENNReal.ofReal (cW ι) * (ENNReal.ofReal (W v) * ∫⁻ x, g x) := by
        refine lintegral_congr fun v => ?_
        have hm1 : Measurable (fun z : ι → ℝ => g (tor (s • v) + tor z)) :=
          hg.comp (measurable_const.add htm)
        rw [lintegral_const_mul _ (hm1.const_mul _), lintegral_const_mul _ hm1]
        congr 2
        rw [← hint (fun x => g (tor (s • v) + x)), lintegral_add_left_eq_self]
    _ = ENNReal.ofReal (CP ι) * ∫⁻ x, g x := by
        rw [lintegral_const_mul _ (hWm.mul_const _), lintegral_mul_const _ hWm, ← mul_assoc]
        congr 1
        unfold CP
        rw [ENNReal.ofReal_mul cW_nonneg, ofReal_integral_eq_lintegral_ofReal integrable_W
          (Filter.Eventually.of_forall fun v => (W_pos v).le)]

end ZorichMap
