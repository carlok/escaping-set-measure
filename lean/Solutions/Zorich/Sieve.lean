import Mathlib
import Solutions.Zorich.Lattice

/-! A large sieve inequality for dilated lattices, with the Poisson-type weight. -/

open MeasureTheory Set Real Complex
open scoped BigOperators ENNReal ComplexConjugate

namespace ZorichMap

variable {ι : Type*} [Fintype ι]

/-- `e x = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := cexp (((2 * π * x : ℝ) : ℂ) * I)

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma conj_e (x : ℝ) : conj (e x) = e (-x) := by
  unfold e; rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1
  push_cast; ring
lemma continuous_e : Continuous e := by unfold e; fun_prop

/-- Euclidean pairing and square on `ι → ℝ`. -/
noncomputable def dot (u v : ι → ℝ) : ℝ := ∑ i, u i * v i
noncomputable def sq (v : ι → ℝ) : ℝ := ∑ i, v i ^ 2

lemma sq_nonneg' (v : ι → ℝ) : 0 ≤ sq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma continuous_sq : Continuous (sq : (ι → ℝ) → ℝ) := by unfold sq; fun_prop
lemma continuous_dot : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => dot p.1 p.2) := by
  unfold dot; fun_prop
lemma dot_sub (u u' v : ι → ℝ) : dot (u - u') v = dot u v - dot u' v := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

/-- The Gaussian and its transform. -/
noncomputable def gHat (r : ℝ) (u : ι → ℝ) : ℝ :=
  (π / r) ^ ((Fintype.card ι : ℝ) / 2) * rexp (-(π ^ 2 * sq u / r))

lemma gHat_nonneg {r : ℝ} (hr : 0 < r) (u : ι → ℝ) : 0 ≤ gHat r u := by
  unfold gHat; have := pi_pos; positivity

lemma continuous_gHat (r : ℝ) : Continuous (gHat r : (ι → ℝ) → ℝ) := by
  unfold gHat
  have := continuous_sq (ι := ι)
  fun_prop

lemma gHat_neg (r : ℝ) (u : ι → ℝ) : gHat r (-u) = gHat r u := by simp [gHat, sq]

lemma integrable_gauss {r : ℝ} (hr : 0 < r) : Integrable (fun v : ι → ℝ => rexp (-r * sq v)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := ι) (b := (r : ℂ)) (by simpa using hr)
    (fun _ => 0)).norm
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  rw [Complex.norm_exp]
  congr 1
  simp only [sq]
  have : (-(r : ℂ) * ∑ i, (v i : ℂ) ^ 2) = ((-r * ∑ i, v i ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]

lemma integral_gauss {r : ℝ} (hr : 0 < r) (u : ι → ℝ) :
    ∫ v : ι → ℝ, ((rexp (-r * sq v) : ℝ) : ℂ) * e (dot u v) = (gHat r u : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sum_add (ι := ι) (b := (r : ℂ)) (by simpa using hr)
    (fun i => ((2 * π * u i : ℝ) : ℂ) * I)
  have h1 : ∀ v : ι → ℝ, ((rexp (-r * sq v) : ℝ) : ℂ) * e (dot u v)
      = cexp (-(r : ℂ) * ∑ i, (v i : ℂ) ^ 2 + ∑ i, (((2 * π * u i : ℝ) : ℂ) * I) * v i) := by
    intro v
    unfold e sq dot
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    congr 1
    rw [Finset.mul_sum (Finset.univ) (fun x => (u x : ℂ) * (v x : ℂ)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [h1]
  rw [h]
  unfold gHat
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (by have := pi_pos; positivity), Complex.ofReal_exp]
  congr 2
  · push_cast; ring
  · push_cast; ring
  · unfold sq
    have : ∀ i, (((2 * π * u i : ℝ) : ℂ) * I) ^ 2 = -(4 * (π : ℂ) ^ 2 * (u i : ℂ) ^ 2) := by
      intro i; rw [mul_pow, Complex.I_sq]; push_cast; ring
    simp_rw [this]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    push_cast
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp

section Schur

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]

/-- Positivity of the Gaussian transform and Schur's test. -/
lemma gauss_schur {r : ℝ} (hr : 0 < r) (b : α → ℂ) (hb : Measurable b) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B)
    (ξ : α → ι → ℝ) (hξ : Measurable ξ) {Θ : ℝ} (hΘ : ∀ u, ∫ x, gHat r (ξ x - u) ∂ν ≤ Θ) :
    ∫ v : ι → ℝ, rexp (-r * sq v) * ‖∫ x, b x * e (dot (ξ x) v) ∂ν‖ ^ 2 ≤ Θ * ∫ x, ‖b x‖ ^ 2 ∂ν := by
  have hπ := pi_pos
  have hB0 : ∀ x, 0 ≤ B := fun x => (norm_nonneg _).trans (hB x)
  have hmdot : Measurable (fun p : (ι → ℝ) × α => dot (ξ p.2) p.1) :=
    continuous_dot.measurable.comp ((hξ.comp measurable_snd).prodMk measurable_fst)
  have hme : ∀ v : ι → ℝ, Measurable (fun x => b x * e (dot (ξ x) v)) := fun v =>
    hb.mul (continuous_e.measurable.comp (hmdot.comp (measurable_const.prodMk measurable_id)))
  have hmF : Measurable (fun p : (ι → ℝ) × (α × α) => ((rexp (-r * sq p.1) : ℝ) : ℂ) *
      (b p.2.1 * conj (b p.2.2) * e (dot (ξ p.2.1 - ξ p.2.2) p.1))) := by
    refine Measurable.mul ?_ (Measurable.mul (Measurable.mul ?_ ?_) ?_)
    · exact Complex.measurable_ofReal.comp
        ((Real.continuous_exp.comp (continuous_const.mul continuous_sq)).measurable.comp measurable_fst)
    · exact hb.comp (measurable_fst.comp measurable_snd)
    · exact (Complex.continuous_conj.measurable.comp hb).comp (measurable_snd.comp measurable_snd)
    · exact continuous_e.measurable.comp (continuous_dot.measurable.comp
        (((hξ.comp (measurable_fst.comp measurable_snd)).sub
          (hξ.comp (measurable_snd.comp measurable_snd))).prodMk measurable_fst))
  have hint : Integrable (fun p : (ι → ℝ) × (α × α) => ((rexp (-r * sq p.1) : ℝ) : ℂ) *
      (b p.2.1 * conj (b p.2.2) * e (dot (ξ p.2.1 - ξ p.2.2) p.1))) (volume.prod (ν.prod ν)) := by
    refine Integrable.mono' ((integrable_gauss (ι := ι) hr).mul_prod
      (integrable_const (μ := ν.prod ν) (B * B))) hmF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hB _) (hB _) (norm_nonneg _) (hB0 p.2.1)) (exp_pos _).le
  have h1 : ∀ v : ι → ℝ, ((rexp (-r * sq v) * ‖∫ x, b x * e (dot (ξ x) v) ∂ν‖ ^ 2 : ℝ) : ℂ)
      = ∫ p : α × α, ((rexp (-r * sq v) : ℝ) : ℂ) *
        (b p.1 * conj (b p.2) * e (dot (ξ p.1 - ξ p.2) v)) ∂(ν.prod ν) := by
    intro v
    rw [integral_const_mul, Complex.ofReal_mul]
    congr 1
    push_cast
    rw [← Complex.mul_conj', ← integral_conj, ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [map_mul, conj_e]
    rw [dot_sub, sub_eq_add_neg, e_add]
    ring
  have h2 : ((∫ v : ι → ℝ, rexp (-r * sq v) * ‖∫ x, b x * e (dot (ξ x) v) ∂ν‖ ^ 2 : ℝ) : ℂ)
      = ∫ p : α × α, b p.1 * conj (b p.2) * (gHat r (ξ p.1 - ξ p.2) : ℂ) ∂(ν.prod ν) := by
    rw [← integral_complex_ofReal]
    simp_rw [h1]
    rw [integral_integral_swap (f := fun (v : ι → ℝ) (p : α × α) => ((rexp (-r * sq v) : ℝ) : ℂ) *
        (b p.1 * conj (b p.2) * e (dot (ξ p.1 - ξ p.2) v))) hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only
    rw [← integral_gauss hr, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only; ring
  have hGle : ∀ u : ι → ℝ, gHat r u ≤ (π / r) ^ ((Fintype.card ι : ℝ) / 2) := by
    intro u
    unfold gHat
    have : rexp (-(π ^ 2 * sq u / r)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := sq_nonneg' u; have : 0 ≤ π ^ 2 * sq u / r := by positivity
      linarith
    exact mul_le_of_le_one_right (by positivity) this
  set D : ℝ := (π / r) ^ ((Fintype.card ι : ℝ) / 2) with hD
  have hD0 : 0 ≤ D := by positivity
  have hmG : Measurable (fun p : α × α => gHat r (ξ p.1 - ξ p.2)) :=
    (continuous_gHat r).measurable.comp ((hξ.comp measurable_fst).sub (hξ.comp measurable_snd))
  have hi1 : Integrable (fun p : α × α => ‖b p.1‖ ^ 2 * gHat r (ξ p.1 - ξ p.2)) (ν.prod ν) := by
    refine Integrable.of_bound ((((hb.comp measurable_fst).norm.pow_const 2).mul hmG).aestronglyMeasurable)
      (B ^ 2 * D) (Filter.Eventually.of_forall fun p => ?_)
    have := hB0 p.1
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gHat_nonneg hr _))]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hB _) 2) (hGle _) (gHat_nonneg hr _) (by positivity)
  have hi2 : Integrable (fun p : α × α => ‖b p.2‖ ^ 2 * gHat r (ξ p.1 - ξ p.2)) (ν.prod ν) := by
    refine Integrable.of_bound ((((hb.comp measurable_snd).norm.pow_const 2).mul hmG).aestronglyMeasurable)
      (B ^ 2 * D) (Filter.Eventually.of_forall fun p => ?_)
    have := hB0 p.1
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gHat_nonneg hr _))]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hB _) 2) (hGle _) (gHat_nonneg hr _) (by positivity)
  have hib : Integrable (fun x => ‖b x‖ ^ 2) ν :=
    Integrable.of_bound ((hb.norm.pow_const 2).aestronglyMeasurable) (B ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB _) 2)
  have hj1 : ∫ p : α × α, ‖b p.1‖ ^ 2 * gHat r (ξ p.1 - ξ p.2) ∂(ν.prod ν) ≤ Θ * ∫ x, ‖b x‖ ^ 2 ∂ν := by
    rw [integral_prod _ hi1, ← integral_const_mul]
    refine integral_mono hi1.integral_prod_left (hib.const_mul _) fun x => ?_
    simp only
    rw [integral_const_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans (le_of_eq ?_) (hΘ (ξ x))
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [← gHat_neg]; congr 1; abel
  have hj2 : ∫ p : α × α, ‖b p.2‖ ^ 2 * gHat r (ξ p.1 - ξ p.2) ∂(ν.prod ν) ≤ Θ * ∫ x, ‖b x‖ ^ 2 ∂ν := by
    rw [integral_prod_symm _ hi2, ← integral_const_mul]
    refine integral_mono hi2.integral_prod_right (hib.const_mul _) fun x => ?_
    simp only
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hΘ (ξ x)) (by positivity)
  have hnn : 0 ≤ ∫ v : ι → ℝ, rexp (-r * sq v) * ‖∫ x, b x * e (dot (ξ x) v) ∂ν‖ ^ 2 :=
    integral_nonneg fun v => by positivity
  calc ∫ v : ι → ℝ, rexp (-r * sq v) * ‖∫ x, b x * e (dot (ξ x) v) ∂ν‖ ^ 2
      = ‖((∫ v : ι → ℝ, rexp (-r * sq v) * ‖∫ x, b x * e (dot (ξ x) v) ∂ν‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    _ ≤ ∫ p : α × α, ((1 / 2) * (‖b p.1‖ ^ 2 * gHat r (ξ p.1 - ξ p.2))
          + (1 / 2) * (‖b p.2‖ ^ 2 * gHat r (ξ p.1 - ξ p.2))) ∂(ν.prod ν) := by
        rw [h2]
        refine norm_integral_le_of_norm_le ((hi1.const_mul _).add (hi2.const_mul _))
          (Filter.Eventually.of_forall fun p => ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (gHat_nonneg hr _)]
        nlinarith [sq_nonneg (‖b p.1‖ - ‖b p.2‖), gHat_nonneg hr (ξ p.1 - ξ p.2),
          mul_nonneg (sq_nonneg (‖b p.1‖ - ‖b p.2‖)) (gHat_nonneg hr (ξ p.1 - ξ p.2))]
    _ ≤ Θ * ∫ x, ‖b x‖ ^ 2 ∂ν := by
        rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
        linarith

end Schur

/-! ### The weight `(1+|v|²)^{-(n+1)/2}` as a mixture of Gaussians -/

/-- Half the dimension of the ambient space. -/
noncomputable def hd (ι : Type*) [Fintype ι] : ℝ := ((Fintype.card ι : ℝ) + 1) / 2

lemma hd_pos : 0 < hd ι := by unfold hd; positivity

/-- The weight. -/
noncomputable def W (v : ι → ℝ) : ℝ := (1 / (1 + sq v)) ^ hd ι

lemma W_pos (v : ι → ℝ) : 0 < W v := by
  unfold W; have := sq_nonneg' v; positivity

lemma continuous_W : Continuous (W : (ι → ℝ) → ℝ) := by
  unfold W
  refine Continuous.rpow_const ?_ (fun v => Or.inr hd_pos.le)
  exact Continuous.div (g := fun v : ι → ℝ => 1 + sq v) continuous_const (continuous_const.add continuous_sq)
    (fun v => by have := sq_nonneg' v; positivity)

lemma norm_sq_le_sq (v : ι → ℝ) : ‖v‖ ^ 2 ≤ sq v := by
  rcases isEmpty_or_nonempty ι with h | h
  · have : v = 0 := Subsingleton.elim _ _
    simp [this, sq]
  · obtain ⟨i, hi⟩ := Finite.exists_max (fun i => ‖v i‖)
    have h1 : ‖v‖ ≤ ‖v i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi
    calc ‖v‖ ^ 2 ≤ ‖v i‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = v i ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ sq v := Finset.single_le_sum (f := fun i => v i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma W_le (v : ι → ℝ) : W v ≤ 2 ^ hd ι * (1 + ‖v‖) ^ (-((Fintype.card ι : ℝ) + 1)) := by
  have h1 := norm_sq_le_sq v
  have h2 := norm_nonneg v
  have h3 : (0:ℝ) < 1 + ‖v‖ := by positivity
  have h4 : 1 / (1 + sq v) ≤ 2 * ((1 + ‖v‖) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by have := sq_nonneg' v; positivity) (by positivity)]
    nlinarith [sq_nonneg (1 - ‖v‖)]
  calc W v ≤ (2 * ((1 + ‖v‖) ^ 2)⁻¹) ^ hd ι :=
        Real.rpow_le_rpow (by have := sq_nonneg' v; positivity) h4 hd_pos.le
    _ = 2 ^ hd ι * (1 + ‖v‖) ^ (-((Fintype.card ι : ℝ) + 1)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul h3.le, ← Real.rpow_neg h3.le]
        congr 2; unfold hd; push_cast; ring

lemma integrable_W : Integrable (W : (ι → ℝ) → ℝ) := by
  have h := (integrable_one_add_norm (E := ι → ℝ) (μ := volume) (r := (Fintype.card ι : ℝ) + 1)
    (by simp)).const_mul (2 ^ hd ι)
  exact h.mono' continuous_W.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (W_pos v).le]; exact W_le v)

lemma mixture (v : ι → ℝ) :
    ∫ r in Ioi (0:ℝ), r ^ (hd ι - 1) * rexp (-((1 + sq v) * r)) = W v * Real.Gamma (hd ι) :=
  Real.integral_rpow_mul_exp_neg_mul_Ioi hd_pos (by have := sq_nonneg' v; positivity)

lemma gHat_le {r : ℝ} (hr : 0 < r) (u : ι → ℝ) :
    gHat r u ≤ (π / r) ^ ((Fintype.card ι : ℝ) / 2) * (1 + r) ^ Fintype.card ι * ∏ i, q (u i) := by
  have hπ := pi_pos
  unfold gHat
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : rexp (-(π ^ 2 * sq u / r)) = ∏ i, rexp (-(π ^ 2 * u i ^ 2 / r)) := by
    rw [← Real.exp_sum]; congr 1
    unfold sq; rw [Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div]
  have h2 : (1 + r) ^ Fintype.card ι * ∏ i, q (u i) = ∏ i, ((1 + r) * q (u i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [h1, h2]
  refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
  have h3 : 0 ≤ π ^ 2 * u i ^ 2 / r := by positivity
  have h4 : rexp (-(π ^ 2 * u i ^ 2 / r)) ≤ 1 / (1 + π ^ 2 * u i ^ 2 / r) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (π ^ 2 * u i ^ 2 / r)])
  refine h4.trans ?_
  unfold q
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (1 + r) * (1 + π ^ 2 * u i ^ 2 / r) = 1 + r + π ^ 2 * u i ^ 2 / r + π ^ 2 * u i ^ 2 := by
    field_simp; ring
  have h6 : (1:ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [h5]; nlinarith [sq_nonneg (u i)]

/-- The constant in the sieve inequality. -/
noncomputable def CW (ι : Type*) [Fintype ι] : ℝ :=
  (Real.Gamma (hd ι))⁻¹ * ∫ r in Ioi (0:ℝ), r ^ (hd ι - 1) * rexp (-r) *
    ((π / r) ^ ((Fintype.card ι : ℝ) / 2) * (1 + r) ^ Fintype.card ι * C3 ι)

lemma CW_nonneg : 0 ≤ CW ι := by
  unfold CW
  refine mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hd_pos).le) ?_
  refine setIntegral_nonneg measurableSet_Ioi fun r hr => ?_
  have hr0 : (0:ℝ) < r := hr
  have := C3_nonneg (ι := ι); have := pi_pos
  positivity

lemma integrableOn_CW : IntegrableOn (fun r : ℝ => r ^ (hd ι - 1) * rexp (-r) *
    ((π / r) ^ ((Fintype.card ι : ℝ) / 2) * (1 + r) ^ Fintype.card ι * C3 ι)) (Ioi 0) := by
  have hπ := pi_pos
  have hC := C3_nonneg (ι := ι)
  set n := Fintype.card ι with hn
  have h0 : IntegrableOn (fun r : ℝ => r ^ ((1:ℝ) / 2 - 1) * rexp (-((1/2) * r))) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)
    have h2 := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => rexp (-x) * x ^ ((1:ℝ) / 2 - 1)) 0
      (a := 1 / 2) (by norm_num)).mpr (by simpa using h)
    refine IntegrableOn.congr_fun (h2.const_mul ((1 / 2 : ℝ) ^ (-((1:ℝ) / 2 - 1)))) (fun r hr => ?_) measurableSet_Ioi
    have hr0 : (0:ℝ) < r := hr
    rw [Real.mul_rpow (by norm_num) hr0.le, Real.rpow_neg (by norm_num)]
    field_simp
  refine Integrable.mono' (h0.const_mul (π ^ ((n:ℝ) / 2) * (n.factorial * 2 ^ n * rexp (1 / 2)) * C3 ι)) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro r hr
    have hr0 : (0:ℝ) < r := hr
    refine ContinuousAt.continuousWithinAt ?_
    refine ((ContinuousAt.rpow_const continuousAt_id (Or.inl hr0.ne')).mul (by fun_prop)).mul
      (((ContinuousAt.rpow_const (continuousAt_const.div continuousAt_id hr0.ne')
        (Or.inl (div_pos hπ hr0).ne')).mul (by fun_prop)).mul continuousAt_const)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun r hr => ?_)
    have hr0 : (0:ℝ) < r := hr
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (1 + r) ^ n ≤ n.factorial * 2 ^ n * (rexp (1 / 2) * rexp ((1 / 2) * r)) := by
      have h := Real.pow_div_factorial_le_exp ((1 + r) / 2) (by positivity) n
      rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h
      rw [← Real.exp_add]
      calc (1 + r) ^ n ≤ rexp ((1 + r) / 2) * n.factorial * 2 ^ n := h
        _ = _ := by rw [show (1 + r) / 2 = 1 / 2 + 1 / 2 * r by ring]; ring
    have h2 : rexp (-r) * rexp ((1 / 2) * r) = rexp (-((1/2) * r)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : r ^ (hd ι - 1) * (π / r) ^ ((n:ℝ) / 2) = π ^ ((n:ℝ) / 2) * r ^ ((1:ℝ) / 2 - 1) := by
      rw [Real.div_rpow hπ.le hr0.le, mul_div_assoc', mul_comm, mul_div_assoc, ← Real.rpow_sub hr0]
      congr 2; unfold hd; rw [← hn]; ring
    calc r ^ (hd ι - 1) * rexp (-r) * ((π / r) ^ ((n:ℝ) / 2) * (1 + r) ^ n * C3 ι)
        = (r ^ (hd ι - 1) * (π / r) ^ ((n:ℝ) / 2)) * (rexp (-r) * C3 ι) * (1 + r) ^ n := by ring
      _ ≤ (r ^ (hd ι - 1) * (π / r) ^ ((n:ℝ) / 2)) * (rexp (-r) * C3 ι) *
            (n.factorial * 2 ^ n * (rexp (1 / 2) * rexp ((1 / 2) * r))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = π ^ ((n:ℝ) / 2) * (n.factorial * 2 ^ n * rexp (1 / 2)) * C3 ι *
            (r ^ ((1:ℝ) / 2 - 1) * (rexp (-r) * rexp ((1 / 2) * r))) := by rw [h3]; ring
      _ = _ := by rw [h2]

end ZorichMap
