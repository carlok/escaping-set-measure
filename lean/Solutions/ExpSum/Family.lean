import Mathlib
import Solutions.ExpSum.Preimage

/-! The translates of an exponential sum, its size `Λ`, strips, cones, and estimates on discs of a fixed large radius. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace ExpSum

variable {q : ℕ}

/-- The coefficients of the translate `ζ ↦ es b c (z + ζ)`. -/
noncomputable def tr (b c : Fin q → ℂ) (z : ℂ) : Fin q → ℂ := fun j => c j * cexp (b j * z)

lemma es_add (b c : Fin q → ℂ) (z ζ : ℂ) : es b c (z + ζ) = es b (tr b c z) ζ := by
  unfold es tr
  exact Finset.sum_congr rfl fun j _ => by rw [mul_add, Complex.exp_add]; ring

lemma tr_ne_zero {b c : Fin q → ℂ} (hc : c ≠ 0) (z : ℂ) : tr b c z ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
  exact Function.ne_iff.mpr ⟨j, mul_ne_zero hj (Complex.exp_ne_zero _)⟩

lemma norm_es_le (b c : Fin q → ℂ) (z : ℂ) : ‖es b c z‖ ≤ q * ‖tr b c z‖ := by
  calc ‖es b c z‖ ≤ ∑ j, ‖tr b c z j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin q, ‖tr b c z‖ := Finset.sum_le_sum fun j _ => norm_le_pi_norm _ j
    _ = _ := by simp

/-- An upper bound for the frequencies. -/
noncomputable def bs (b : Fin q → ℂ) : ℝ := ∑ j, ‖b j‖

lemma bs_nonneg (b : Fin q → ℂ) : 0 ≤ bs b := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma norm_le_bs (b : Fin q → ℂ) (j : Fin q) : ‖b j‖ ≤ bs b :=
  Finset.single_le_sum (f := fun j => ‖b j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

lemma norm_tr_le (b c : Fin q → ℂ) (z : ℂ) : ‖tr b c z‖ ≤ ‖c‖ * Real.exp (bs b * ‖z‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  unfold tr
  rw [norm_mul]
  refine mul_le_mul (norm_le_pi_norm c j) ?_ (norm_nonneg _) (norm_nonneg _)
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_le_bs b j) (norm_nonneg _)

lemma tr_tr (b c : Fin q → ℂ) (z ζ : ℂ) : tr b (tr b c z) ζ = tr b c (z + ζ) := by
  ext j; simp only [tr]; rw [mul_add, Complex.exp_add]; ring

lemma tr_zero (b c : Fin q → ℂ) : tr b c 0 = c := by ext j; simp [tr]

lemma norm_tr_ge (b c : Fin q → ℂ) (z : ℂ) : ‖c‖ * Real.exp (-(bs b * ‖z‖)) ≤ ‖tr b c z‖ := by
  have h1 := norm_tr_le b (tr b c z) (-z)
  rw [tr_tr, add_neg_cancel, tr_zero, norm_neg] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h1

lemma continuous_tr (b c : Fin q → ℂ) : Continuous (tr b c) := by unfold tr; fun_prop

/-- The derivative of an exponential sum on a disc. -/
lemma norm_deriv_es_le (b c : Fin q → ℂ) (ζ : ℂ) :
    ‖deriv (es b c) ζ‖ ≤ q * bs b * Real.exp (bs b * ‖ζ‖) * ‖c‖ := by
  rw [deriv_es]
  refine (norm_es_le _ _ _).trans ?_
  have h1 : ‖fun j => b j * c j‖ ≤ bs b * ‖c‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (bs_nonneg b) (norm_nonneg _))).mpr fun j => ?_
    rw [norm_mul]
    exact mul_le_mul (norm_le_bs b j) (norm_le_pi_norm c j) (norm_nonneg _) (bs_nonneg b)
  calc _ ≤ q * (‖fun j => b j * c j‖ * Real.exp (bs b * ‖ζ‖)) := by gcongr; exact norm_tr_le _ _ _
    _ ≤ q * (bs b * ‖c‖ * Real.exp (bs b * ‖ζ‖)) := by gcongr
    _ = _ := by ring

/-- `Λ` grows exponentially to the right. -/
lemma norm_tr_right {b : Fin q → ℂ} {β : ℝ} (hβ : ∀ j, β ≤ (b j).re) (c : Fin q → ℂ) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (β * t) * ‖tr b c z‖ ≤ ‖tr b c (z + t)‖ := by
  rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [le_div_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (norm_le_pi_norm (tr b c (z + t)) j)
  have h1 : tr b c (z + t) j = tr b c z j * cexp (b j * t) := by simp only [tr]; rw [mul_add, Complex.exp_add]; ring
  have h2 : (b j * (t:ℂ)).re = (b j).re * t := by simp
  rw [h1, norm_mul, Complex.norm_exp, h2]
  gcongr
  exact hβ j

/-- The part of a horizontal strip where `log Λ` lies in a given interval has small area. -/
lemma volume_strip {b : Fin q → ℂ} {β : ℝ} (hβ0 : 0 < β) (hβ : ∀ j, β ≤ (b j).re) {c : Fin q → ℂ} (hc : c ≠ 0)
    {r u v : ℝ} (hr : 0 ≤ r) :
    volume {w : ℂ | |w.im| ≤ r ∧ u ≤ Real.log ‖tr b c w‖ ∧ Real.log ‖tr b c w‖ ≤ v}
      ≤ ENNReal.ofReal (2 * r * ((v - u) / β)) := by
  set S := {w : ℂ | |w.im| ≤ r ∧ u ≤ Real.log ‖tr b c w‖ ∧ Real.log ‖tr b c w‖ ≤ v} with hS
  have hlm : Measurable fun w => Real.log ‖tr b c w‖ := Real.measurable_log.comp (continuous_tr b c).norm.measurable
  have him : MeasurableSet {w : ℂ | |w.im| ≤ r} := (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hSm : MeasurableSet S := by
    refine him.inter
      ((measurableSet_le measurable_const hlm).inter (measurableSet_le hlm measurable_const))
  have h1 : volume S = volume (Complex.measurableEquivRealProd.symm ⁻¹' S) :=
    (Complex.volume_preserving_equiv_real_prod.symm.measure_preimage hSm.nullMeasurableSet).symm
  rw [h1, Measure.volume_eq_prod, Measure.prod_apply_symm (Complex.measurableEquivRealProd.symm.measurable hSm)]
  have h2 : ∀ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' (Complex.measurableEquivRealProd.symm ⁻¹' S))
      ≤ (Icc (-r) r).indicator (fun _ => ENNReal.ofReal ((v - u) / β)) y := fun y => by
    by_cases hy : y ∈ Icc (-r) r
    · rw [indicator_of_mem hy]
      refine (Real.volume_le_diam _).trans (Metric.ediam_le_of_forall_dist_le fun x hx x' hx' => ?_)
      have key : ∀ x x' : ℝ, x ≤ x' → (⟨x, y⟩ : ℂ) ∈ S → (⟨x', y⟩ : ℂ) ∈ S → x' - x ≤ (v - u) / β := by
        intro x x' hxx h3 h4
        have h5 := norm_tr_right hβ c ⟨x, y⟩ (t := x' - x) (by linarith)
        have h6 : (⟨x, y⟩ : ℂ) + ((x' - x : ℝ) : ℂ) = ⟨x', y⟩ := by apply Complex.ext <;> simp
        rw [h6] at h5
        have h7 : 0 < ‖tr b c ⟨x, y⟩‖ := norm_pos_iff.mpr (tr_ne_zero hc _)
        have h8 := Real.log_le_log (by positivity) h5
        rw [Real.log_mul (Real.exp_pos _).ne' h7.ne', Real.log_exp] at h8
        rw [le_div_iff₀ hβ0]
        have h9 := h3.2.1; have h10 := h4.2.2
        linarith
      rw [Real.dist_eq]
      rcases le_total x x' with h | h
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact key x x' h hx hx'
      · rw [abs_of_nonneg (by linarith)]; exact key x' x h hx' hx
    · rw [indicator_of_notMem hy]
      have : (fun x : ℝ => (x, y)) ⁻¹' (Complex.measurableEquivRealProd.symm ⁻¹' S) = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => hy ?_
        exact abs_le.mp hx.1
      rw [this, measure_empty]
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, mul_comm, ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- An open cone about the negative real axis. -/
def Cone (α : ℝ) : Set ℂ := {w | |w.im| < -(α * w.re)}

lemma isOpen_Cone (α : ℝ) : IsOpen (Cone α) := isOpen_lt (by fun_prop) (by fun_prop)

lemma smul_mem_Cone {α t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ∈ Cone α) : (t : ℂ) * w ∈ Cone α := by
  unfold Cone at *
  simp only [mem_ofPred_eq, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    sub_zero, abs_mul, abs_of_pos ht] at *
  nlinarith

/-- On a narrow cone, far from `0`, the exponential sum is small. -/
lemma small_on_cone {b : Fin q → ℂ} {β : ℝ} (hβ0 : 0 < β) (hβ : ∀ j, β ≤ (b j).re) (c : Fin q → ℂ) :
    ∃ α x₁ : ℝ, 0 < α ∧ 0 < x₁ ∧ ∀ w ∈ Cone (2 * α), w.re ≤ -x₁ → ‖es b c w‖ < 1 := by
  set α : ℝ := β / (4 * (bs b + 1)) with hα
  have hbs := bs_nonneg b
  have hα0 : 0 < α := by positivity
  set A : ℝ := ∑ j, ‖c j‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨α, 2 / β * (A + 1), hα0, by positivity, fun w hw hwr => ?_⟩
  have hx : 0 < -w.re := by have : 0 < 2 / β * (A + 1) := by positivity
                            linarith
  have hαb : 2 * α * bs b ≤ β / 2 := by
    rw [hα]
    calc 2 * (β / (4 * (bs b + 1))) * bs b = β / 2 * (bs b / (bs b + 1)) := by field_simp; ring
      _ ≤ β / 2 * 1 := by gcongr; rw [div_le_one (by linarith)]; linarith
      _ = _ := mul_one _
  have h1 : ∀ j, (b j * w).re ≤ -(A + 1) := fun j => by
    have h2 : |(b j).im * w.im| ≤ bs b * (2 * α * -w.re) := by
      rw [abs_mul]
      refine mul_le_mul ((Complex.abs_im_le_norm _).trans (norm_le_bs b j)) ?_ (abs_nonneg _) hbs
      have h : |w.im| < -(2 * α * w.re) := hw
      linarith
    have h3 := neg_abs_le ((b j).im * w.im)
    have h4 : β * -w.re ≤ (b j).re * -w.re := mul_le_mul_of_nonneg_right (hβ j) hx.le
    have h5 : bs b * (2 * α * -w.re) ≤ β / 2 * -w.re := by
      calc _ = 2 * α * bs b * -w.re := by ring
        _ ≤ _ := by gcongr
    have h6 : A + 1 ≤ β / 2 * -w.re := by
      calc A + 1 = β / 2 * (2 / β * (A + 1)) := by field_simp
        _ ≤ _ := by gcongr; linarith
    rw [Complex.mul_re]; linarith
  have h7 : ‖es b c w‖ ≤ A * Real.exp (-(A + 1)) := by
    unfold es
    rw [hA, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_mul, Complex.norm_exp]
    gcongr; exact h1 j
  refine lt_of_le_of_lt h7 ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  have := Real.add_one_le_exp (A + 1)
  linarith

/-- A nonconstant exponential sum takes values in every nonempty open set. -/
lemma exists_mem_open {b : Fin q → ℂ} (hb : Function.Injective b) (hb0 : ∀ j, b j ≠ 0) (hq : 0 < q) {c : Fin q → ℂ}
    (hc : c ≠ 0) {O : Set ℂ} (hO : IsOpen O) {w₀ : ℂ} (hw₀ : w₀ ∈ O) : ∃ ζ, es b c ζ ∈ O := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO w₀ hw₀
  have h1 : ∀ ζ, ε ≤ ‖es b c ζ - w₀‖ := fun ζ => by
    by_contra h; push Not at h
    exact hcon ζ (hεO (by rwa [mem_ball, dist_eq_norm]))
  have h2 : ∀ ζ, es b c ζ - w₀ ≠ 0 := fun ζ => norm_pos_iff.mp (lt_of_lt_of_le hε (h1 ζ))
  have h3 : Differentiable ℂ fun ζ => (es b c ζ - w₀)⁻¹ := ((differentiable_es b c).sub_const w₀).inv h2
  have h4 : Bornology.IsBounded (range fun ζ => (es b c ζ - w₀)⁻¹) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨ε⁻¹, ?_⟩
    rintro _ ⟨ζ, rfl⟩
    simp only [norm_inv]; exact inv_anti₀ hε (h1 ζ)
  have h5 : es b c = fun _ => es b c 0 := by
    ext ζ
    have := h3.apply_eq_apply_of_bounded h4 ζ 0
    simpa using this
  obtain ⟨t₀, C, κ, ht0, -, -, hκ, H⟩ := preimage_pow hb hb0 hq
  obtain ⟨⟨ζ, -, h6⟩, -⟩ := H c hc t₀ ht0 le_rfl
  rw [h5, deriv_const, norm_zero] at h6
  have := norm_pos_iff.mpr hc
  have h7 : 0 < κ * ‖c‖ * t₀ ^ (q - 1) := by positivity
  linarith

/-- On a large disc, a fixed amount of area is mapped into a cone, away from `0`. -/
lemma cone_hit {b : Fin q → ℂ} (hb : Function.Injective b) (hb0 : ∀ j, b j ≠ 0) (hq : 0 < q) {α : ℝ} (hα : 0 < α) :
    ∃ ρ θ : ℝ, 1 ≤ ρ ∧ 0 < θ ∧ ∀ c : Fin q → ℂ, c ≠ 0 →
      ENNReal.ofReal θ ≤ volume {ζ | ‖ζ‖ ≤ ρ ∧ es b c ζ ∈ Cone α ∧ θ * ‖c‖ ≤ ‖es b c ζ‖} := by
  have h1 : ∃ ρ θ : ℝ, 1 ≤ ρ ∧ 0 < θ ∧ ∀ c ∈ sphere (0 : Fin q → ℂ) 1,
      ENNReal.ofReal θ ≤ volume {ζ | ‖ζ‖ ≤ ρ ∧ es b c ζ ∈ Cone α ∧ θ ≤ ‖es b c ζ‖} := by
    refine (isCompact_sphere (0 : Fin q → ℂ) 1).induction_on
      (p := fun s => ∃ ρ θ : ℝ, 1 ≤ ρ ∧ 0 < θ ∧ ∀ c ∈ s,
        ENNReal.ofReal θ ≤ volume {ζ | ‖ζ‖ ≤ ρ ∧ es b c ζ ∈ Cone α ∧ θ ≤ ‖es b c ζ‖}) ?_ ?_ ?_ ?_
    · exact ⟨1, 1, le_rfl, one_pos, fun c hc => absurd hc (notMem_empty c)⟩
    · rintro s t hst ⟨ρ, θ, h1, h2, h3⟩
      exact ⟨ρ, θ, h1, h2, fun c hc => h3 c (hst hc)⟩
    · rintro s t ⟨ρ, θ, h1, h2, h3⟩ ⟨ρ', θ', h1', h2', h3'⟩
      refine ⟨max ρ ρ', min θ θ', h1.trans (le_max_left _ _), lt_min h2 h2', fun c hc => ?_⟩
      rcases hc with hc | hc
      · refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ((h3 c hc).trans (measure_mono ?_))
        exact fun ζ hζ => ⟨hζ.1.trans (le_max_left _ _), hζ.2.1, (min_le_left _ _).trans hζ.2.2⟩
      · refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ((h3' c hc).trans (measure_mono ?_))
        exact fun ζ hζ => ⟨hζ.1.trans (le_max_right _ _), hζ.2.1, (min_le_right _ _).trans hζ.2.2⟩
    · intro c₀ hc₀
      have hc0 : c₀ ≠ 0 := by
        intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hc₀; exact zero_ne_one hc₀
      obtain ⟨ζ₀, hζ₀⟩ := exists_mem_open hb hb0 hq hc0 (isOpen_Cone α) (w₀ := -1) (by simp [Cone, hα])
      have hv : es b c₀ ζ₀ ≠ 0 := by
        intro h; rw [h] at hζ₀; simp [Cone] at hζ₀
      set η := ‖es b c₀ ζ₀‖ / 2 with hη
      have hη0 : 0 < η := by have := norm_pos_iff.mpr hv; positivity
      have hcont : Continuous fun x : (Fin q → ℂ) × ℂ => es b x.1 x.2 := by unfold es; fun_prop
      have hopen : IsOpen {x : (Fin q → ℂ) × ℂ | es b x.1 x.2 ∈ Cone α ∧ η < ‖es b x.1 x.2‖} :=
        ((isOpen_Cone α).preimage hcont).inter (isOpen_lt continuous_const hcont.norm)
      have hmem : (c₀, ζ₀) ∈ {x : (Fin q → ℂ) × ℂ | es b x.1 x.2 ∈ Cone α ∧ η < ‖es b x.1 x.2‖} :=
        ⟨hζ₀, by rw [hη]; have := norm_pos_iff.mpr hv; simp only []; linarith⟩
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hopen.mem_nhds hmem)
      obtain ⟨ε, hε, hεV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
      refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, max 1 (‖ζ₀‖ + ε), min η (Real.pi * ε ^ 2), le_max_left _ _,
        lt_min hη0 (by have := Real.pi_pos; positivity), fun c hc => ?_⟩
      refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
      rw [← vol_closedBall ζ₀ hε.le]
      refine measure_mono fun ζ hζ => ?_
      have h2 := hUV (mk_mem_prod hc (hεV hζ))
      refine ⟨le_trans ?_ (le_max_right _ _), h2.1, (min_le_left _ _).trans (le_of_lt h2.2)⟩
      rw [mem_closedBall, dist_eq_norm] at hζ
      have := norm_add_le (ζ - ζ₀) ζ₀
      rw [sub_add_cancel] at this; linarith
  obtain ⟨ρ, θ, h2, h3, h4⟩ := h1
  refine ⟨ρ, θ, h2, h3, fun c hc => ?_⟩
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  set c' : Fin q → ℂ := fun j => ((‖c‖⁻¹ : ℝ) : ℂ) * c j with hc'
  have h5 : ∀ ζ, es b c ζ = ((‖c‖ : ℝ) : ℂ) * es b c' ζ := fun ζ => by
    unfold es; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ((‖c‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    simp only [hc']; push_cast; field_simp
  have h6 : ‖c'‖ = 1 := by
    have : c' = (‖c‖⁻¹ : ℝ) • c := by ext j; simp [hc']
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc0), inv_mul_cancel₀ hc0.ne']
  refine (h4 c' (mem_sphere_zero_iff_norm.mpr h6)).trans (measure_mono fun ζ hζ => ⟨hζ.1, ?_, ?_⟩)
  · rw [h5]; exact smul_mem_Cone hc0 hζ.2.1
  · rw [h5, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, mul_comm]
    gcongr; exact hζ.2.2

/-- Sets which are small on all small discs are small on a large disc. -/
lemma exists_cover (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ n : ℕ, ∀ S : Set ℂ, ∀ m : ℝ≥0∞, (∀ p : ℂ, ‖p‖ ≤ ρ → volume {ζ | ‖ζ‖ ≤ t ∧ p + ζ ∈ S} ≤ m) →
      volume {ζ | ‖ζ‖ ≤ ρ ∧ ζ ∈ S} ≤ n * m := by
  obtain ⟨P, hP, hPf, hPc⟩ := (isCompact_closedBall (0:ℂ) ρ).finite_cover_balls ht
  refine ⟨hPf.toFinset.card, fun S m h => ?_⟩
  have h1 : {ζ | ‖ζ‖ ≤ ρ ∧ ζ ∈ S} ⊆ ⋃ p ∈ hPf.toFinset, (fun ζ => p + ζ) '' {ζ | ‖ζ‖ ≤ t ∧ p + ζ ∈ S} := fun ζ hζ => by
    obtain ⟨p, hp, hζp⟩ := mem_iUnion₂.mp (hPc (mem_closedBall_zero_iff.mpr hζ.1))
    refine mem_iUnion₂.mpr ⟨p, hPf.mem_toFinset.mpr hp, ζ - p, ⟨?_, by simpa using hζ.2⟩, by simp⟩
    rw [mem_ball, dist_eq_norm] at hζp; exact hζp.le
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc _ ≤ ∑ _p ∈ hPf.toFinset, m := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [image_add_left, measure_preimage_add]
        exact h p (mem_closedBall_zero_iff.mp (hP (hPf.mem_toFinset.mp hp)))
    _ = _ := by simp

/-- The estimates of the previous file on a disc of a fixed radius `ρ`. -/
lemma large_disc {b : Fin q → ℂ} (hb : Function.Injective b) (hb0 : ∀ j, b j ≠ 0) (hq : 0 < q) (ρ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : Fin q → ℂ, c ≠ 0 →
      (∀ N : ℝ, 1 ≤ N → volume {ζ | ‖ζ‖ ≤ ρ ∧ ‖deriv (es b c) ζ‖ < ‖c‖ / N} ≤ ENNReal.ofReal (C * (1 / N) ^ (1 / (q:ℝ)))) ∧
      ∀ X : Set ℂ, MeasurableSet X → ∀ D : ℝ, 0 ≤ D → volume X ≤ ENNReal.ofReal (D * ‖c‖ ^ 2) →
        volume {ζ | ‖ζ‖ ≤ ρ ∧ es b c ζ ∈ X} ≤ ENNReal.ofReal (C * D ^ (1 / (q:ℝ))) := by
  obtain ⟨t₀, C, κ, ht0, ht1, hC, hκ, H⟩ := preimage_pow hb hb0 hq
  obtain ⟨n, hn⟩ := exists_cover ρ ht0
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  set e : ℝ := Real.exp (-(bs b * ρ)) with he
  have he0 : 0 < e := Real.exp_pos _
  set κ₂ : ℝ := κ * e * t₀ ^ (q - 1) with hκ₂
  have hκ20 : 0 < κ₂ := by positivity
  have htr : ∀ (c : Fin q → ℂ) (p : ℂ), ‖p‖ ≤ ρ → ‖c‖ * e ≤ ‖tr b c p‖ := fun c p hp => by
    refine le_trans ?_ (norm_tr_ge b c p)
    have := bs_nonneg b
    rw [he]; gcongr
  have hball : ∀ S : Set ℂ, volume {ζ : ℂ | ‖ζ‖ ≤ t₀ ∧ ζ ∈ S} ≤ ENNReal.ofReal (Real.pi * t₀ ^ 2) := fun S => by
    rw [← vol_closedBall 0 ht0.le]
    exact measure_mono fun ζ hζ => mem_closedBall_zero_iff.mpr hζ.1
  set K₁ : ℝ := Real.pi * C * t₀ ^ 2 * ((C / κ₂) ^ 2) ^ (1 / (q:ℝ)) with hK₁
  set K₂ : ℝ := Real.pi * C * t₀ ^ 2 * (1 / (t₀ * κ₂) ^ 2) ^ (1 / (q:ℝ)) with hK₂
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  have hCt : Real.pi * t₀ ^ 2 ≤ Real.pi * C * t₀ ^ 2 := by
    calc Real.pi * t₀ ^ 2 = Real.pi * 1 * t₀ ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine ⟨(n + 1) * (K₁ + K₂), by positivity, fun c hc => ⟨fun N hN => ?_, fun X hX D hD hXD => ?_⟩⟩
  · have hN0 : 0 < N := by linarith
    have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine (hn {ζ | ‖deriv (es b c) ζ‖ < ‖c‖ / N} (ENNReal.ofReal (K₁ * (1 / N) ^ (1 / (q:ℝ)))) fun p hp => ?_).trans ?_
    · have hder : ∀ ζ, deriv (es b c) (p + ζ) = deriv (es b (tr b c p)) ζ := fun ζ => by
        have h1 : es b (tr b c p) = fun ζ => es b c (p + ζ) := by ext ζ; rw [es_add]
        rw [h1, deriv_comp_const_add]
      obtain ⟨⟨ζ₀, hζ₀, hlow⟩, hsub, -⟩ := H (tr b c p) (tr_ne_zero hc p) t₀ ht0 le_rfl
      have hlow2 : κ₂ * ‖c‖ ≤ ‖deriv (es b (tr b c p)) ζ₀‖ := by
        refine le_trans ?_ hlow
        calc κ₂ * ‖c‖ = κ * (‖c‖ * e) * t₀ ^ (q - 1) := by rw [hκ₂]; ring
          _ ≤ _ := by gcongr; exact htr c p hp
      have hNK : ((C / κ₂) ^ 2) ^ (1 / (q:ℝ)) * (1 / N) ^ (1 / (q:ℝ)) = ((C / κ₂) ^ 2 * (1 / N)) ^ (1 / (q:ℝ)) :=
        (Real.mul_rpow (by positivity) (by positivity)).symm
      by_cases hy : C / (κ₂ * N) ≤ 1
      · set δ : ℝ := (C / (κ₂ * N)) ^ (1 / (q:ℝ)) with hδ
        have hy0 : 0 < C / (κ₂ * N) := by positivity
        have hδ0 : 0 < δ := Real.rpow_pos_of_pos hy0 _
        have hδ1 : δ ≤ 1 := Real.rpow_le_one hy0.le hy (by positivity)
        have hδq : δ ^ q = C / (κ₂ * N) := by
          rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le, one_div, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
        have h2 : C / (κ₂ * N) ≤ δ ^ (q - 1) := by rw [← hδq]; exact pow_le_pow_of_le_one hδ0.le hδ1 (by omega)
        refine (measure_mono ?_).trans ((hsub δ hδ0 hδ1 ζ₀ hζ₀).trans (ENNReal.ofReal_le_ofReal ?_))
        · rintro ζ ⟨h3, h4⟩
          refine ⟨h3, ?_⟩
          have h4' : ‖deriv (es b c) (p + ζ)‖ < ‖c‖ / N := h4
          rw [hder] at h4'
          refine lt_of_lt_of_le h4' ?_
          calc ‖c‖ / N = C / (κ₂ * N) * (κ₂ * ‖c‖) / C := by field_simp
            _ ≤ _ := by gcongr
        · have h5 : δ ^ 2 ≤ ((C / κ₂) ^ 2 * (1 / N)) ^ (1 / (q:ℝ)) := by
            rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le, mul_comm (1 / (q:ℝ)), Real.rpow_mul hy0.le]
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            rw [Real.rpow_natCast]
            calc (C / (κ₂ * N)) ^ 2 = (C / κ₂) ^ 2 * (1 / N) * (1 / N) := by field_simp
              _ ≤ (C / κ₂) ^ 2 * (1 / N) * 1 := by gcongr; rw [div_le_one hN0]; exact hN
              _ = _ := mul_one _
          calc C * δ ^ 2 * t₀ ^ 2 ≤ C * ((C / κ₂) ^ 2 * (1 / N)) ^ (1 / (q:ℝ)) * t₀ ^ 2 := by gcongr
            _ ≤ Real.pi * (C * ((C / κ₂) ^ 2 * (1 / N)) ^ (1 / (q:ℝ)) * t₀ ^ 2) :=
                le_mul_of_one_le_left (by positivity) (by linarith)
            _ = _ := by rw [hK₁, ← hNK]; ring
      · push Not at hy
        refine (hball {ζ | p + ζ ∈ {ζ | ‖deriv (es b c) ζ‖ < ‖c‖ / N}}).trans (ENNReal.ofReal_le_ofReal ?_)
        have h6 : 1 ≤ ((C / κ₂) ^ 2 * (1 / N)) ^ (1 / (q:ℝ)) := by
          refine Real.one_le_rpow ?_ (by positivity)
          have h7 : N ≤ C / κ₂ := by
            have : C / (κ₂ * N) = C / κ₂ / N := by field_simp
            rw [this, one_lt_div hN0] at hy; exact hy.le
          rw [mul_one_div, one_le_div hN0]; nlinarith
        rw [hK₁, mul_assoc (Real.pi * C * t₀ ^ 2), hNK]
        exact hCt.trans (le_mul_of_one_le_right (by positivity) h6)
    · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h8 : 0 ≤ (1 / N) ^ (1 / (q:ℝ)) := by positivity
      rw [← mul_assoc]
      gcongr <;> linarith
  · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine (hn (es b c ⁻¹' X) (ENNReal.ofReal (K₂ * D ^ (1 / (q:ℝ)))) fun p hp => ?_).trans ?_
    · obtain ⟨⟨ζ₀, hζ₀, hlow⟩, -, hpre⟩ := H (tr b c p) (tr_ne_zero hc p) t₀ ht0 le_rfl
      have hlow2 : κ₂ * ‖c‖ ≤ ‖deriv (es b (tr b c p)) ζ₀‖ := by
        refine le_trans ?_ hlow
        calc κ₂ * ‖c‖ = κ * (‖c‖ * e) * t₀ ^ (q - 1) := by rw [hκ₂]; ring
          _ ≤ _ := by gcongr; exact htr c p hp
      have hDK : (1 / (t₀ * κ₂) ^ 2) ^ (1 / (q:ℝ)) * D ^ (1 / (q:ℝ)) = (1 / (t₀ * κ₂) ^ 2 * D) ^ (1 / (q:ℝ)) :=
        (Real.mul_rpow (by positivity) hD).symm
      by_cases hy : 1 / (t₀ * κ₂) ^ 2 * D ≤ 1
      · have h1 := hpre X hX _ (t₀ * (κ₂ * ‖c‖)) (by positivity) hy (by positivity)
          (hXD.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp)))) ζ₀ hζ₀ (by gcongr)
        have h2 : {ζ | ‖ζ‖ ≤ t₀ ∧ p + ζ ∈ es b c ⁻¹' X} = {ζ | ‖ζ‖ ≤ t₀ ∧ es b (tr b c p) ζ ∈ X} := by
          ext ζ; simp only [mem_ofPred_eq, mem_preimage, es_add]
        rw [h2]
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hK₂, mul_assoc (Real.pi * C * t₀ ^ 2), hDK]
        calc _ ≤ Real.pi * (C * t₀ ^ 2 * (1 / (t₀ * κ₂) ^ 2 * D) ^ (1 / (q:ℝ))) :=
              le_mul_of_one_le_left (by positivity) (by linarith)
          _ = _ := by ring
      · push Not at hy
        refine (hball {ζ | p + ζ ∈ es b c ⁻¹' X}).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hK₂, mul_assoc (Real.pi * C * t₀ ^ 2), hDK]
        exact hCt.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hy.le (by positivity)))
    · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h8 : 0 ≤ D ^ (1 / (q:ℝ)) := by positivity
      rw [← mul_assoc]
      gcongr <;> linarith

end ExpSum
