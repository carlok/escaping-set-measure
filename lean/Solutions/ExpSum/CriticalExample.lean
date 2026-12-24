import Mathlib
import Solutions.ExpSum.CriticalValues

/-! An example for Theorem D: `λ (e^z + e^{(1 + 2πi) z})` with unbounded critical values and a null
escaping set. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace ExpSum.CritEx

noncomputable def βe : ℂ := 1 + 2 * Real.pi * I
noncomputable def u₀ : ℂ := -1 / βe
noncomputable def c₁ : ℂ := Complex.log u₀ / (2 * Real.pi * I)
noncomputable def lam : ℂ := -1 / (cexp (c₁.im * I) * (1 + u₀))
noncomputable def bE : Fin 2 → ℂ := ![1, βe]
noncomputable def aE : Fin 2 → ℂ := ![lam, lam]

lemma βe_re : βe.re = 1 := by simp [βe]
lemma βe_im : βe.im = 2 * Real.pi := by simp [βe]
lemma βe_ne : βe ≠ 0 := fun h => by have := congrArg Complex.re h; rw [βe_re] at this; simp at this
lemma one_ne_βe : (1 : ℂ) ≠ βe := fun h => by
  have := congrArg Complex.im h; rw [βe_im] at this; simp at this
lemma norm_βe : 6 ≤ ‖βe‖ := by
  have h1 := Complex.abs_im_le_norm βe
  rw [βe_im, abs_of_pos (by positivity)] at h1
  linarith [Real.pi_gt_three]
lemma βe_u₀ : βe * u₀ = -1 := by rw [u₀]; field_simp [βe_ne]
lemma u₀_ne : u₀ ≠ 0 := by rw [u₀]; exact div_ne_zero (by norm_num) βe_ne
lemma norm_u₀ : ‖u₀‖ ≤ 1 / 6 := by
  have h := norm_βe
  rw [u₀, norm_div, norm_neg, norm_one, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
lemma norm_one_add_u₀ : 5 / 6 ≤ ‖1 + u₀‖ := by
  have := norm_sub_norm_le (1 : ℂ) (-u₀)
  rw [sub_neg_eq_add, norm_neg, norm_one] at this
  linarith [norm_u₀]
lemma one_add_u₀_ne : 1 + u₀ ≠ 0 := fun h => by
  have := norm_one_add_u₀; rw [h, norm_zero] at this; linarith
lemma two_pi_I_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
lemma exp_c₁ : cexp (2 * Real.pi * I * c₁) = u₀ := by
  have : 2 * Real.pi * I * c₁ = Complex.log u₀ := by rw [c₁]; field_simp [two_pi_I_ne]
  rw [this, exp_log u₀_ne]
lemma lam_ne : lam ≠ 0 := by
  rw [lam]; exact div_ne_zero (by norm_num) (mul_ne_zero (exp_ne_zero _) one_add_u₀_ne)
lemma exp_split (z : ℂ) : cexp z = (Real.exp z.re : ℂ) * cexp (z.im * I) := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.exp_add, ← Complex.ofReal_exp]
lemma lam_exp_c₁ : lam * cexp c₁ = -(Real.exp c₁.re : ℂ) / (1 + u₀) := by
  rw [eq_div_iff one_add_u₀_ne, exp_split c₁, lam]
  field_simp [exp_ne_zero, one_add_u₀_ne]

lemma exp_βe (z : ℂ) : cexp (βe * z) = cexp z * cexp (2 * Real.pi * I * z) := by
  rw [← Complex.exp_add]; congr 1; rw [βe]; ring

lemma es_eq (z : ℂ) : es bE aE z = lam * cexp z * (1 + cexp (2 * Real.pi * I * z)) := by
  simp only [es, Fin.sum_univ_two, bE, aE, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, exp_βe]
  ring

lemma deriv_eq (z : ℂ) : deriv (es bE aE) z = lam * cexp z * (1 + βe * cexp (2 * Real.pi * I * z)) := by
  rw [deriv_es]
  simp only [es, Fin.sum_univ_two, bE, aE, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, exp_βe]
  ring

lemma aE_zero : aE 0 = lam := rfl
lemma aE_one : aE 1 = lam := rfl
lemma bE_zero : bE 0 = 1 := rfl
lemma bE_one : bE 1 = βe := rfl
lemma tr_apply (b c : Fin 2 → ℂ) (z : ℂ) (j : Fin 2) : tr b c z j = c j * cexp (b j * z) := rfl

lemma tr_norm_le (z : ℂ) : ‖tr bE aE z‖ ≤ ‖lam‖ * ‖cexp z‖ * (1 + ‖cexp (2 * Real.pi * I * z)‖) := by
  have h0 : 0 ≤ ‖lam‖ * ‖cexp z‖ := by positivity
  have hu := norm_nonneg (cexp (2 * Real.pi * I * z))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [tr_apply, aE_zero, bE_zero, one_mul, norm_mul]; nlinarith
  · rw [tr_apply, aE_one, bE_one, exp_βe, norm_mul, norm_mul, ← mul_assoc]; nlinarith

lemma tr_norm_le_of {F : ℂ} (h1 : F.re ≤ 0) (h2 : (βe * F).re ≤ 0) : ‖tr bE aE F‖ ≤ ‖lam‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [tr_apply, aE_zero, bE_zero, one_mul, norm_mul, Complex.norm_exp]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr h1)
  · rw [tr_apply, aE_one, bE_one, norm_mul, Complex.norm_exp]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr h2)

lemma norm_βe_le : ‖βe‖ ≤ 73 / 10 := by
  have h := norm_add_le (1 : ℂ) (2 * Real.pi * I)
  have h2 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [norm_one, h2] at h
  have := Real.pi_lt_d2
  rw [βe]; linarith

/-- Hypothesis (H′) of Theorem D for the example, with `m = 1/16` and `M = |λ|`. -/
lemma hyp (w : ℂ) (hw : ‖deriv (es bE aE) w‖ < 1 / 16 * ‖tr bE aE w‖) :
    ‖tr bE aE (es bE aE w)‖ ≤ ‖lam‖ := by
  set E := cexp w with hE
  set u := cexp (2 * Real.pi * I * w) with hu
  have hlE : 0 < ‖lam‖ * ‖E‖ := mul_pos (norm_pos_iff.mpr lam_ne) (norm_pos_iff.mpr (exp_ne_zero _))
  have hu0 := norm_nonneg u
  have h1 : ‖1 + βe * u‖ < 1 / 16 * (1 + ‖u‖) := by
    have h2 := hw.trans_le (mul_le_mul_of_nonneg_left (tr_norm_le w) (by norm_num))
    rw [deriv_eq, norm_mul, norm_mul] at h2
    have h3 : ‖lam‖ * ‖E‖ * ‖1 + βe * u‖ < ‖lam‖ * ‖E‖ * (1 / 16 * (1 + ‖u‖)) := by linarith
    exact lt_of_mul_lt_mul_left h3 hlE.le
  have hβu : 6 * ‖u‖ - 1 ≤ ‖1 + βe * u‖ := by
    have h4 := norm_sub_norm_le (βe * u) (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one, add_comm, norm_mul] at h4
    nlinarith [norm_βe]
  have hu1 : ‖u‖ ≤ 1 := by nlinarith
  set η := βe * u + 1 with hη
  have hη8 : ‖η‖ < 1 / 8 := by
    have : ‖η‖ = ‖1 + βe * u‖ := by rw [hη, add_comm]
    rw [this]; linarith
  have huη : u = u₀ * (1 - η) := by rw [hη]; linear_combination u * βe_u₀
  set δ := w - c₁ with hδ
  have hδexp : cexp (2 * Real.pi * I * δ) = 1 - η := by
    have h5 : u = u₀ * cexp (2 * Real.pi * I * δ) := by
      rw [hu, ← exp_c₁, ← Complex.exp_add, hδ]; congr 1; ring
    have h6 : u₀ * cexp (2 * Real.pi * I * δ) = u₀ * (1 - η) := h5.symm.trans huη
    exact mul_left_cancel₀ u₀_ne h6
  -- the imaginary part of `δ` is small
  have him : |δ.im| ≤ 1 / 42 := by
    have h7 : ‖cexp (2 * Real.pi * I * δ)‖ = Real.exp (-(2 * Real.pi * δ.im)) := by
      rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
    have h8 : ‖(1 : ℂ) - η‖ ≤ 9 / 8 := by
      have := norm_sub_le (1 : ℂ) η; rw [norm_one] at this; linarith
    have h9 : 7 / 8 ≤ ‖(1 : ℂ) - η‖ := by
      have := norm_sub_norm_le (1 : ℂ) η; rw [norm_one] at this; linarith
    rw [hδexp] at h7
    set s := 2 * Real.pi * δ.im with hs
    have hs1 : -s ≤ 1 / 8 := by
      have := Real.add_one_le_exp (-s); linarith
    have hs2 : s ≤ 1 / 7 := by
      have h10 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
      have h11 := Real.add_one_le_exp s
      have h12 : Real.exp s ≤ 8 / 7 := by
        rw [h7] at h9
        have h13 := Real.exp_pos s
        nlinarith
      linarith
    have hpi := Real.pi_gt_three
    rw [abs_le]
    constructor
    · have : -(1 / 8) ≤ 2 * Real.pi * δ.im := by linarith
      nlinarith
    · nlinarith
  -- the image
  set q' : ℂ := (1 + u) / (1 + u₀) with hq'
  set ζ : ℂ := cexp (δ.im * I) * q' with hζ
  have hF : es bE aE w = -((Real.exp (c₁.re + δ.re) : ℝ) : ℂ) * ζ := by
    have hw' : w = c₁ + δ := by rw [hδ]; ring
    rw [es_eq, ← hu, hw', Complex.exp_add, exp_split δ, hζ, hq', Real.exp_add, Complex.ofReal_mul]
    calc lam * (cexp c₁ * (↑(Real.exp δ.re) * cexp (↑δ.im * I))) * (1 + u)
        = (lam * cexp c₁) * (↑(Real.exp δ.re) * cexp (↑δ.im * I)) * (1 + u) := by ring
      _ = _ := by rw [lam_exp_c₁]; ring
  have hq1 : ‖q' - 1‖ ≤ 1 / 40 := by
    have h15 : q' - 1 = -(u₀ * η) / (1 + u₀) := by
      rw [hq', huη]; field_simp [one_add_u₀_ne]; ring
    rw [h15, norm_div, norm_neg, norm_mul, div_le_iff₀ (by linarith [norm_one_add_u₀])]
    have := norm_u₀
    nlinarith [norm_one_add_u₀, norm_nonneg u₀, norm_nonneg η]
  have he1 : ‖cexp (δ.im * I) - 1‖ ≤ 1 / 21 := by
    have h16 : ‖(δ.im : ℂ) * I‖ = |δ.im| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h17 := Complex.norm_exp_sub_one_le (x := (δ.im : ℂ) * I) (by rw [h16]; linarith)
    rw [h16] at h17; linarith
  have hζ1 : ‖ζ - 1‖ ≤ 3 / 40 := by
    have h18 : ζ - 1 = (cexp (δ.im * I) - 1) * q' + (q' - 1) := by rw [hζ]; ring
    have h19 : ‖q'‖ ≤ 41 / 40 := by
      have := norm_add_le (q' - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
    rw [h18]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have : ‖cexp (δ.im * I) - 1‖ * ‖q'‖ ≤ 1 / 21 * (41 / 40) :=
      mul_le_mul he1 h19 (norm_nonneg _) (by norm_num)
    linarith
  have ht : 0 ≤ Real.exp (c₁.re + δ.re) := (Real.exp_pos _).le
  refine tr_norm_le_of ?_ ?_
  · rw [hF, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, neg_nonpos]
    have : 0 ≤ ζ.re := by
      have h20 := Complex.abs_re_le_norm (ζ - 1)
      rw [Complex.sub_re, Complex.one_re] at h20
      have := (abs_le.mp (h20.trans hζ1)).1; linarith
    positivity
  · have h24 : βe * (-((Real.exp (c₁.re + δ.re) : ℝ) : ℂ) * ζ) =
        -(((Real.exp (c₁.re + δ.re) : ℝ) : ℂ) * (ζ * βe)) := by ring
    rw [hF, h24, Complex.neg_re, Complex.re_ofReal_mul, neg_nonpos]
    have : 0 ≤ (ζ * βe).re := by
      have h21 : ζ * βe = βe + (ζ - 1) * βe := by ring
      have h22 := Complex.abs_re_le_norm ((ζ - 1) * βe)
      rw [norm_mul] at h22
      have h23 : ‖ζ - 1‖ * ‖βe‖ ≤ 3 / 40 * (73 / 10) :=
        mul_le_mul hζ1 norm_βe_le (norm_nonneg _) (by norm_num)
      rw [h21, Complex.add_re, βe_re]
      have := (abs_le.mp (h22.trans h23)).1; linarith
    positivity

/-- The critical values `f(c₁ + k) = -e^{Re c₁ + k}` are unbounded, so `f` is not in class `B`. -/
lemma critical (k : ℕ) : deriv (es bE aE) (c₁ + k) = 0 ∧
    es bE aE (c₁ + k) = -((Real.exp (c₁.re + k) : ℝ) : ℂ) := by
  have hk : cexp (2 * Real.pi * I * (c₁ + k)) = u₀ := by
    rw [show 2 * Real.pi * I * (c₁ + k) = 2 * Real.pi * I * c₁ + k * (2 * Real.pi * I) by ring,
      Complex.exp_add, exp_c₁, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  constructor
  · rw [deriv_eq, hk, βe_u₀]; ring
  · rw [es_eq, hk, Complex.exp_add, ← mul_assoc, lam_exp_c₁, Real.exp_add, Complex.ofReal_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_exp]
    field_simp [one_add_u₀_ne]

/-- **The example.** `f(z) = λ (e^z + e^{(1 + 2πi) z})`, with `λ` chosen so that the critical values lie on
the negative real axis: the critical values are unbounded and the escaping set is a null set. -/
theorem example_critical :
    (∀ k : ℕ, deriv (es bE aE) (c₁ + k) = 0 ∧ es bE aE (c₁ + k) = -((Real.exp (c₁.re + k) : ℝ) : ℂ)) ∧
    volume {z | Tendsto (fun n => ‖(es bE aE)^[n] z‖) atTop atTop} = 0 := by
  refine ⟨critical, ?_⟩
  have hb : Function.Injective bE := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h one_ne_βe
    · exact absurd h.symm one_ne_βe
    · rfl
  have hβ : ∀ j, (1 : ℝ) ≤ (bE j).re := Fin.forall_fin_two.mpr
    ⟨by rw [bE_zero, Complex.one_re], by rw [bE_one, βe_re]⟩
  have hc : aE ≠ 0 := fun h => lam_ne (by have := congrFun h 0; rwa [aE_zero] at this)
  exact escaping_null_of_small_deriv hb one_pos hβ (by norm_num) hc ⟨1 / 16, ‖lam‖, 0, by norm_num, fun w _ hw => hyp w hw⟩

end ExpSum.CritEx
