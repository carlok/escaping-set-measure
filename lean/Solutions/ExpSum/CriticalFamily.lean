import Mathlib
import Solutions.ExpSum.CriticalExample

/-! The example of `CriticalExample.lean` for an open sector of multipliers: `μ λ₀ (e^z + e^{(1+2πi)z})`
with `Re μ > 0` and `Re((1+2πi)μ) > 0`. The critical values `-μ e^{Re c + k}` are unbounded, and the
escaping set is a null set. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace ExpSum.CritEx

/-- Near points where `|f'|` is small compared with `Λ`, `f` is a negative multiple of a number
close to `1`. -/
lemma near {m : ℝ} (hm0 : 0 < m) (hm : m ≤ 1 / 16) (w : ℂ)
    (hw : ‖deriv (es bE aE) w‖ < m * ‖tr bE aE w‖) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ ζ : ℂ, es bE aE w = -(t : ℂ) * ζ ∧ ‖ζ - 1‖ ≤ 3 * m := by
  set E := cexp w with hE
  set u := cexp (2 * Real.pi * I * w) with hu
  have hlE : 0 < ‖lam‖ * ‖E‖ := mul_pos (norm_pos_iff.mpr lam_ne) (norm_pos_iff.mpr (exp_ne_zero _))
  have hu0 := norm_nonneg u
  have h1 : ‖1 + βe * u‖ < m * (1 + ‖u‖) := by
    have h2 := hw.trans_le (mul_le_mul_of_nonneg_left (tr_norm_le w) hm0.le)
    rw [deriv_eq, norm_mul, norm_mul] at h2
    have h3 : ‖lam‖ * ‖E‖ * ‖1 + βe * u‖ < ‖lam‖ * ‖E‖ * (m * (1 + ‖u‖)) := by linarith
    exact lt_of_mul_lt_mul_left h3 hlE.le
  have hβu : 6 * ‖u‖ - 1 ≤ ‖1 + βe * u‖ := by
    have h4 := norm_sub_norm_le (βe * u) (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one, add_comm, norm_mul] at h4
    nlinarith [norm_βe]
  have hmu : m * (1 + ‖u‖) ≤ 1 / 16 * (1 + ‖u‖) := mul_le_mul_of_nonneg_right hm (by positivity)
  have hu1 : ‖u‖ ≤ 1 := by linarith
  set η := βe * u + 1 with hη
  have hη2 : ‖η‖ < 2 * m := by
    have : ‖η‖ = ‖1 + βe * u‖ := by rw [hη, add_comm]
    have h5 : m * ‖u‖ ≤ m := mul_le_of_le_one_right hm0.le hu1
    rw [this]; linarith
  have huη : u = u₀ * (1 - η) := by rw [hη]; linear_combination u * βe_u₀
  set δ := w - c₁ with hδ
  have hδexp : cexp (2 * Real.pi * I * δ) = 1 - η := by
    have h5 : u = u₀ * cexp (2 * Real.pi * I * δ) := by
      rw [hu, ← exp_c₁, ← Complex.exp_add, hδ]; congr 1; ring
    exact mul_left_cancel₀ u₀_ne (h5.symm.trans huη)
  have him : |δ.im| ≤ m / 2 := by
    have h7 : ‖cexp (2 * Real.pi * I * δ)‖ = Real.exp (-(2 * Real.pi * δ.im)) := by
      rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
    have h8 : ‖(1 : ℂ) - η‖ ≤ 1 + 2 * m := by
      have := norm_sub_le (1 : ℂ) η; rw [norm_one] at this; linarith
    have h9 : 1 - 2 * m ≤ ‖(1 : ℂ) - η‖ := by
      have := norm_sub_norm_le (1 : ℂ) η; rw [norm_one] at this; linarith
    rw [hδexp] at h7
    set s := 2 * Real.pi * δ.im with hs
    have hs1 : -s ≤ 2 * m := by
      have := Real.add_one_le_exp (-s); linarith
    have hs2 : s ≤ 3 * m := by
      rw [h7] at h9
      have h10 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
      have hA : Real.exp s * (1 - 2 * m) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h9 (Real.exp_pos s).le; linarith
      have hB : (s + 1) * (1 - 2 * m) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Real.add_one_le_exp s) (by linarith)).trans hA
      nlinarith
    have hpi := Real.pi_gt_three
    rw [abs_le]
    constructor
    · have : -(2 * m) ≤ 2 * Real.pi * δ.im := by linarith
      nlinarith
    · nlinarith
  set q' : ℂ := (1 + u) / (1 + u₀) with hq'
  set ζ : ℂ := cexp (δ.im * I) * q' with hζ
  have hF : es bE aE w = -((Real.exp (c₁.re + δ.re) : ℝ) : ℂ) * ζ := by
    have hw' : w = c₁ + δ := by rw [hδ]; ring
    rw [es_eq, ← hu, hw', Complex.exp_add, exp_split δ, hζ, hq', Real.exp_add, Complex.ofReal_mul]
    calc lam * (cexp c₁ * (↑(Real.exp δ.re) * cexp (↑δ.im * I))) * (1 + u)
        = (lam * cexp c₁) * (↑(Real.exp δ.re) * cexp (↑δ.im * I)) * (1 + u) := by ring
      _ = _ := by rw [lam_exp_c₁]; ring
  have hq1 : ‖q' - 1‖ ≤ 2 * m / 5 := by
    have h15 : q' - 1 = -(u₀ * η) / (1 + u₀) := by
      rw [hq', huη]; field_simp [one_add_u₀_ne]; ring
    rw [h15, norm_div, norm_neg, norm_mul, div_le_iff₀ (by linarith [norm_one_add_u₀])]
    have := norm_u₀
    nlinarith [norm_one_add_u₀, norm_nonneg u₀, norm_nonneg η]
  have he1 : ‖cexp (δ.im * I) - 1‖ ≤ m := by
    have h16 : ‖(δ.im : ℂ) * I‖ = |δ.im| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h17 := Complex.norm_exp_sub_one_le (x := (δ.im : ℂ) * I) (by rw [h16]; linarith)
    rw [h16] at h17; linarith
  refine ⟨Real.exp (c₁.re + δ.re), (Real.exp_pos _).le, ζ, hF, ?_⟩
  have h18 : ζ - 1 = (cexp (δ.im * I) - 1) * q' + (q' - 1) := by rw [hζ]; ring
  have h19 : ‖q'‖ ≤ 1 + 2 * m / 5 := by
    have := norm_add_le (q' - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
  rw [h18]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have : ‖cexp (δ.im * I) - 1‖ * ‖q'‖ ≤ m * (1 + 2 * m / 5) :=
    mul_le_mul he1 h19 (norm_nonneg _) hm0.le
  nlinarith

/-- The coefficients `μ λ₀, μ λ₀`. -/
noncomputable def aM (μ : ℂ) : Fin 2 → ℂ := fun j => μ * aE j

lemma es_scale (μ z : ℂ) : es bE (aM μ) z = μ * es bE aE z := by
  simp only [es, aM, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma deriv_scale (μ z : ℂ) : deriv (es bE (aM μ)) z = μ * deriv (es bE aE) z := by
  rw [deriv_es, deriv_es]
  simp only [es, aM, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma tr_scale (μ z : ℂ) : ‖tr bE (aM μ) z‖ = ‖μ‖ * ‖tr bE aE z‖ := by
  have : tr bE (aM μ) z = μ • tr bE aE z := by
    funext j; simp only [tr, aM, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, norm_smul]

/-- Hypothesis (H′) for `μ λ₀ (e^z + e^{(1+2πi)z})`. -/
lemma hyp_mu {μ : ℂ} (hμ1 : 0 < μ.re) (hμ2 : 0 < (βe * μ).re) :
    ∃ m > 0, ∀ w, ‖deriv (es bE (aM μ)) w‖ < m * ‖tr bE (aM μ) w‖ →
      ‖tr bE (aM μ) (es bE (aM μ) w)‖ ≤ ‖μ‖ * ‖lam‖ := by
  have hμ0 : 0 < ‖μ‖ := norm_pos_iff.mpr fun h => by rw [h, Complex.zero_re] at hμ1; exact lt_irrefl _ hμ1
  set m : ℝ := min (1 / 16) (min (μ.re / (3 * ‖μ‖)) ((βe * μ).re / (22 * ‖μ‖))) with hm
  have hm0 : 0 < m := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hm16 : m ≤ 1 / 16 := min_le_left _ _
  have hm1' : m ≤ μ.re / (3 * ‖μ‖) := (min_le_right _ _).trans (min_le_left _ _)
  have hm2' : m ≤ (βe * μ).re / (22 * ‖μ‖) := (min_le_right _ _).trans (min_le_right _ _)
  have hm1 : 3 * m * ‖μ‖ ≤ μ.re := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 3 * ‖μ‖)).mp hm1'
    linarith
  have hm2 : 22 * m * ‖μ‖ ≤ (βe * μ).re := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 22 * ‖μ‖)).mp hm2'
    linarith
  refine ⟨m, hm0, fun w hw => ?_⟩
  rw [deriv_scale, tr_scale, norm_mul] at hw
  have hw' : ‖deriv (es bE aE) w‖ < m * ‖tr bE aE w‖ := by
    have : ‖μ‖ * ‖deriv (es bE aE) w‖ < ‖μ‖ * (m * ‖tr bE aE w‖) := by linarith
    exact lt_of_mul_lt_mul_left this hμ0.le
  obtain ⟨t, ht, ζ, hF, hζ⟩ := near hm0 hm16 w hw'
  rw [tr_scale, es_scale, hF]
  refine mul_le_mul_of_nonneg_left (tr_norm_le_of ?_ ?_) hμ0.le
  · have h1 : μ * (-(t : ℂ) * ζ) = -((t : ℂ) * (μ * ζ)) := by ring
    rw [h1, Complex.neg_re, Complex.re_ofReal_mul, neg_nonpos]
    have : 0 ≤ (μ * ζ).re := by
      have h2 : μ * ζ = μ + μ * (ζ - 1) := by ring
      have h3 := Complex.abs_re_le_norm (μ * (ζ - 1))
      rw [norm_mul] at h3
      have h4 : ‖μ‖ * ‖ζ - 1‖ ≤ ‖μ‖ * (3 * m) := mul_le_mul_of_nonneg_left hζ hμ0.le
      rw [h2, Complex.add_re]
      have := (abs_le.mp (h3.trans h4)).1; nlinarith
    positivity
  · have h1 : βe * (μ * (-(t : ℂ) * ζ)) = -((t : ℂ) * (βe * μ + βe * μ * (ζ - 1))) := by ring
    rw [h1, Complex.neg_re, Complex.re_ofReal_mul, neg_nonpos]
    have : 0 ≤ (βe * μ + βe * μ * (ζ - 1)).re := by
      have h3 := Complex.abs_re_le_norm (βe * μ * (ζ - 1))
      rw [norm_mul, norm_mul] at h3
      have h4 : ‖βe‖ * ‖μ‖ * ‖ζ - 1‖ ≤ 73 / 10 * ‖μ‖ * (3 * m) :=
        mul_le_mul (mul_le_mul_of_nonneg_right norm_βe_le hμ0.le) hζ (norm_nonneg _) (by positivity)
      rw [Complex.add_re]
      have := (abs_le.mp (h3.trans h4)).1; nlinarith
    positivity

/-- **The family.** For every `μ` with `Re μ > 0` and `Re((1+2πi)μ) > 0`, the function
`μ λ₀ (e^z + e^{(1+2πi)z})` has the unbounded critical values `-μ e^{Re c + k}` and a null escaping set. -/
theorem family_critical {μ : ℂ} (hμ1 : 0 < μ.re) (hμ2 : 0 < (βe * μ).re) :
    (∀ k : ℕ, deriv (es bE (aM μ)) (c₁ + k) = 0 ∧
      es bE (aM μ) (c₁ + k) = -(μ * ((Real.exp (c₁.re + k) : ℝ) : ℂ))) ∧
    volume {z | Tendsto (fun n => ‖(es bE (aM μ))^[n] z‖) atTop atTop} = 0 := by
  refine ⟨fun k => ⟨by rw [deriv_scale, (critical k).1, mul_zero], by rw [es_scale, (critical k).2]; ring⟩, ?_⟩
  have hb : Function.Injective bE := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h one_ne_βe
    · exact absurd h.symm one_ne_βe
    · rfl
  have hβ : ∀ j, (1 : ℝ) ≤ (bE j).re := Fin.forall_fin_two.mpr
    ⟨by rw [bE_zero, Complex.one_re], by rw [bE_one, βe_re]⟩
  have hμ0 : μ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hμ1; exact lt_irrefl _ hμ1
  have hc : aM μ ≠ 0 := fun h => mul_ne_zero hμ0 lam_ne (by have := congrFun h 0; rwa [aM, aE_zero] at this)
  obtain ⟨m, hm0, H⟩ := hyp_mu hμ1 hμ2
  exact escaping_null_of_small_deriv hb one_pos hβ (by norm_num) hc ⟨m, ‖μ‖ * ‖lam‖, 0, hm0, fun w _ hw => H w hw⟩

end ExpSum.CritEx
