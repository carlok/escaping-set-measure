import Mathlib
import Solutions.Zorich.Final

/-! Corollary 1.1 of the paper: if `a` is large, then almost every point is attracted by a fixed point of
`F - (0, a)`, where `F` is a Zorich map. -/

open MeasureTheory Set Real Filter
open scoped ENNReal Topology NNReal

namespace ZorichMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma abs_exp_sub_exp_le {T t t' : ℝ} (h : t ≤ T) (h' : t' ≤ T) : |rexp t - rexp t'| ≤ rexp T * |t - t'| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (s := Iic T) (C := rexp T) (x := t') (y := t)
    (fun x _ => Real.differentiableAt_exp)
    (fun x hx => by rw [Real.deriv_exp, Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_le_exp.mpr hx)
    (convex_Iic T) h' h
  simpa only [Real.norm_eq_abs] using this

namespace IsZorichMap
variable {ρ : ℝ} {h : (ι → ℝ) → (ι → ℝ) × ℝ} {F : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ} (hF : IsZorichMap ρ h F)
include hF

lemma norm_F_le (z : (ι → ℝ) × ℝ) : ‖F z‖ ≤ rexp z.2 := by
  have h1 := hF.N_F z.1 z.2
  rw [Prod.mk.eta] at h1
  exact (norm_le_N _).trans h1.le

/-- `F` is a contraction on the part of the beam over the cube which lies below a certain height. -/
lemma lipschitz_low : ∃ L : ℝ, 0 ≤ L ∧ ∀ T : ℝ, ∀ z w : (ι → ℝ) × ℝ, z.1 ∈ cubeQ ι ρ → w.1 ∈ cubeQ ι ρ → z.2 ≤ T →
    w.2 ≤ T → ‖F z - F w‖ ≤ rexp T * (1 + L) * ‖z - w‖ := by
  obtain ⟨L, hL⟩ := hF.upper
  refine ⟨|L|, abs_nonneg _, fun T z w hz hw hzT hwT => ?_⟩
  have e1 : F z = rexp z.2 • h z.1 := hF.beam z.1 hz z.2
  have e2 : F w = rexp w.2 • h w.1 := hF.beam w.1 hw w.2
  have e3 : F z - F w = (rexp z.2 - rexp w.2) • h z.1 + rexp w.2 • (h z.1 - h w.1) := by
    rw [e1, e2, sub_smul, smul_sub]; abel
  have h1 : ‖h z.1‖ ≤ 1 := (norm_le_N _).trans (hF.N_h hz).le
  have h2 : ‖z.1 - w.1‖ ≤ ‖z - w‖ := norm_fst_le (z - w)
  have h3 : |z.2 - w.2| ≤ ‖z - w‖ := norm_snd_le (z - w)
  have h4 : ‖h z.1 - h w.1‖ ≤ |L| * ‖z - w‖ :=
    (hL _ hz _ hw).trans (mul_le_mul (le_abs_self L) h2 (norm_nonneg _) (abs_nonneg _))
  rw [e3]
  calc _ ≤ |rexp z.2 - rexp w.2| * ‖h z.1‖ + rexp w.2 * ‖h z.1 - h w.1‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    _ ≤ (rexp T * ‖z - w‖) * 1 + rexp T * (|L| * ‖z - w‖) := by
        refine add_le_add (mul_le_mul ?_ h1 (norm_nonneg _) (by positivity)) ?_
        · exact (abs_exp_sub_exp_le hzT hwT).trans (by gcongr)
        · exact mul_le_mul (Real.exp_le_exp.mpr hwT) h4 (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- **Corollary 1.1.** Let `F` be a Zorich map. If `a` is large, then `F - (0, a)` has an attracting fixed point `ξ`,
and almost every orbit converges to `ξ`. -/
theorem ae_attracted [Nonempty ι] :
    ∃ a₀ : ℝ, ∀ a ≥ a₀, ∃ ξ : (ι → ℝ) × ℝ, F ξ - (0, a) = ξ ∧
      (∀ᶠ z in 𝓝 ξ, Tendsto (fun n => (fun w => F w - (0, a))^[n] z) atTop (𝓝 ξ)) ∧
      ∀ᵐ z : (ι → ℝ) × ℝ, Tendsto (fun n => (fun w => F w - (0, a))^[n] z) atTop (𝓝 ξ) := by
  have hρ := hF.ρ_pos
  obtain ⟨c₀, hc₀⟩ := hF.exists_null_high (ContinuousLinearEquiv.refl ℝ ((ι → ℝ) × ℝ))
  obtain ⟨L, hL0, hL⟩ := hF.lipschitz_low
  set m : ℝ := Real.log ρ with hm
  have hem : rexp m = ρ := Real.exp_log hρ
  set k : ℝ := Real.log (1 / (2 * (1 + L))) with hk
  refine ⟨max (c₀ - m + 1) (max (ρ - m + 1) (ρ - k)), fun a ha => ?_⟩
  have ha1 : c₀ - m + 1 ≤ a := (le_max_left _ _).trans ha
  have ha2 : ρ - m + 1 ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have ha3 : ρ - k ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  set f : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ := fun w => F w - (0, a) with hf
  set p : (ι → ℝ) × ℝ := (0, -a) with hp
  set B : Set ((ι → ℝ) × ℝ) := Metric.closedBall p ρ with hB
  have hfp : ∀ z, f z - p = F z := fun z => by simp [hf, hp, Prod.ext_iff]
  -- the half-space below `m` is mapped into the ball `B`
  have hlow : ∀ z : (ι → ℝ) × ℝ, z.2 ≤ m → f z ∈ B := fun z hz => by
    rw [hB, mem_closedBall_iff_norm, hfp]
    exact (hF.norm_F_le z).trans ((Real.exp_le_exp.mpr hz).trans hem.le)
  have hB1 : ∀ z ∈ B, z.1 ∈ cubeQ ι ρ ∧ z.2 ≤ -a + ρ := fun z hz => by
    rw [hB, mem_closedBall_iff_norm] at hz
    have h1 : ‖z.1‖ ≤ ρ := by have := (norm_fst_le (z - p)).trans hz; simpa [hp] using this
    have h2 : |z.2 - -a| ≤ ρ := (norm_snd_le (z - p)).trans hz
    exact ⟨fun i => (norm_le_pi_norm z.1 i).trans h1, by have := (abs_le.mp h2).2; linarith⟩
  have hBB : MapsTo f B B := fun z hz => hlow z ((hB1 z hz).2.trans (by linarith))
  have hcon : ∀ z ∈ B, ∀ w ∈ B, ‖f z - f w‖ ≤ 1 / 2 * ‖z - w‖ := fun z hz w hw => by
    have h1 : f z - f w = F z - F w := by simp [hf]
    have h2 := hL (-a + ρ) z w (hB1 z hz).1 (hB1 w hw).1 (hB1 z hz).2 (hB1 w hw).2
    have h3 : rexp (-a + ρ) * (1 + L) ≤ 1 / 2 := by
      have h4 : rexp (-a + ρ) ≤ 1 / (2 * (1 + L)) := by
        rw [← Real.exp_log (show 0 < 1 / (2 * (1 + L)) by positivity)]
        exact Real.exp_le_exp.mpr (by linarith)
      calc _ ≤ 1 / (2 * (1 + L)) * (1 + L) := by gcongr
        _ = 1 / 2 := by field_simp
    rw [h1]; exact h2.trans (by gcongr)
  have hcw : ContractingWith (1 / 2) (hBB.restrict f B B) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    have := hcon z z.2 w w.2
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using this
  obtain ⟨ξ, hξB, hξ, -, -⟩ := ContractingWith.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) hBB hcw
    (x := p) (by rw [hB]; exact Metric.mem_closedBall_self hρ.le) (edist_ne_top _ _)
  have hconvB : ∀ z ∈ B, Tendsto (fun n => f^[n] z) atTop (𝓝 ξ) := fun z hz => by
    have h1 : ∀ n, f^[n] z ∈ B ∧ ‖f^[n] z - ξ‖ ≤ (1 / 2) ^ n * ‖z - ξ‖ := fun n => by
      induction n with
      | zero => exact ⟨hz, by simp⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨hBB ih.1, ?_⟩
        have h2 := hcon _ ih.1 ξ hξB
        rw [hξ] at h2
        calc _ ≤ _ := h2
          _ ≤ 1 / 2 * ((1 / 2) ^ n * ‖z - ξ‖) := by gcongr; exact ih.2
          _ = _ := by ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (h1 n).2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖z - ξ‖
  have hconv : ∀ z : (ι → ℝ) × ℝ, z.2 ≤ m → Tendsto (fun n => f^[n] z) atTop (𝓝 ξ) := fun z hz => by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [Function.iterate_succ_apply] using hconvB _ (hlow z hz)
  refine ⟨ξ, hξ, ?_, ?_⟩
  · have h1 : ξ.2 < m := by have := (hB1 ξ hξB).2; linarith
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h1] with z hz
    exact hconv z (le_of_lt hz)
  · have hfe : (fun w => (ContinuousLinearEquiv.refl ℝ ((ι → ℝ) × ℝ)) (F w) + p) = f := by
      funext w; simp [hf, hp, sub_eq_add_neg]
    have h1 := hF.ae_low (ContinuousLinearEquiv.refl ℝ ((ι → ℝ) × ℝ)) p (M := m) (hc₀ p m (by simp only [hp]; linarith))
    rw [hfe] at h1
    filter_upwards [h1] with z hz
    obtain ⟨j, hj⟩ := hz 0
    rw [← tendsto_add_atTop_iff_nat (j + 0)]
    simpa only [Function.iterate_add_apply] using hconv _ hj.le

end IsZorichMap

end ZorichMap
