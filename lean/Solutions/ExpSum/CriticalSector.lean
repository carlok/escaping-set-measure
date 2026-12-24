import Mathlib
import Definitions.Def_ExpSum
import Solutions.ExpSum.TheoremD

/-! Critical values in a closed subsector of the null sector. If every critical point `c` with large
`Λ(c)` has `|f(c)| ≥ κ Λ(c)` and `Re (b_j f(c)) ≤ -δ |f(c)|` for all `j`, then (H′) holds, and the
escaping set is a null set. The critical points near a point where `|f'|` is small are found with the
quantitative open mapping theorem, uniformly over the compact set of normalised coefficients. -/

open Complex Set Metric MeasureTheory Filter Bornology
open scoped ENNReal Topology

namespace ExpSum

variable {q : ℕ}

lemma es_zero_coeff (b d : Fin q → ℂ) : es b d 0 = ∑ j, d j := by simp [es]

/-- A nonzero exponential sum does not vanish near `0`. -/
lemma not_eventually_zero {b : Fin q → ℂ} (hb : Function.Injective b) {d : Fin q → ℂ} (hd : d ≠ 0) :
    ¬ (es b d =ᶠ[𝓝 (0 : ℂ)] fun _ => 0) := by
  intro h
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; exact hd (funext fun j => j.elim0)
  have hit : ∀ m : ℕ, es b (fun j => b j ^ m * d j) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      have h1 := ih.deriv
      rw [deriv_es] at h1
      have heq : (fun j => b j ^ (m + 1) * d j) = fun j => b j * (b j ^ m * d j) :=
        funext fun j => by ring
      rw [heq]
      refine h1.trans (Eventually.of_forall fun ζ => ?_)
      simp
  obtain ⟨κ, hκ, H⟩ := exists_tc_lower hb hq
  obtain ⟨m, _, hm⟩ := H d
  have h0 : ∑ j, b j ^ m * d j = 0 := by
    have := (hit m).self_of_nhds
    rwa [es_zero_coeff] at this
  have h1 : tc b d m = 0 := by
    simp only [tc]
    have : ∑ j, d j * (b j ^ m / (m.factorial : ℂ)) = (∑ j, b j ^ m * d j) / (m.factorial : ℂ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, h0, zero_div]
  rw [h1, norm_zero] at hm
  exact hd (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hm hκ) (norm_nonneg _)))

/-- A lower bound on a small circle. -/
lemma circle_bound {b : Fin q → ℂ} (hb : Function.Injective b) {d : Fin q → ℂ} (hd : d ≠ 0) {r : ℝ}
    (hr : 0 < r) : ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ∃ ε > 0, ∀ ζ ∈ sphere (0 : ℂ) r', ε ≤ ‖es b d ζ‖ := by
  have han : AnalyticAt ℂ (es b d) 0 := (differentiable_es b d).analyticAt 0
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd h (not_eventually_zero hb hd)
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  set r' := min r (ρ / 2) with hr'
  have hr'0 : 0 < r' := lt_min hr (half_pos hρ)
  have hne : (sphere (0 : ℂ) r').Nonempty := ⟨r', by simp [abs_of_pos hr'0]⟩
  obtain ⟨ζ₀, hζ₀, hmin⟩ := (isCompact_sphere (0 : ℂ) r').exists_isMinOn hne
    (continuous_norm.comp (continuous_es b d)).continuousOn
  refine ⟨r', hr'0, min_le_left _ _, ‖es b d ζ₀‖, ?_, fun ζ hζ => hmin hζ⟩
  have h1 : ‖ζ₀‖ = r' := by simpa using hζ₀
  refine norm_pos_iff.mpr (hρs ?_ ?_)
  · rw [dist_zero_right, h1]; linarith [min_le_right r (ρ / 2)]
  · intro h0; rw [h0, norm_zero] at h1; linarith

lemma es_sub_le (b d d' : Fin q → ℂ) {ζ : ℂ} {r : ℝ} (hζ : ‖ζ‖ ≤ r) :
    ‖es b d ζ - es b d' ζ‖ ≤ q * ‖d - d'‖ * Real.exp (bs b * r) := by
  have h1 : es b d ζ - es b d' ζ = es b (d - d') ζ := by
    simp only [es, ← Finset.sum_sub_distrib, Pi.sub_apply, sub_mul]
  rw [h1]
  refine (norm_es_le b (d - d') ζ).trans ?_
  have h2 : Real.exp (bs b * ‖ζ‖) ≤ Real.exp (bs b * r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hζ (bs_nonneg b))
  have h3 := (norm_tr_le b (d - d') ζ).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  calc (q : ℝ) * ‖tr b (d - d') ζ‖ ≤ q * (‖d - d'‖ * Real.exp (bs b * r)) := by gcongr
    _ = _ := by ring

/-- A zero from the quantitative open mapping theorem. -/
lemma exists_zero_near {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hsph : ∀ ζ ∈ sphere (0 : ℂ) r, ε ≤ ‖g ζ - g 0‖) (h0 : ‖g 0‖ < ε / 2) :
    ∃ ζ, ‖ζ‖ ≤ r ∧ g ζ = 0 := by
  have hfreq : ∃ᶠ z in 𝓝 (0 : ℂ), g z ≠ g 0 := by
    intro hev
    have hev' : g =ᶠ[𝓝 0] fun _ => g 0 := hev.mono fun z hz => not_not.mp hz
    have hEq := (hg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const isPreconnected_univ (mem_univ 0) hev'
    have h1 := hsph (r : ℂ) (by simp [abs_of_pos hr])
    rw [hEq (mem_univ _), sub_self, norm_zero] at h1
    linarith
  have hball := (hg.diffContOnCl (s := ball (0 : ℂ) r)).ball_subset_image_closedBall hr hsph hfreq
  obtain ⟨ζ, hζ, hgζ⟩ := hball (show (0 : ℂ) ∈ ball (g 0) (ε / 2) by
    rw [mem_ball, dist_zero_left]; exact h0)
  exact ⟨ζ, mem_closedBall_zero_iff.mp hζ, hgζ⟩

/-- The derivative coefficients `b_j c_j`. -/
def dc (b c : Fin q → ℂ) : Fin q → ℂ := fun j => b j * c j

lemma continuous_dc (b : Fin q → ℂ) : Continuous (dc b) := by unfold dc; fun_prop

lemma dc_ne_zero {b : Fin q → ℂ} (hb0 : ∀ j, b j ≠ 0) {c : Fin q → ℂ} (hc : c ≠ 0) : dc b c ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
  exact Function.ne_iff.mpr ⟨j, mul_ne_zero (hb0 j) hj⟩

/-- Sums with nearby coefficients are uniformly close on a disc. -/
lemma eventually_close (b c₀ : Fin q → ℂ) {r η : ℝ} (hη : 0 < η) :
    ∀ᶠ c in 𝓝 c₀, ∀ ζ : ℂ, ‖ζ‖ ≤ r → ‖es b (dc b c) ζ - es b (dc b c₀) ζ‖ < η := by
  set N : ℝ := q * Real.exp (bs b * r) + 1 with hN
  have hN0 : 0 < N := by positivity
  have h1 : ∀ᶠ c in 𝓝 c₀, dist (dc b c) (dc b c₀) < η / N :=
    (continuous_dc b).continuousAt.eventually (ball_mem_nhds _ (div_pos hη hN0))
  refine h1.mono fun c hc ζ hζ => ?_
  rw [dist_eq_norm] at hc
  refine (es_sub_le b _ _ hζ).trans_lt ?_
  have h2 : (q : ℝ) * ‖dc b c - dc b c₀‖ * Real.exp (bs b * r) ≤ N * ‖dc b c - dc b c₀‖ := by
    rw [hN]; nlinarith [norm_nonneg (dc b c - dc b c₀), Real.exp_pos (bs b * r)]
  have h3 : N * ‖dc b c - dc b c₀‖ < η := by rwa [lt_div_iff₀ hN0, mul_comm] at hc
  linarith

/-- **Critical points near points where `|f'|` is small**, uniformly over normalised coefficients. -/
lemma exists_zero_uniform {b : Fin q → ℂ} (hb : Function.Injective b) (hb0 : ∀ j, b j ≠ 0) {r : ℝ}
    (hr : 0 < r) : ∃ m > 0, ∀ c : Fin q → ℂ, ‖c‖ = 1 → ‖es b (dc b c) 0‖ < m →
      ∃ ζ, ‖ζ‖ ≤ r ∧ es b (dc b c) ζ = 0 := by
  have hP : ∀ c₀ ∈ sphere (0 : Fin q → ℂ) 1, ∀ᶠ z : ℝ × (Fin q → ℂ) in 𝓝 ((0 : ℝ), c₀),
      ‖es b (dc b z.2) 0‖ < z.1 → ∃ ζ, ‖ζ‖ ≤ r ∧ es b (dc b z.2) ζ = 0 := by
    intro c₀ hc₀
    have hc₀0 : c₀ ≠ 0 := by
      rintro rfl; simp at hc₀
    rw [nhds_prod_eq]
    by_cases hz : es b (dc b c₀) 0 = 0
    · obtain ⟨r', hr'0, hr'r, ε, hε, hsph⟩ := circle_bound hb (dc_ne_zero hb0 hc₀0) hr
      have hm : ∀ᶠ m : ℝ in 𝓝 0, m < ε / 8 := Iio_mem_nhds (by positivity)
      refine (hm.prod_mk (eventually_close b c₀ (r := r') (by positivity : (0 : ℝ) < ε / 8))).mono ?_
      rintro ⟨m, c⟩ ⟨hm1, hc⟩ hlt
      have hg0 : ‖es b (dc b c) 0‖ < ε / 8 := hlt.trans hm1
      obtain ⟨ζ, hζ, hζ0⟩ := exists_zero_near (differentiable_es b (dc b c)) hr'0 (by positivity : 0 < ε / 2)
        (fun ζ hζs => by
          have h1 := hsph ζ hζs
          have h2 := hc ζ (by rw [mem_sphere_zero_iff_norm] at hζs; exact hζs.le)
          have h3 := norm_sub_norm_le (es b (dc b c₀) ζ) (es b (dc b c) ζ - es b (dc b c) 0)
          have h4 : es b (dc b c₀) ζ - (es b (dc b c) ζ - es b (dc b c) 0) =
              -(es b (dc b c) ζ - es b (dc b c₀) ζ) + es b (dc b c) 0 := by ring
          rw [h4] at h3
          have h5 := norm_add_le (-(es b (dc b c) ζ - es b (dc b c₀) ζ)) (es b (dc b c) 0)
          rw [norm_neg] at h5
          linarith)
        (by linarith)
      exact ⟨ζ, hζ.trans hr'r, hζ0⟩
    · have hα : 0 < ‖es b (dc b c₀) 0‖ := norm_pos_iff.mpr hz
      have hm : ∀ᶠ m : ℝ in 𝓝 0, m < ‖es b (dc b c₀) 0‖ / 2 := Iio_mem_nhds (by positivity)
      refine (hm.prod_mk (eventually_close b c₀ (r := 0) (half_pos hα))).mono ?_
      rintro ⟨m, c⟩ ⟨hm1, hc⟩ hlt
      have h1 := hc 0 (by rw [norm_zero])
      have h2 := norm_sub_norm_le (es b (dc b c₀) 0) (es b (dc b c) 0)
      rw [norm_sub_rev] at h1
      exact absurd hlt (not_lt.mpr (by simp only at hm1 hlt ⊢; linarith))
  have hall := (isCompact_sphere (0 : Fin q → ℂ) 1).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun (m : ℝ) (c : Fin q → ℂ) => ‖es b (dc b c) 0‖ < m → ∃ ζ, ‖ζ‖ ≤ r ∧ es b (dc b c) ζ = 0) hP
  obtain ⟨m, hm, hm0⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  exact ⟨m, hm0, fun c hc hlt => hm c (by rw [mem_sphere_zero_iff_norm]; exact hc) hlt⟩

lemma es_smul (b d : Fin q → ℂ) (t ζ : ℂ) : es b (t • d) ζ = t * es b d ζ := by
  simp only [es, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma dc_smul (b c : Fin q → ℂ) (t : ℂ) : dc b (t • c) = t • dc b c := by
  funext j; simp only [dc, Pi.smul_apply, smul_eq_mul]; ring

lemma tr_dc (b a : Fin q → ℂ) (w : ℂ) : tr b (dc b a) w = dc b (tr b a w) := by
  funext j; simp only [tr, dc]; ring

/-- (H′) from the hypothesis on the critical values. -/
lemma hyp_of_sector {a b : Fin q → ℂ} (hb : Function.Injective b) (hb0 : ∀ j, b j ≠ 0)
    {δ κ L : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hS : ∀ c : ℂ, deriv (es b a) c = 0 → L ≤ ‖tr b a c‖ →
      κ * ‖tr b a c‖ ≤ ‖es b a c‖ ∧ ∀ j, (b j * es b a c).re ≤ -(δ * ‖es b a c‖)) :
    ∃ m M L' : ℝ, 0 < m ∧ ∀ w : ℂ, L' ≤ ‖tr b a w‖ → ‖deriv (es b a) w‖ < m * ‖tr b a w‖ →
      ‖tr b a (es b a w)‖ ≤ M := by
  set B := bs b with hB
  have hB0 : 0 ≤ B := bs_nonneg b
  set A : ℝ := q * B * B * Real.exp B with hA
  have hA0 : 0 ≤ A := by positivity
  set r : ℝ := min 1 (δ * κ * Real.exp (-B) / (A + 1)) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrA : A * r ≤ δ * κ * Real.exp (-B) := by
    have h1 : r ≤ δ * κ * Real.exp (-B) / (A + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hr0]
  obtain ⟨m, hm, H⟩ := exists_zero_uniform hb hb0 hr0
  refine ⟨m, ‖a‖, |L| * Real.exp B + 1, hm, fun w hL hw => ?_⟩
  set Λ := ‖tr b a w‖ with hΛ
  have hΛ0 : 0 < Λ := by
    have : 0 ≤ |L| * Real.exp B := by positivity
    linarith
  have hΛc : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ0.ne'
  set c : Fin q → ℂ := (Λ : ℂ)⁻¹ • tr b a w with hc
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hΛ0.le, ← hΛ, inv_mul_cancel₀ hΛ0.ne']
  have htr : tr b a w = (Λ : ℂ) • c := by rw [hc, smul_inv_smul₀ hΛc]
  have hE1 : ∀ ζ, es b a (w + ζ) = Λ * es b c ζ := fun ζ => by rw [es_add, htr, es_smul]
  have hE2 : ∀ ζ, deriv (es b a) (w + ζ) = Λ * es b (dc b c) ζ := fun ζ => by
    rw [deriv_es, show (fun j => b j * a j) = dc b a from rfl, es_add, tr_dc, htr, dc_smul, es_smul]
  -- a critical point near `w`
  have hsmall : ‖es b (dc b c) 0‖ < m := by
    have h1 := hE2 0
    rw [add_zero] at h1
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΛ0.le] at hw
    exact lt_of_mul_lt_mul_left (by linarith) hΛ0.le
  obtain ⟨ζ, hζ, hζ0⟩ := H c hc1 hsmall
  have hcrit : deriv (es b a) (w + ζ) = 0 := by rw [hE2, hζ0, mul_zero]
  have hζ1 : ‖ζ‖ ≤ 1 := hζ.trans hr1
  have hΛc' : Λ * Real.exp (-B) ≤ ‖tr b a (w + ζ)‖ := by
    rw [← tr_tr]
    refine le_trans ?_ (norm_tr_ge b (tr b a w) ζ)
    rw [← hΛ]
    gcongr
    nlinarith [norm_nonneg ζ]
  have hLc : L ≤ ‖tr b a (w + ζ)‖ := by
    refine le_trans ?_ hΛc'
    have h1 : (|L| * Real.exp B + 1) * Real.exp (-B) ≤ Λ * Real.exp (-B) :=
      mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le
    have h2 : (|L| * Real.exp B + 1) * Real.exp (-B) = |L| + Real.exp (-B) := by
      rw [add_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul]
    linarith [le_abs_self L, Real.exp_pos (-B)]
  obtain ⟨hκc, hδc⟩ := hS _ hcrit hLc
  -- `f(w)` is close to `f(w + ζ)`
  have hmv : ‖es b c 0 - es b c ζ‖ ≤ q * B * Real.exp B * ‖ζ‖ := by
    have := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (f := es b c) (C := q * B * Real.exp B) (fun x _ => (differentiable_es b c) x)
      (fun x hx => by
        refine (norm_deriv_es_le b c x).trans ?_
        rw [hc1, mul_one]
        have : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
        gcongr; nlinarith)
      (mem_closedBall_zero_iff.mpr hζ1) (mem_closedBall_self zero_le_one)
    rwa [zero_sub, norm_neg] at this
  have hfw : es b a w = Λ * es b c 0 := by rw [← hE1, add_zero]
  have hdiff : ‖es b a w - es b a (w + ζ)‖ ≤ Λ * (q * B * Real.exp B * r) := by
    rw [hfw, hE1, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΛ0.le]
    refine mul_le_mul_of_nonneg_left (hmv.trans ?_) hΛ0.le
    gcongr
  -- `Re (b_j f(w)) ≤ 0`
  have hre : ∀ j, (b j * es b a w).re ≤ 0 := fun j => by
    have h1 : b j * es b a w = b j * es b a (w + ζ) + b j * (es b a w - es b a (w + ζ)) := by ring
    rw [h1, add_re]
    have h2 := (le_abs_self _).trans (Complex.abs_re_le_norm (b j * (es b a w - es b a (w + ζ))))
    rw [norm_mul] at h2
    have h3 := mul_le_mul (norm_le_bs b j) hdiff (norm_nonneg _) hB0
    have h4 := hδc j
    have h5 : δ * (κ * (Λ * Real.exp (-B))) ≤ δ * ‖es b a (w + ζ)‖ :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hΛc' hκ.le).trans hκc) hδ.le
    have h6 : B * (Λ * (q * B * Real.exp B * r)) = Λ * (A * r) := by rw [hA]; ring
    have h7 := mul_le_mul_of_nonneg_left hrA hΛ0.le
    nlinarith
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun j => ?_
  show ‖a j * cexp (b j * es b a w)‖ ≤ ‖a‖
  rw [norm_mul, Complex.norm_exp]
  calc ‖a j‖ * Real.exp (b j * es b a w).re ≤ ‖a j‖ * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (hre j)) (norm_nonneg _)
    _ ≤ ‖a‖ := by rw [mul_one]; exact norm_le_pi_norm a j

/-- **Critical values in a closed subsector.** Let `f` be a sum of exponentials which tends to `0` in
a sector. Suppose that there are `δ, κ > 0` and `L` such that every critical point `c` with
`Λ(c) ≥ L` satisfies `|f(c)| ≥ κ Λ(c)` and `Re (b_j f(c)) ≤ -δ |f(c)|` for all `j`. Then the escaping
set of `f` is a null set. -/
theorem critical_sector {q : ℕ} (a b : Fin q → ℂ) (ha : ∀ j, a j ≠ 0) (hb : Function.Injective b)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) (h0 : Tendsto (expSum a b) (cobounded ℂ ⊓ 𝓟 (sector θ₁ θ₂)) (𝓝 0))
    (hS : ∃ δ κ L : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ c : ℂ, deriv (expSum a b) c = 0 →
      L ≤ ‖fun j => a j * Complex.exp (b j * c)‖ →
      κ * ‖fun j => a j * Complex.exp (b j * c)‖ ≤ ‖expSum a b c‖ ∧
      ∀ j, (b j * expSum a b c).re ≤ -(δ * ‖expSum a b c‖)) :
    volume {z : ℂ | Tendsto (fun n : ℕ => ‖(expSum a b)^[n] z‖) atTop atTop} = 0 := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · refine theorem_D_prime a b ha hb hθ h0 ⟨1, 0, 1, one_pos, fun w hw _ => ?_⟩
    subst hq
    rw [Subsingleton.elim (fun j : Fin 0 => a j * Complex.exp (b j * w)) 0, norm_zero] at hw
    linarith
  have hre := re_neg_of_tendsto ha hb (θ₁ := θ₁) (θ₀ := (θ₁ + θ₂) / 2) (θ₂ := θ₂) (by linarith)
    (by linarith) h0
  have hb0 : ∀ j, b j ≠ 0 := fun j h => by
    have := hre j; rw [h, zero_mul, zero_re] at this; exact lt_irrefl _ this
  obtain ⟨δ, κ, L, hδ, hκ, hS⟩ := hS
  exact theorem_D_prime a b ha hb hθ h0 (hyp_of_sector hb hb0 hδ hκ hS)

end ExpSum
