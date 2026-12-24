import Mathlib
import Definitions.Def_ExpSum
import Solutions.ExpSum.Pullback
import Solutions.Zorich.Example

/-! Theorem B: sums of exponentials which tend to `0` in a sector. -/

open Complex Set Metric MeasureTheory Filter Bornology
open scoped ENNReal Topology

namespace ExpSum

variable {q : ℕ}

lemma expSum_eq (a b : Fin q → ℂ) : expSum a b = es b a := rfl

/-- Discs of radius one about points far out on a ray lie in every sector about this ray. -/
lemma disc_in_sector {θ₁ θ₀ θ₂ : ℝ} (h1 : θ₁ < θ₀) (h2 : θ₀ < θ₂) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → (t:ℂ) * cexp (θ₀ * I) + ζ ∈ sector θ₁ θ₂ := by
  have hδ : 0 < min (θ₀ - θ₁) (θ₂ - θ₀) := lt_min (by linarith) (by linarith)
  have harg : ContinuousAt arg 1 := continuousAt_arg (by simp [Complex.mem_slitPlane_iff])
  obtain ⟨ε, hε, hε2⟩ := Metric.continuousAt_iff.mp harg _ hδ
  refine ⟨2 / min ε 1, by positivity, fun t ht ζ hζ => ?_⟩
  have hm : 0 < min ε 1 := lt_min hε one_pos
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  set u := cexp (θ₀ * I) with hu
  have hu0 : u ≠ 0 := exp_ne_zero _
  have hun : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ₀
  have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  set w : ℂ := 1 + ζ / (t * u) with hw
  have hw1 : ‖w - 1‖ < min ε 1 := by
    rw [hw, add_sub_cancel_left, norm_div, norm_mul, hun, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
      div_lt_iff₀ ht0]
    rw [div_le_iff₀ hm] at ht
    linarith
  have hw0 : w ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, norm_one] at hw1
    exact absurd hw1 (not_lt.mpr (min_le_right _ _))
  have h3 := hε2 (show dist w 1 < ε by rw [dist_eq_norm]; exact hw1.trans_le (min_le_left _ _))
  rw [arg_one, dist_zero_right, Real.norm_eq_abs, abs_lt] at h3
  refine ⟨t * ‖w‖, θ₀ + arg w, by have := norm_pos_iff.mpr hw0; positivity, ?_, ?_, ?_⟩
  · have := min_le_left (θ₀ - θ₁) (θ₂ - θ₀); linarith [h3.1]
  · have := min_le_right (θ₀ - θ₁) (θ₂ - θ₀); linarith [h3.2]
  · have h4 : (t:ℂ) * u + ζ = t * u * w := by rw [hw]; field_simp
    have h5 : ((θ₀ + arg w : ℝ) : ℂ) * I = θ₀ * I + arg w * I := by push_cast; ring
    rw [h4, h5, Complex.exp_add, ← hu]
    nth_rewrite 1 [← norm_mul_exp_arg_mul_I w]
    push_cast; ring

/-- If the sum tends to `0` in a sector then all frequencies point away from it. -/
lemma re_neg_of_tendsto {a b : Fin q → ℂ} (ha : ∀ j, a j ≠ 0) (hb : Function.Injective b) {θ₁ θ₀ θ₂ : ℝ}
    (h1 : θ₁ < θ₀) (h2 : θ₀ < θ₂) (h0 : Tendsto (es b a) (cobounded ℂ ⊓ 𝓟 (sector θ₁ θ₂)) (𝓝 0)) (j : Fin q) :
    (b j * cexp (θ₀ * I)).re < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₀, C, κ, ht0, ht1, hC, hκ, H⟩ := sublevel hb (Fin.pos j)
  obtain ⟨T, hT, hsec⟩ := disc_in_sector h1 h2
  set m : ℝ := κ * ‖a j‖ * t₀ ^ (q - 1) with hm
  have hm0 : 0 < m := by have := norm_pos_iff.mpr (ha j); positivity
  have h3 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 (sector θ₁ θ₂), ‖es b a z‖ < m := by
    have := h0.norm; rw [norm_zero] at this
    exact this.eventually_lt_const hm0
  rw [eventually_inf_principal] at h3
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.mem_iff.mp h3
  set t : ℝ := max T (R + 1) with ht
  have htT : T ≤ t := le_max_left _ _
  have ht0' : 0 < t := lt_of_lt_of_le hT htT
  obtain ⟨-, ζ, hζ, hlow⟩ := H (tr b a (t * cexp (θ₀ * I))) t₀ ht0 le_rfl
  rw [← es_add] at hlow
  have h4 : ‖a j‖ ≤ ‖tr b a (t * cexp (θ₀ * I))‖ := by
    refine le_trans ?_ (norm_le_pi_norm (tr b a (t * cexp (θ₀ * I))) j)
    have h5 : (b j * (t * cexp (θ₀ * I))).re = t * (b j * cexp (θ₀ * I)).re := by
      rw [← re_ofReal_mul]; congr 1; ring
    unfold tr
    rw [norm_mul, norm_exp, h5]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
  have h6 : m ≤ ‖es b a (t * cexp (θ₀ * I) + ζ)‖ := le_trans (by rw [hm]; gcongr) hlow
  have h7 : R ≤ ‖(t:ℂ) * cexp (θ₀ * I) + ζ‖ := by
    have h8 := norm_sub_le ((t:ℂ) * cexp (θ₀ * I) + ζ) ζ
    rw [add_sub_cancel_right, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht0'] at h8
    have := le_max_right T (R + 1); linarith
  exact absurd (hR h7 (hsec t htT ζ (hζ.trans ht1))) (not_lt.mpr h6)

/-- One exponential: Theorem A. -/
lemma escaping_null_one {a b : Fin 1 → ℂ} (ha : a 0 ≠ 0) (hb : b 0 ≠ 0) :
    ∀ᵐ z, ¬ Tendsto (fun n => ‖(es b a)^[n] z‖) atTop atTop := by
  have h1 := ZorichMap.escaping_null_exp (mul_ne_zero hb ha) 0
  set F : ℂ → ℂ := fun w => b 0 * a 0 * cexp w + 0 with hF
  set S := {z : ℂ | Tendsto (fun k => ‖F^[k] z‖) atTop atTop} with hS
  have hsemi : Function.Semiconj (fun z => b 0 * z) (es b a) F := fun z => by simp [hF, es]; ring
  have h2 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (f := fun w : ℂ => (b 0)⁻¹ * w) (s := S) (by fun_prop) h1
  refine measure_mono_null (fun z hz => ?_) h2
  simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hz
  refine ⟨b 0 * z, ?_, by simp [hb]⟩
  have h3 : ∀ k, F^[k] (b 0 * z) = b 0 * (es b a)^[k] z := fun k => ((hsemi.iterate_right k) z).symm
  change Tendsto (fun k => ‖F^[k] (b 0 * z)‖) atTop atTop
  simp only [h3, norm_mul]
  exact hz.const_mul_atTop (norm_pos_iff.mpr hb)

/-- The maximum modulus grows exponentially. -/
lemma maxMod_ge {a b : Fin q → ℂ} (ha : ∀ j, a j ≠ 0) (hb : Function.Injective b) (hq : 0 < q) {β : ℝ}
    {ω : ℂ} (hω : ‖ω‖ = 1) (hβ : ∀ j, β ≤ (b j * ω).re) :
    ∃ m : ℝ, 0 < m ∧ ∀ r : ℝ, 1 ≤ r → m * Real.exp (β * r) ≤ maxMod (es b a) r := by
  obtain ⟨t₀, C, κ, ht0, ht1, hC, hκ, H⟩ := sublevel hb hq
  set j : Fin q := ⟨0, hq⟩
  have haj := norm_pos_iff.mpr (ha j)
  refine ⟨κ * (‖a j‖ * Real.exp (-β)) * t₀ ^ (q - 1), by positivity, fun r hr => ?_⟩
  set z : ℂ := ((r - 1 : ℝ) : ℂ) * ω with hz
  obtain ⟨-, ζ, hζ, hlow⟩ := H (tr b a z) t₀ ht0 le_rfl
  rw [← es_add] at hlow
  have h1 : ‖a j‖ * Real.exp (β * (r - 1)) ≤ ‖tr b a z‖ := by
    refine le_trans ?_ (norm_le_pi_norm (tr b a z) j)
    have h2 : (b j * z).re = (r - 1) * (b j * ω).re := by rw [← re_ofReal_mul]; congr 1; rw [hz]; ring
    unfold tr
    rw [norm_mul, norm_exp, h2, mul_comm β]
    have := hβ j; have h3 : 0 ≤ r - 1 := by linarith
    gcongr
  have h4 : ‖z + ζ‖ ≤ r := by
    refine (norm_add_le _ _).trans ?_
    rw [hz, norm_mul, hω, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have h5 : ‖es b a (z + ζ)‖ ≤ maxMod (es b a) r :=
    le_csSup ((isCompact_closedBall (0:ℂ) r).image (continuous_es b a).norm).bddAbove
      ⟨z + ζ, mem_closedBall_zero_iff.mpr h4, rfl⟩
  refine le_trans ?_ (hlow.trans h5)
  calc _ = κ * (‖a j‖ * (Real.exp (-β) * Real.exp (β * r))) * t₀ ^ (q - 1) := by ring
    _ = κ * (‖a j‖ * Real.exp (β * (r - 1))) * t₀ ^ (q - 1) := by
        rw [← Real.exp_add]; congr 4; ring
    _ ≤ _ := by gcongr

/-- Iterates of a function of exponential growth beat every `A qⁿ`, on the logarithmic scale. -/
lemma iterate_growth {M : ℝ → ℝ} {m β R₀ : ℝ} (hm : 0 < m) (hβ : 0 < β) (hM : ∀ r, 1 ≤ r → m * Real.exp (β * r) ≤ M r)
    (hR₀ : Tendsto (fun n => M^[n] R₀) atTop atTop) {Q : ℝ} (hQ : 0 < Q) :
    ∃ n₀ : ℕ, ∀ k : ℕ, 1 ≤ M^[n₀ + k] R₀ ∧ Q ^ k ≤ Real.log (M^[n₀ + k] R₀) := by
  have h1 : ∀ᶠ x : ℝ in atTop, Q * Real.log x ≤ Real.log m + β * x := by
    have h2 := Real.isLittleO_log_id_atTop.bound (show 0 < β / (2 * Q) by positivity)
    filter_upwards [h2, eventually_ge_atTop (1:ℝ), eventually_ge_atTop (-(2 * Real.log m) / β)] with x hx hx1 hx2
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1), id, Real.norm_of_nonneg (by linarith)] at hx
    rw [div_le_iff₀ hβ] at hx2
    calc Q * Real.log x ≤ Q * (β / (2 * Q) * x) := by gcongr
      _ = β * x / 2 := by field_simp
      _ ≤ _ := by linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hR₀.eventually (h1.and (eventually_ge_atTop (Real.exp 1))))
  have he : (1:ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h3 : ∀ k, 1 ≤ M^[n₀ + k] R₀ := fun k => he.trans (hn₀ (n₀ + k) (by omega)).2
  refine ⟨n₀, fun k => ⟨h3 k, ?_⟩⟩
  induction k with
  | zero =>
    rw [pow_zero, Real.le_log_iff_exp_le (by linarith [h3 0])]
    exact (hn₀ (n₀ + 0) (by omega)).2
  | succ k ih =>
    have h4 := (hn₀ (n₀ + k) (by omega)).1
    have h5 := hM _ (h3 k)
    rw [← Function.iterate_succ_apply' M] at h5
    have h6 := Real.log_le_log (by positivity) h5
    rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at h6
    calc Q ^ (k + 1) = Q * Q ^ k := by ring
      _ ≤ Q * Real.log (M^[n₀ + k] R₀) := by gcongr
      _ ≤ _ := h4.trans h6

/-- **Theorem B.** Let `f` be a sum of `q` exponentials which tends to `0` in an open sector. Then `log |fⁿ(z)| = O(qⁿ)`
for almost every escaping point `z`. In particular the fast escaping set is a null set. -/
theorem theorem_B {q : ℕ} (a b : Fin q → ℂ) (ha : ∀ j, a j ≠ 0) (hb : Function.Injective b) {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂)
    (h0 : Tendsto (expSum a b) (cobounded ℂ ⊓ 𝓟 (sector θ₁ θ₂)) (𝓝 0)) :
    (∀ᵐ z : ℂ, Tendsto (fun n : ℕ => ‖(expSum a b)^[n] z‖) atTop atTop →
      (fun n : ℕ => Real.log ‖(expSum a b)^[n] z‖) =O[atTop] fun n : ℕ => (q : ℝ) ^ n) ∧
    ∀ R₀ : ℝ, Tendsto (fun n : ℕ => (maxMod (expSum a b))^[n] R₀) atTop atTop →
      volume (fastEscaping (expSum a b) R₀) = 0 := by
  rw [expSum_eq] at *
  have hfast : ∀ R₀ : ℝ, Tendsto (fun n : ℕ => (maxMod (es b a))^[n] R₀) atTop atTop → ∀ z ∈ fastEscaping (es b a) R₀,
      Tendsto (fun n : ℕ => ‖(es b a)^[n] z‖) atTop atTop := fun R₀ hR₀ z ⟨ℓ, hℓ⟩ =>
    (tendsto_add_atTop_iff_nat ℓ).mp (tendsto_atTop_mono hℓ hR₀)
  -- at most one exponential
  have hsmall : (∀ᵐ z, ¬ Tendsto (fun n => ‖(es b a)^[n] z‖) atTop atTop) →
      (∀ᵐ z : ℂ, Tendsto (fun n : ℕ => ‖(es b a)^[n] z‖) atTop atTop →
        (fun n : ℕ => Real.log ‖(es b a)^[n] z‖) =O[atTop] fun n : ℕ => (q : ℝ) ^ n) ∧
      ∀ R₀ : ℝ, Tendsto (fun n : ℕ => (maxMod (es b a))^[n] R₀) atTop atTop →
        volume (fastEscaping (es b a) R₀) = 0 := fun h =>
    ⟨h.mono fun z hz hz' => absurd hz' hz, fun R₀ hR₀ => measure_mono_null (fun z hz => by
      simpa only [mem_compl_iff, mem_ofPred_eq, not_not] using hfast R₀ hR₀ z hz) h⟩
  set θ₀ : ℝ := (θ₁ + θ₂) / 2 with hθ₀
  have hre := re_neg_of_tendsto ha hb (θ₁ := θ₁) (θ₀ := θ₀) (θ₂ := θ₂) (by rw [hθ₀]; linarith) (by rw [hθ₀]; linarith) h0
  rcases Nat.lt_or_ge q 2 with hq | hq
  · refine hsmall ?_
    interval_cases q
    · refine ae_of_all _ fun z hz => ?_
      have h1 : ∀ n : ℕ, (es b a)^[n + 1] z = 0 := fun n => by rw [Function.iterate_succ_apply']; simp [es]
      have h2 := (tendsto_add_atTop_iff_nat 1).mpr hz
      simp only [h1, norm_zero] at h2
      exact not_tendsto_const_atTop _ _ h2
    · refine escaping_null_one (ha 0) fun h => ?_
      have := hre 0; rw [h, zero_mul, zero_re] at this; exact lt_irrefl _ this
  have hq0 : 0 < q := by omega
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  -- rotation
  set ω : ℂ := (Circle.exp (θ₀ + Real.pi) : ℂ) with hω
  have hωu : ω = -cexp (θ₀ * I) := by
    rw [hω, Circle.coe_exp]; push_cast; rw [add_mul, Complex.exp_add, exp_pi_mul_I]; ring
  have hωn : ‖ω‖ = 1 := Circle.norm_coe _
  have hω0 : ω ≠ 0 := norm_pos_iff.mp (by rw [hωn]; exact one_pos)
  have : Nonempty (Fin q) := ⟨⟨0, hq0⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j => (b j * ω).re
  set β := (b j₀ * ω).re with hβ
  have hβ0 : 0 < β := by rw [hβ, hωu, mul_neg, neg_re]; linarith [hre j₀]
  set b' : Fin q → ℂ := fun j => b j * ω with hb'
  set c' : Fin q → ℂ := fun j => ω⁻¹ * a j with hc'
  have hbinj : Function.Injective b' := fun i j hij => hb (mul_right_cancel₀ hω0 hij)
  have hc'0 : c' ≠ 0 := Function.ne_iff.mpr ⟨j₀, mul_ne_zero (inv_ne_zero hω0) (ha j₀)⟩
  have hsemi : Function.Semiconj (fun z => ω * z) (es b' c') (es b a) := fun z => by
    simp only [es, hb', hc']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, mul_assoc, mul_inv_cancel_left₀ hω0]
  have h1 := log_bound hbinj hβ0 hj₀ hq hc'0
  have h2 : ∀ᵐ z, Tendsto (fun n => ‖(es b a)^[n] z‖) atTop atTop →
      ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, Real.log ‖(es b a)^[n] z‖ ≤ A * (q:ℝ) ^ n := by
    have h3 := (rotation (Circle.exp (θ₀ + Real.pi))⁻¹).measurePreserving.quasiMeasurePreserving.ae h1
    refine h3.mono fun z hz => ?_
    have h4 : ∀ n, ‖(es b' c')^[n] (rotation (Circle.exp (θ₀ + Real.pi))⁻¹ z)‖ = ‖(es b a)^[n] z‖ := fun n => by
      have h5 := (hsemi.iterate_right n) (rotation (Circle.exp (θ₀ + Real.pi))⁻¹ z)
      have h6 : ω * (rotation (Circle.exp (θ₀ + Real.pi))⁻¹ z) = z := by
        rw [rotation_apply, Circle.coe_inv, ← hω, mul_inv_cancel_left₀ hω0]
      rw [h6] at h5
      rw [← h5, norm_mul, hωn, one_mul]
    simpa only [h4] using hz
  refine ⟨h2.mono fun z hz hesc => ?_, fun R₀ hR₀ => ?_⟩
  · obtain ⟨A, hA⟩ := hz hesc
    refine Asymptotics.IsBigO.of_bound A ?_
    filter_upwards [hA, hesc.eventually_ge_atTop 1] with n hn hn1
    rw [Real.norm_of_nonneg (Real.log_nonneg hn1), Real.norm_of_nonneg (by positivity)]
    exact hn
  · refine measure_mono_null (fun z hz => ?_) h2
    simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp]
    refine ⟨hfast R₀ hR₀ z hz, ?_⟩
    rintro ⟨A, hA⟩
    obtain ⟨ℓ, hℓ⟩ := hz
    obtain ⟨m, hm, hmax⟩ := maxMod_ge ha hb hq0 hωn hj₀
    obtain ⟨n₀, hn₀⟩ := iterate_growth hm hβ0 hmax hR₀ (Q := q + 1) (by linarith)
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hA
    have h3 : Tendsto (fun k : ℕ => (((q:ℝ) + 1) / q) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by rw [one_lt_div (by linarith)]; linarith)
    obtain ⟨k, hk1, hk2⟩ := ((h3.eventually_gt_atTop (A * (q:ℝ) ^ (n₀ + ℓ))).and (eventually_ge_atTop n₁)).exists
    have h4 := hn₀ k
    have h5 := hℓ (n₀ + k)
    have h6 := h4.2.trans ((Real.log_le_log (by linarith [h4.1]) h5).trans (hn₁ (n₀ + k + ℓ) (by omega)))
    have hqk : 0 < (q:ℝ) ^ k := by positivity
    rw [div_pow, lt_div_iff₀ hqk] at hk1
    have h7 : A * (q:ℝ) ^ (n₀ + ℓ) * (q:ℝ) ^ k = A * (q:ℝ) ^ (n₀ + k + ℓ) := by rw [mul_assoc, ← pow_add]; congr 2; ring
    linarith

end ExpSum
