import Mathlib

/-! The real-variable argument: a self-improving inequality forces finite volume. -/

open MeasureTheory Set Real

namespace ZorichMap

section
variable {a : ℝ → ℝ} (ha : Measurable a) (h0 : ∀ s, 0 ≤ a s) (h1 : ∀ s, a s ≤ 1)
include ha h0 h1

lemma ii_a (u v : ℝ) : IntervalIntegrable a volume u v :=
  (intervalIntegrable_const (c := (1:ℝ))).mono_fun' ha.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => by
      show ‖a s‖ ≤ 1
      rw [Real.norm_of_nonneg (h0 s)]; exact h1 s)

omit ha h1 in
lemma A_nonneg {T : ℝ} (hT : 1 ≤ T) : 0 ≤ ∫ s in (1:ℝ)..T, a s :=
  intervalIntegral.integral_nonneg hT fun s _ => h0 s

lemma A_le {T : ℝ} (hT : 1 ≤ T) : ∫ s in (1:ℝ)..T, a s ≤ T := by
  have := intervalIntegral.integral_mono_on hT (ii_a ha h0 h1 1 T) intervalIntegrable_const (fun s _ => h1 s)
  simp at this; linarith

lemma ii_Au {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun u => (∫ s in (1:ℝ)..u, a s) / u ^ 2) volume u v := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ((intervalIntegral.continuous_primitive (ii_a ha h0 h1) 1).continuousOn).div (by fun_prop) ?_
  intro x hx
  rw [uIcc_of_le huv] at hx
  have : 0 < x := by linarith [hx.1]
  positivity

/-- `∫_1^X a(s)/s ds = A(X)/X + ∫_1^X A(u)/u² du`. -/
lemma int_div {X : ℝ} (hX : 1 ≤ X) :
    ∫ s in (1:ℝ)..X, a s / s = (∫ s in (1:ℝ)..X, a s) / X
      + ∫ u in (1:ℝ)..X, (∫ s in (1:ℝ)..u, a s) / u ^ 2 := by
  have hai := ii_a ha h0 h1
  have hA : AbsolutelyContinuousOnInterval (fun u : ℝ => ∫ s in (1:ℝ)..u, a s) 1 X :=
    (hai 1 X).absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hI : AbsolutelyContinuousOnInterval (fun u : ℝ => u⁻¹) 1 X := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    intro x hx
    rw [uIcc_of_le hX] at hx
    have : x ≠ 0 := by linarith [hx.1]
    exact (contDiffAt_inv ℝ this).contDiffWithinAt
  have h := hA.integral_deriv_mul_eq_sub hI
  have hne : ∀ x ∈ uIcc 1 X, x ≠ 0 := by
    intro x hx; rw [uIcc_of_le hX] at hx; linarith [hx.1]
  have hd : ∀ᵐ x, x ∈ uIoc 1 X → deriv (fun u : ℝ => ∫ s in (1:ℝ)..u, a s) x * x⁻¹
      + (∫ s in (1:ℝ)..x, a s) * deriv (fun u : ℝ => u⁻¹) x
      = a x / x - (∫ s in (1:ℝ)..x, a s) / x ^ 2 := by
    filter_upwards [(hai 1 X).ae_hasDerivAt_integral] with x hx hxm
    have hxI := uIoc_subset_uIcc hxm
    rw [(hx hxI 1 (by simp)).deriv, deriv_inv]
    ring
  rw [intervalIntegral.integral_congr_ae hd, intervalIntegral.integral_sub] at h
  · simp only [intervalIntegral.integral_same, zero_mul, sub_zero] at h
    rw [div_eq_mul_inv (∫ s in (1:ℝ)..X, a s) X]; linarith
  · refine (hai 1 X).mul_continuousOn (g := fun x => x⁻¹) ?_ |>.congr (fun x _ => by simp [div_eq_mul_inv])
    exact continuousOn_id.inv₀ hne
  · exact ii_Au ha h0 h1 le_rfl hX

/-- The recursion lemma. -/
lemma bounded_of_rec {p h C : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hh : 1 ≤ h) (hC : 0 ≤ C)
    (hrec : ∀ T, 1 ≤ T → ∫ s in (1:ℝ)..T, a s ≤ p * (∫ s in (1:ℝ)..(h * rexp T), a s / s) + C) :
    ∃ B, ∀ T, 1 ≤ T → ∫ s in (1:ℝ)..T, a s ≤ B := by
  set A : ℝ → ℝ := fun T => ∫ s in (1:ℝ)..T, a s with hAdef
  have hA0 : ∀ T, 1 ≤ T → 0 ≤ A T := fun T => A_nonneg h0
  have hA1 : ∀ T, 1 ≤ T → A T ≤ T := fun T => A_le ha h0 h1
  have hii : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v → IntervalIntegrable (fun u => A u / u ^ 2) volume u v :=
    fun hu huv => ii_Au ha h0 h1 hu huv
  have hlogh : 0 ≤ log h := Real.log_nonneg hh
  have hX : ∀ T : ℝ, 1 ≤ T → T ≤ h * rexp T := by
    intro T hT
    have := Real.add_one_le_exp T
    nlinarith [Real.exp_pos T]
  have hlogX : ∀ T : ℝ, log (h * rexp T) = log h + T := fun T => by
    rw [Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp]
  -- comparison of integrals of `A(u)/u²`
  have hcmp : ∀ {β u v : ℝ}, 1 ≤ u → u ≤ v → (∀ x, u ≤ x → A x ≤ β * x) →
      ∫ x in u..v, A x / x ^ 2 ≤ β * (log v - log u) := by
    intro β u v hu huv hβ
    have hu0 : 0 < u := by linarith
    have hv0 : 0 < v := by linarith
    calc ∫ x in u..v, A x / x ^ 2 ≤ ∫ x in u..v, β * (1 / x) := by
          refine intervalIntegral.integral_mono_on huv (hii hu huv) ?_ fun x hx => ?_
          · refine ContinuousOn.intervalIntegrable ?_
            refine continuousOn_const.mul (continuousOn_const.div continuousOn_id ?_)
            intro x hx; rw [uIcc_of_le huv] at hx
            exact (hu0.trans_le hx.1).ne'
          · have hx0 : 0 < x := by linarith [hx.1]
            rw [div_le_iff₀ (by positivity)]
            calc A x ≤ β * x := hβ x hx.1
              _ = β * (1 / x) * x ^ 2 := by field_simp
      _ = β * (log v - log u) := by
          rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hu0 hv0, Real.log_div hv0.ne' hu0.ne']
  -- Step 1
  set C2 : ℝ := 1 + log h + C with hC2
  have step1 : ∀ s0, 1 ≤ s0 → A s0 ≤ (C2 + log s0) / (1 - p) := by
    intro s0 hs0
    have hs00 : 0 < s0 := by linarith
    have hls : 0 ≤ log s0 := Real.log_nonneg hs0
    set R : Set ℝ := (fun T => A T / T) '' Ici s0 with hR
    have hbdd : BddAbove R := ⟨1, by
      rintro _ ⟨T, hT, rfl⟩
      have hT1 : 1 ≤ T := hs0.trans hT
      simp only
      rw [div_le_one (by linarith)]; exact hA1 T hT1⟩
    have hne : R.Nonempty := ⟨_, s0, self_mem_Ici, rfl⟩
    set β := sSup R with hβ
    have hβle : ∀ T, s0 ≤ T → A T ≤ β * T := by
      intro T hT
      have hT0 : 0 < T := by linarith
      have := le_csSup hbdd ⟨T, hT, rfl⟩
      simp only at this
      rwa [div_le_iff₀ hT0] at this
    have hβ0 : 0 ≤ β := by
      have h2 := hβle s0 le_rfl
      have h3 := hA0 s0 hs0
      by_contra hneg
      push Not at hneg
      nlinarith
    have hβup : β ≤ p * β + (C2 + log s0) / s0 := by
      refine csSup_le hne ?_
      rintro _ ⟨T, hT, rfl⟩
      have hT' : s0 ≤ T := hT
      have hT1 : 1 ≤ T := hs0.trans hT
      have hT0 : 0 < T := by linarith
      have hXT := hX T hT1
      simp only
      rw [div_le_iff₀ hT0]
      have h2 := hrec T hT1
      rw [int_div ha h0 h1 (hT1.trans hXT)] at h2
      have h3 : A (h * rexp T) / (h * rexp T) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact hA1 _ (hT1.trans hXT)
      have h4 : ∫ u in (1:ℝ)..(h * rexp T), A u / u ^ 2 ≤ log s0 + β * (log h + T) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hii le_rfl hs0) (hii hs0 (hT'.trans hXT))]
        have h5 := hcmp (β := 1) le_rfl hs0 (fun x hx => by simpa using hA1 x hx)
        have h6 := hcmp hs0 (hT'.trans hXT) hβle
        rw [hlogX] at h6
        rw [Real.log_one] at h5
        nlinarith
      have hβ1 : β ≤ 1 := csSup_le hne (by
        rintro _ ⟨T, hT, rfl⟩
        have hT1 : 1 ≤ T := hs0.trans hT
        simp only
        rw [div_le_one (by linarith)]; exact hA1 T hT1)
      have h7 : A T ≤ p * (1 + (log s0 + β * (log h + T))) + C :=
        h2.trans (by gcongr)
      have h8 : (C2 + log s0) ≤ (C2 + log s0) / s0 * T := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hs00]
        exact mul_le_mul_of_nonneg_left hT' (by positivity)
      have h9 : p * (1 + log s0 + β * log h) ≤ 1 + log s0 + log h := by
        have h10 : β * log h ≤ log h := by nlinarith
        have h11 : 0 ≤ β * log h := by positivity
        nlinarith
      nlinarith
    have h1p : 0 < 1 - p := by linarith
    have h2 : β * s0 ≤ (C2 + log s0) / (1 - p) := by
      rw [le_div_iff₀ h1p]
      have h3 : β * (1 - p) ≤ (C2 + log s0) / s0 := by linarith
      rw [le_div_iff₀ hs00] at h3
      linarith
    exact (hβle s0 le_rfl).trans h2
  -- Step 2
  have h1p : 0 < 1 - p := by linarith
  set D : ℝ := (C2 + 2) / (1 - p) with hD
  have hC20 : 0 ≤ C2 := by positivity
  have hD0 : 0 ≤ D := by positivity
  have step2 : ∀ s, 1 ≤ s → A s ≤ D * √s := by
    intro s hs
    have hs0 : 0 < s := by linarith
    have hsq : 1 ≤ √s := by rw [Real.one_le_sqrt]; exact hs
    have hl : log s ≤ 2 * √s := by
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hs0)
      rw [Real.log_sqrt hs0.le] at h2; linarith
    calc A s ≤ (C2 + log s) / (1 - p) := step1 s hs
      _ ≤ ((C2 + 2) * √s) / (1 - p) := by
          refine div_le_div_of_nonneg_right ?_ h1p.le
          nlinarith
      _ = D * √s := by rw [hD]; ring
  have step3 : ∀ X, 1 ≤ X → ∫ u in (1:ℝ)..X, A u / u ^ 2 ≤ 2 * D := by
    intro X hX1
    have hX0 : 0 < X := by linarith
    have hd : ∀ x ∈ uIcc 1 X, HasDerivAt (fun x : ℝ => -2 * x ^ (-(1/2) : ℝ)) (x ^ (-(3/2) : ℝ)) x := by
      intro x hx
      rw [uIcc_of_le hX1] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have := (Real.hasDerivAt_rpow_const (p := (-(1/2) : ℝ)) (Or.inl hx0)).const_mul (-2)
      convert! this using 1
      rw [show (-(1/2) : ℝ) - 1 = -(3/2) by norm_num]; ring
    have hci : IntervalIntegrable (fun x : ℝ => x ^ (-(3/2) : ℝ)) volume 1 X := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_id.rpow_const fun x hx => Or.inl ?_
      rw [uIcc_of_le hX1] at hx
      simp only [id]; linarith [hx.1]
    calc ∫ u in (1:ℝ)..X, A u / u ^ 2 ≤ ∫ u in (1:ℝ)..X, D * u ^ (-(3/2) : ℝ) := by
          refine intervalIntegral.integral_mono_on hX1 (hii le_rfl hX1) (hci.const_mul D) fun x hx => ?_
          have hx0 : 0 < x := by linarith [hx.1]
          rw [div_le_iff₀ (by positivity)]
          have : x ^ (-(3/2) : ℝ) * x ^ 2 = √x := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
          rw [mul_assoc, this]
          exact step2 x hx.1
      _ = D * (2 - 2 * X ^ (-(1/2) : ℝ)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
          simp only [Real.one_rpow]; ring
      _ ≤ 2 * D := by
          have : 0 ≤ X ^ (-(1/2) : ℝ) := by positivity
          nlinarith
  refine ⟨p * (1 + 2 * D) + C, fun T hT => ?_⟩
  have hXT := hT.trans (hX T hT)
  refine (hrec T hT).trans ?_
  rw [int_div ha h0 h1 hXT]
  have h3 : A (h * rexp T) / (h * rexp T) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hA1 _ hXT
  gcongr
  exact step3 _ hXT

end

end ZorichMap
