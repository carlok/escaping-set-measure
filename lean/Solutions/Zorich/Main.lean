import Mathlib
import Solutions.Zorich.Transfer

/-! The volume of an invariant set is finite, hence zero. -/

open MeasureTheory Set Real Filter
open scoped BigOperators ENNReal Topology

attribute [local instance] instMeasureSpaceUnitAddCircle
  instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

namespace ZorichMap

variable {ι : Type*} [Fintype ι]

namespace Data
variable {D : Data ι} {E : Set ((ι → ℝ) × ℝ)} {M : ℝ}

lemma p_lt_one : D.μ.real univ < 1 := by
  have h : D.μ univ < 1 := by rw [μ_univ]; exact D.p1
  unfold Measure.real
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr h

lemma mu_le : D.μ ≤ ENNReal.ofReal D.K • (volume.withDensity fun v : ι → ℝ => ENNReal.ofReal (W v)) := D.dens

/-- The error constant. -/
noncomputable def CE (D : Data ι) : ℝ := D.K * (CW ι + ∫ v : ι → ℝ, W v) * (1 - (√2)⁻¹)⁻¹

lemma sqrt2_inv_lt : (√2)⁻¹ < 1 := by
  have : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact inv_lt_one_of_one_lt₀ this

lemma CK_nonneg : 0 ≤ D.K * (CW ι + ∫ v : ι → ℝ, W v) :=
  mul_nonneg D.K0 (add_nonneg CW_nonneg (integral_nonneg fun v => (W_pos v).le))

lemma CE_nonneg : 0 ≤ D.CE :=
  mul_nonneg CK_nonneg (inv_nonneg.mpr (by linarith [sqrt2_inv_lt]))

/-- Averaging over dyadic ranges. -/
lemma average (hE : D.Inv E M) {X : ℝ} (hX : 1 ≤ X) :
    ∫ s in Ioc 1 X, ∫ v, s⁻¹ * G D E (s, tor (s • v)) ∂D.μ
      ≤ D.μ.real univ * (∫ s in (1:ℝ)..X, a D E s / s) + D.CE := by
  set w : ℝ → ℝ := (Ioc 1 X).indicator (fun s => s⁻¹) with hw
  have hwm : Measurable w := measurable_inv.indicator measurableSet_Ioc
  have hw0 : ∀ s, 0 ≤ w s := fun s => indicator_nonneg (fun s hs => inv_nonneg.mpr (by linarith [hs.1])) s
  have hw1 : ∀ s, w s ≤ 1 := fun s => by
    by_cases hs : s ∈ Ioc 1 X
    · rw [hw, indicator_of_mem hs]; exact inv_le_one_of_one_le₀ hs.1.le
    · rw [hw, indicator_of_notMem hs]; exact zero_le_one
  set Ψ : ℝ → ℝ := fun s => ∫ v, w s * G D E (s, tor (s • v)) ∂D.μ with hΨ
  have hΨm : Measurable Ψ := by
    have h1 : Measurable (fun p : ℝ × (ι → ℝ) => w p.1 * G D E (p.1, tor (p.1 • p.2))) :=
      (hwm.comp measurable_fst).mul (measurable_Gtor hE)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  have hΨb : ∀ s, ‖Ψ s‖ ≤ 1 := fun s => by
    refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun v => ?_)).trans ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (hw0 s) (G_nonneg _))]
      exact mul_le_one₀ (hw1 s) (G_nonneg _) (G_le_one _)
    · rw [one_mul]; exact p_lt_one.le
  have hΨi : ∀ u v : ℝ, IntervalIntegrable Ψ volume u v := fun u v =>
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun' hΨm.aestronglyMeasurable (Eventually.of_forall hΨb)
  set φ : ℝ → ℝ := fun s => w s * a D E s with hφ
  have hφm : Measurable φ := hwm.mul (measurable_a hE)
  have hφb : ∀ s, ‖φ s‖ ≤ 1 := fun s => by
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 s) (a_nonneg s))]
    exact mul_le_one₀ (hw1 s) (a_nonneg s) (a_le_one hE s)
  have hφi : ∀ u v : ℝ, IntervalIntegrable φ volume u v := fun u v =>
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun' hφm.aestronglyMeasurable (Eventually.of_forall hφb)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, X ≤ (2:ℝ) ^ N := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt X (by norm_num : (1:ℝ) < 2)
    exact ⟨N, hN.le⟩
  have hvan : ∀ s ∈ Ioc X ((2:ℝ) ^ N), w s = 0 := fun s hs =>
    indicator_of_notMem (fun h : s ∈ Ioc 1 X => absurd h.2 (not_le.mpr hs.1)) _
  have hLHS : ∫ s in Ioc 1 X, ∫ v, s⁻¹ * G D E (s, tor (s • v)) ∂D.μ = ∫ s in (1:ℝ)..(2:ℝ) ^ N, Ψ s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hΨi 1 X) (hΨi X _)]
    have h2 : ∫ s in X..(2:ℝ) ^ N, Ψ s = 0 := by
      rw [intervalIntegral.integral_of_le hN]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      simp [hΨ, hvan s hs]
    rw [h2, add_zero, intervalIntegral.integral_of_le hX]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [hΨ, hw, indicator_of_mem hs]
  have hRHS : ∫ s in (1:ℝ)..(2:ℝ) ^ N, φ s = ∫ s in (1:ℝ)..X, a D E s / s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hφi 1 X) (hφi X _)]
    have h2 : ∫ s in X..(2:ℝ) ^ N, φ s = 0 := by
      rw [intervalIntegral.integral_of_le hN]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      simp [hφ, hvan s hs]
    rw [h2, add_zero, intervalIntegral.integral_of_le hX, intervalIntegral.integral_of_le hX]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [hφ, hw, indicator_of_mem hs]; rw [div_eq_inv_mul]
  have hblock : ∀ i : ℕ, ∫ s in ((2:ℝ) ^ i)..((2:ℝ) ^ (i + 1)), Ψ s
      ≤ D.μ.real univ * (∫ s in ((2:ℝ) ^ i)..((2:ℝ) ^ (i + 1)), φ s)
        + D.K * (CW ι + ∫ v : ι → ℝ, W v) * ((√2)⁻¹) ^ i := by
    intro i
    have hS : (1:ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hS0 : (0:ℝ) < 2 ^ i := by positivity
    have hle : (2:ℝ) ^ i ≤ 2 ^ (i + 1) := by rw [pow_succ]; linarith
    set I : Set ℝ := Ioc ((2:ℝ) ^ i) (2 * 2 ^ i) with hI
    set Gi : ℝ × UnitAddTorus ι → ℝ := fun p => I.indicator w p.1 * G D E p with hGi
    have hIm : Measurable (I.indicator w) := hwm.indicator measurableSet_Ioc
    have hI0 : ∀ s, 0 ≤ I.indicator w s := fun s => indicator_nonneg (fun s _ => hw0 s) s
    have hIb : ∀ s, I.indicator w s ≤ ((2:ℝ) ^ i)⁻¹ := fun s => by
      by_cases hs : s ∈ I
      · rw [indicator_of_mem hs]
        by_cases hs2 : s ∈ Ioc 1 X
        · rw [hw, indicator_of_mem hs2]; exact inv_anti₀ hS0 hs.1.le
        · rw [hw, indicator_of_notMem hs2]; positivity
      · rw [indicator_of_notMem hs]; positivity
    have hGm : Measurable Gi := (hIm.comp measurable_fst).mul (measurable_G hE)
    have hGb : ∀ p, |Gi p| ≤ ((2:ℝ) ^ i)⁻¹ := fun p => by
      rw [abs_of_nonneg (mul_nonneg (hI0 _) (G_nonneg _))]
      calc _ ≤ ((2:ℝ) ^ i)⁻¹ * 1 := mul_le_mul (hIb _) (G_le_one _) (G_nonneg _) (by positivity)
        _ = _ := mul_one _
    have h := equi (mu_le (D := D)) D.K0 Gi hGm (inv_pos.mpr hS0) hGb hS
    have h1 : ∫ s in Ioc ((2:ℝ) ^ i) (2 * 2 ^ i), ∫ v, Gi (s, tor (s • v)) ∂D.μ
        = ∫ s in ((2:ℝ) ^ i)..((2:ℝ) ^ (i + 1)), Ψ s := by
      rw [intervalIntegral.integral_of_le hle, show (2:ℝ) ^ (i + 1) = 2 * 2 ^ i by ring]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      simp only [hGi, hΨ, indicator_of_mem (show s ∈ I from hs)]
    have h2 : ∫ s in Ioc ((2:ℝ) ^ i) (2 * 2 ^ i), ∫ x, Gi (s, x)
        = ∫ s in ((2:ℝ) ^ i)..((2:ℝ) ^ (i + 1)), φ s := by
      rw [intervalIntegral.integral_of_le hle, show (2:ℝ) ^ (i + 1) = 2 * 2 ^ i by ring]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      simp only [hGi, hφ, indicator_of_mem (show s ∈ I from hs), a]
      rw [integral_const_mul]
    rw [h1, h2] at h
    have h3 : ((2:ℝ) ^ i)⁻¹ * √(2 ^ i) = ((√2)⁻¹) ^ i := by
      have h4 : √((2:ℝ) ^ i) = (√2) ^ i := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
          Real.mul_self_sqrt (by norm_num)]
      have h5 : (2:ℝ) ^ i = (√2) ^ i * (√2) ^ i := by rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
      have h6 : (√2) ^ i ≠ 0 := by positivity
      rw [h4, inv_pow]
      nth_rewrite 1 [h5]
      field_simp
    rw [h3] at h
    linarith [(abs_le.mp h).2]
  rw [hLHS, ← hRHS]
  have hsum1 := intervalIntegral.sum_integral_adjacent_intervals (f := Ψ) (μ := volume)
    (a := fun i : ℕ => (2:ℝ) ^ i) (n := N) (fun i _ => hΨi _ _)
  have hsum2 := intervalIntegral.sum_integral_adjacent_intervals (f := φ) (μ := volume)
    (a := fun i : ℕ => (2:ℝ) ^ i) (n := N) (fun i _ => hφi _ _)
  simp only [pow_zero] at hsum1 hsum2
  rw [← hsum1, ← hsum2]
  refine (Finset.sum_le_sum fun i _ => hblock i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hr0 : 0 ≤ (√2)⁻¹ := by positivity
  have hgeo : ∑ i ∈ Finset.range N, ((√2)⁻¹) ^ i ≤ (1 - (√2)⁻¹)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 sqrt2_inv_lt]
    exact (summable_geometric_of_lt_one hr0 sqrt2_inv_lt).sum_le_tsum _ (fun i _ => by positivity)
  have := mul_le_mul_of_nonneg_left hgeo (CK_nonneg (D := D))
  unfold CE
  linarith

lemma measurable_Gtor_slice (hE : D.Inv E M) (s : ℝ) :
    Measurable (fun v : ι → ℝ => G D E (s, tor (s • v))) := by
  have h2 : Measurable (fun v : ι → ℝ => (s, tor (s • v))) :=
    measurable_const.prodMk (continuous_tor.measurable.comp (measurable_const_smul s))
  exact (measurable_G hE).comp h2

/-- The volume is finite. -/
lemma finite_volume (hE : D.Inv E M) (hM : D.bd + 1 < M) :
    ∃ B, ∀ T, 1 ≤ T → ∫ s in (1:ℝ)..T, a D E s ≤ B := by
  set h : ℝ := max 1 (D.h₁ * rexp D.bd) with hh
  refine bounded_of_rec (measurable_a hE) a_nonneg (a_le_one hE) (p := D.μ.real univ) (h := h) (C := D.CE)
    measureReal_nonneg p_lt_one (le_max_left _ _) CE_nonneg fun T hT => ?_
  have hX : 1 ≤ h * rexp T := by
    have h1 : 1 ≤ h := le_max_left _ _
    have h2 : 1 ≤ rexp T := Real.one_le_exp (by linarith)
    nlinarith
  refine le_trans ?_ (average hE hX)
  have hmGt := measurable_Gtor hE
  have hm : Measurable (fun p : ℝ × (ι → ℝ) => p.1⁻¹ * G D E (p.1, tor (p.1 • p.2))) :=
    measurable_fst.inv.mul hmGt
  have hinner : ∀ s ∈ Ioc 1 (h * rexp T), ENNReal.ofReal (∫ v, s⁻¹ * G D E (s, tor (s • v)) ∂D.μ)
      = ENNReal.ofReal s⁻¹ * ∫⁻ v, ENNReal.ofReal (G D E (s, tor (s • v))) ∂D.μ := by
    intro s hs
    have hs0 : 0 ≤ s⁻¹ := inv_nonneg.mpr (by linarith [hs.1])
    have hms : Measurable (fun v : ι → ℝ => G D E (s, tor (s • v))) := measurable_Gtor_slice hE s
    rw [integral_const_mul, ENNReal.ofReal_mul hs0, ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound hms.aestronglyMeasurable 1 (Eventually.of_forall fun _ => by
        rw [Real.norm_of_nonneg (G_nonneg _)]; exact G_le_one _)) (Eventually.of_forall fun _ => G_nonneg _)]
  have hbd : ∀ s ∈ Ioc 1 (h * rexp T), ‖∫ v, s⁻¹ * G D E (s, tor (s • v)) ∂D.μ‖ ≤ 1 := fun s hs => by
    refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun v => ?_)).trans ?_
    · have hs0 : 0 ≤ s⁻¹ := inv_nonneg.mpr (by linarith [hs.1])
      rw [Real.norm_of_nonneg (mul_nonneg hs0 (G_nonneg _))]
      exact mul_le_one₀ (inv_le_one_of_one_le₀ hs.1.le) (G_nonneg _) (G_le_one _)
    · rw [one_mul]; exact p_lt_one.le
  have hnn : ∀ s ∈ Ioc 1 (h * rexp T), 0 ≤ ∫ v, s⁻¹ * G D E (s, tor (s • v)) ∂D.μ := fun s hs =>
    integral_nonneg fun v => mul_nonneg (inv_nonneg.mpr (by linarith [hs.1])) (G_nonneg _)
  have hR0 : 0 ≤ ∫ s in Ioc 1 (h * rexp T), ∫ v, s⁻¹ * G D E (s, tor (s • v)) ∂D.μ :=
    setIntegral_nonneg measurableSet_Ioc hnn
  have hint : IntegrableOn (fun s => ∫ v, s⁻¹ * G D E (s, tor (s • v)) ∂D.μ) (Ioc 1 (h * rexp T)) := by
    refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hbd))
    exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  rw [← ENNReal.ofReal_le_ofReal_iff hR0, intervalIntegral.integral_of_le hT,
    ofReal_integral_eq_lintegral_ofReal ((ii_a (measurable_a hE) a_nonneg (a_le_one hE) 1 T).1)
      (Eventually.of_forall fun s => a_nonneg s),
    ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hnn))]
  refine (transfer hE (by linarith) (Ioc 1 T) (Ioc 1 (h * rexp T)) measurableSet_Ioc measurableSet_Ioc ?_).trans ?_
  · intro x s hx hs hMs
    refine ⟨by linarith, ?_⟩
    have h1 : rexp (s + D.bd) ≤ rexp (T + D.bd) := Real.exp_le_exp.mpr (by linarith [hs.2])
    have h2 : 0 < D.h₁ := hx.trans_le (D.hle x)
    calc rexp (s + D.bd) * D.Hd x ≤ rexp (T + D.bd) * D.h₁ :=
          mul_le_mul h1 (D.hle x) hx.le (Real.exp_pos _).le
      _ = (D.h₁ * rexp D.bd) * rexp T := by rw [Real.exp_add]; ring
      _ ≤ h * rexp T := by gcongr; exact le_max_right _ _
  · rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ Ioc 1 (h * rexp T)
    · rw [indicator_of_mem (show s ∈ Ioi (0:ℝ) from by simp only [mem_Ioi]; linarith [hs.1]),
        indicator_of_mem hs, indicator_of_mem hs, hinner s hs]
    · rw [indicator_of_notMem hs]
      by_cases hs2 : s ∈ Ioi (0:ℝ)
      · rw [indicator_of_mem hs2, indicator_of_notMem hs]
      · rw [indicator_of_notMem hs2]

/-- **Invariant periodic sets of large height are null.** -/
theorem null (hE : D.Inv E M) (hM : D.bd + 1 < M) (hMC : D.bd + D.K * CP ι < M) : volume E = 0 := by
  obtain ⟨B, hB⟩ := finite_volume hE hM
  have ham := measurable_a hE
  set AA : ℝ≥0∞ := ∫⁻ s, ENNReal.ofReal (a D E s) with hAA
  have hAA1 : AA = ∫⁻ s in Ioi 1, ENNReal.ofReal (a D E s) := by
    rw [hAA, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioi (1:ℝ)
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs, a_zero hE (by simp only [mem_Ioi, not_lt] at hs; linarith), ENNReal.ofReal_zero]
  have hfin : AA ≠ ∞ := by
    have hio : IntegrableOn (a D E) (Ioi 1) := by
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop) (b := fun T : ℝ => T) B 1
        (fun T => (ii_a ham a_nonneg (a_le_one hE) 1 T).1) tendsto_id ?_
      filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
      refine le_trans (le_of_eq ?_) (hB T hT)
      refine intervalIntegral.integral_congr fun s _ => ?_
      exact Real.norm_of_nonneg (a_nonneg s)
    rw [hAA1, ← ofReal_integral_eq_lintegral_ofReal hio (Eventually.of_forall fun s => a_nonneg s)]
    exact ENNReal.ofReal_ne_top
  have hMb : 1 < M - D.bd := by linarith
  have hMb0 : 0 < M - D.bd := by linarith
  set q : ℝ := (M - D.bd)⁻¹ * (D.K * CP ι) with hq
  have hKC : 0 ≤ D.K * CP ι := mul_nonneg D.K0 CP_nonneg
  have hq1 : q < 1 := by rw [hq, inv_mul_lt_iff₀ hMb0]; linarith
  have hself : AA ≤ ENNReal.ofReal q * AA := by
    have h := transfer hE (by linarith) univ (Ici (M - D.bd)) MeasurableSet.univ measurableSet_Ici
      (fun x s _ _ h => by simp only [mem_Ici]; linarith)
    rw [Measure.restrict_univ] at h
    refine h.trans ?_
    rw [hAA, ← lintegral_const_mul _ ham.ennreal_ofReal]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun s => ?_)
    by_cases hs : s ∈ Ici (M - D.bd)
    · rw [indicator_of_mem hs, hq, ENNReal.ofReal_mul (inv_nonneg.mpr hMb0.le), mul_assoc]
      have hs1 : M - D.bd ≤ s := hs
      gcongr
      rw [ofReal_a hE]
      exact torus_mu mu_le D.K0 (by linarith) (fun x => ENNReal.ofReal (G D E (s, x)))
        ((measurable_G hE).comp measurable_prodMk_left).ennreal_ofReal
    · rw [indicator_of_notMem hs]; exact zero_le
  have hzero : AA = 0 := by
    by_contra hne
    have h1 : ENNReal.ofReal q * AA < 1 * AA := by
      refine ENNReal.mul_lt_mul_left hne hfin ?_
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hq1
    rw [one_mul] at h1
    exact absurd hself (not_le.mpr h1)
  -- from the unit cube to the whole space
  have hmE : Measurable (E.indicator (1 : (ι → ℝ) × ℝ → ℝ)) := measurable_one.indicator hE.meas
  have hcube : ∀ c : ι → ℝ, volume (E ∩ (cube c ×ˢ univ)) = 0 := by
    intro c
    have h1 : ∫⁻ s, ∫⁻ y in cube c, ENNReal.ofReal (E.indicator 1 (y, s + D.bd)) = 0 := by
      simp_rw [← ofReal_a_cube hE _ c]; exact hzero
    rw [lintegral_lintegral_swap ((hmE.comp (measurable_snd.prodMk
      (measurable_fst.add_const _))).ennreal_ofReal.aemeasurable)] at h1
    have h2 : ∀ y : ι → ℝ, ∫⁻ s, ENNReal.ofReal (E.indicator 1 (y, s + D.bd)) = volume (Prod.mk y ⁻¹' E) := by
      intro y
      rw [lintegral_add_right_eq_self (fun s => ENNReal.ofReal (E.indicator 1 (y, s))) D.bd,
        ← lintegral_indicator_one (measurable_prodMk_left hE.meas)]
      refine lintegral_congr fun s => ?_
      by_cases hs : (y, s) ∈ E
      · rw [indicator_of_mem hs, indicator_of_mem (show s ∈ Prod.mk y ⁻¹' E from hs)]; simp
      · rw [indicator_of_notMem hs, indicator_of_notMem (show s ∉ Prod.mk y ⁻¹' E from hs)]; simp
    simp_rw [h2] at h1
    rw [Measure.volume_eq_prod, Measure.prod_apply (hE.meas.inter ((measurableSet_cube c).prod MeasurableSet.univ)),
      ← h1, ← lintegral_indicator (measurableSet_cube c)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ cube c
    · rw [indicator_of_mem hy]; congr 1; ext s; simp [hy]
    · rw [indicator_of_notMem hy]
      have : Prod.mk y ⁻¹' (E ∩ cube c ×ˢ univ) = ∅ := by ext s; simp [hy]
      rw [this, measure_empty]
  have hcov : E ⊆ ⋃ κ : ι → ℤ, E ∩ (cube (fun i => (κ i : ℝ)) ×ˢ univ) := by
    intro z hz
    refine mem_iUnion.mpr ⟨fun i => ⌈z.1 i⌉ - 1, hz, ⟨fun i => ?_, mem_univ _⟩⟩
    have h1 := Int.ceil_lt_add_one (z.1 i)
    have h2 := Int.le_ceil (z.1 i)
    push_cast
    constructor <;> linarith
  exact measure_mono_null hcov (measure_iUnion_null fun κ => hcube _)

end Data

end ZorichMap
