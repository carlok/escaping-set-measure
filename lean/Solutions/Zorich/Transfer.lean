import Mathlib
import Solutions.Zorich.Equi2
import Solutions.Zorich.Recursion

/-! The transfer inequality. -/

open MeasureTheory Set Real Filter
open scoped BigOperators ENNReal Topology

attribute [local instance] instMeasureSpaceUnitAddCircle
  instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

namespace ZorichMap

variable {ι : Type*} [Fintype ι]

/-- The half-open cube with corner `a`. -/
def cube (a : ι → ℝ) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}

lemma measurableSet_cube (a : ι → ℝ) : MeasurableSet (cube a) := by
  have : cube a = Set.pi univ (fun i => Ioc (a i) (a i + 1)) := by ext; simp [cube]
  rw [this]; exact MeasurableSet.univ_pi fun i => measurableSet_Ioc

lemma lint_cube (f : UnitAddTorus ι → ℝ≥0∞) (a : ι → ℝ) :
    ∫⁻ x, f x = ∫⁻ x in cube a, f (tor x) := UnitAddTorus.lintegral_preimage f a

/-- A representative in the unit cube. -/
noncomputable def rep (x : UnitAddTorus ι) : ι → ℝ := (UnitAddTorus.measurableEquivPiIoc (0 : ι → ℝ) x).1

omit [Fintype ι] in
lemma measurable_rep : Measurable (rep : UnitAddTorus ι → ι → ℝ) :=
  measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (0 : ι → ℝ)).measurable

omit [Fintype ι] in
lemma tor_rep (x : UnitAddTorus ι) : tor (rep x) = x :=
  (UnitAddTorus.measurableEquivPiIoc (0 : ι → ℝ)).symm_apply_apply x

omit [Fintype ι] in
lemma tor_eq {y z : ι → ℝ} (h : tor y = tor z) : ∃ κ : ι → ℤ, y = z + fun i => (κ i : ℝ) := by
  have h1 : ∀ i, ∃ k : ℤ, y i = z i + k := by
    intro i
    have h2 : ((y i : ℝ) : UnitAddCircle) = ((z i : ℝ) : UnitAddCircle) := congrFun h i
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h2
    obtain ⟨n, hn⟩ := h2
    exact ⟨n, by simp at hn; linarith⟩
  choose κ hκ using h1
  exact ⟨κ, funext hκ⟩

/-- Logarithmic substitution. -/
lemma lint_exp {c : ℝ} (hc : 0 < c) (ψ : ℝ → ℝ≥0∞) :
    ∫⁻ t, ψ (rexp t * c) = ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal s⁻¹ * ψ s := by
  have himg : (fun t : ℝ => rexp t * c) '' univ = Ioi 0 := by
    rw [image_univ]
    ext s
    constructor
    · rintro ⟨t, rfl⟩; exact mul_pos (Real.exp_pos t) hc
    · intro hs
      have hs0 : 0 < s := hs
      exact ⟨Real.log (s / c), by simp only; rw [Real.exp_log (div_pos hs0 hc)]; field_simp⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := fun t : ℝ => rexp t * c)
    (f' := fun t => rexp t * c) MeasurableSet.univ
    (fun t _ => ((Real.hasDerivAt_exp t).mul_const c).hasDerivWithinAt)
    (fun t _ u _ htu => by
      simp only at htu
      exact Real.exp_injective (mul_right_cancel₀ hc.ne' htu))
    (fun s => ENNReal.ofReal s⁻¹ * ψ s)
  rw [himg] at h
  rw [h, Measure.restrict_univ]
  refine lintegral_congr fun t => ?_
  have hp : 0 < rexp t * c := mul_pos (Real.exp_pos t) hc
  rw [abs_of_pos hp, ← mul_assoc, ← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]

/-- The hypotheses on the map `(x,t) ↦ (eᵗ Hh x + b', eᵗ Hd x + bd)`. -/
structure Data (ι : Type*) [Fintype ι] where
  Hh : (ι → ℝ) → (ι → ℝ)
  Hd : (ι → ℝ) → ℝ
  mHh : Measurable Hh
  mHd : Measurable Hd
  b' : ι → ℝ
  bd : ℝ
  h₁ : ℝ
  hle : ∀ x, Hd x ≤ h₁
  K : ℝ
  K0 : 0 ≤ K
  dens : (volume.restrict (cube 0 ∩ {x | 0 < Hd x})).map (fun x => (Hd x)⁻¹ • Hh x)
    ≤ ENNReal.ofReal K • (volume.withDensity fun v : ι → ℝ => ENNReal.ofReal (W v))
  p1 : volume (cube 0 ∩ {x | 0 < Hd x}) < 1

namespace Data
variable (D : Data ι)

/-- The map. -/
noncomputable def f (z : (ι → ℝ) × ℝ) : (ι → ℝ) × ℝ :=
  (rexp z.2 • D.Hh z.1 + D.b', rexp z.2 * D.Hd z.1 + D.bd)

/-- The central projection. -/
noncomputable def V (x : ι → ℝ) : ι → ℝ := (D.Hd x)⁻¹ • D.Hh x

lemma measurable_V : Measurable D.V := D.mHd.inv.smul D.mHh

/-- The part of the cube where the image has positive height. -/
def Pp : Set (ι → ℝ) := cube 0 ∩ {x | 0 < D.Hd x}

lemma measurableSet_Pp : MeasurableSet D.Pp :=
  (measurableSet_cube 0).inter (measurableSet_lt measurable_const D.mHd)

/-- The projected measure. -/
noncomputable def μ : Measure (ι → ℝ) := (volume.restrict D.Pp).map D.V

lemma μ_univ : D.μ univ = volume D.Pp := by
  rw [μ, Measure.map_apply D.measurable_V MeasurableSet.univ]; simp

instance : IsFiniteMeasure D.μ := ⟨by rw [μ_univ]; exact D.p1.trans ENNReal.one_lt_top⟩

/-- Invariant sets. -/
structure Inv (E : Set ((ι → ℝ) × ℝ)) (M : ℝ) : Prop where
  meas : MeasurableSet E
  inv : ∀ z ∈ E, D.f z ∈ E
  per : ∀ x t, ∀ κ : ι → ℤ, (x, t) ∈ E → (x + (fun i => (κ i : ℝ)), t) ∈ E
  high : ∀ z ∈ E, M ≤ z.2

variable {D} {E : Set ((ι → ℝ) × ℝ)} {M : ℝ}

/-- The indicator of the slice of `E` at height `t`, on the torus. -/
noncomputable def g (E : Set ((ι → ℝ) × ℝ)) (p : ℝ × UnitAddTorus ι) : ℝ := E.indicator 1 (rep p.2, p.1)

lemma g_tor (hE : D.Inv E M) (t : ℝ) (y : ι → ℝ) : g E (t, tor y) = E.indicator 1 (y, t) := by
  obtain ⟨κ, hκ⟩ := tor_eq (tor_rep (tor y))
  have h : (rep (tor y), t) ∈ E ↔ (y, t) ∈ E := by
    constructor
    · intro h
      have h2 := hE.per _ t (-κ) h
      rw [hκ] at h2
      convert! h2 using 2
      ext i; simp
    · intro h
      rw [hκ]; exact hE.per y t κ h
  unfold g
  by_cases h1 : (y, t) ∈ E
  · rw [indicator_of_mem h1, indicator_of_mem (h.mpr h1)]; rfl
  · rw [indicator_of_notMem h1, indicator_of_notMem (fun h2 => h1 (h.mp h2))]

lemma measurable_g (hE : D.Inv E M) : Measurable (g E) :=
  ((measurable_one.indicator hE.meas)).comp ((measurable_rep.comp measurable_snd).prodMk measurable_fst)

omit [Fintype ι] in
lemma ind_nonneg (z : (ι → ℝ) × ℝ) : 0 ≤ E.indicator (1 : (ι → ℝ) × ℝ → ℝ) z :=
  indicator_nonneg (fun _ _ => zero_le_one) z
omit [Fintype ι] in
lemma ind_le_one (z : (ι → ℝ) × ℝ) : E.indicator (1 : (ι → ℝ) × ℝ → ℝ) z ≤ 1 :=
  indicator_le_self' (fun _ _ => zero_le_one) z

/-- The shifted indicator `G(s,x) = 1_E(x + b', s + bd)`. -/
noncomputable def G (D : Data ι) (E : Set ((ι → ℝ) × ℝ)) (p : ℝ × UnitAddTorus ι) : ℝ :=
  g E (p.1 + D.bd, p.2 + tor D.b')

lemma measurable_G (hE : D.Inv E M) : Measurable (G D E) :=
  (measurable_g hE).comp ((measurable_fst.add_const _).prodMk (measurable_snd.add_const _))

lemma G_tor (hE : D.Inv E M) (s : ℝ) (y : ι → ℝ) :
    G D E (s, tor y) = E.indicator 1 (y + D.b', s + D.bd) := by
  unfold G; simp only; rw [← tor_add, g_tor hE]

lemma G_nonneg (p : ℝ × UnitAddTorus ι) : 0 ≤ G D E p := ind_nonneg _
lemma G_le_one (p : ℝ × UnitAddTorus ι) : G D E p ≤ 1 := ind_le_one _

/-- The slice measure. -/
noncomputable def a (D : Data ι) (E : Set ((ι → ℝ) × ℝ)) (s : ℝ) : ℝ := ∫ x, G D E (s, x)

lemma measurable_a (hE : D.Inv E M) : Measurable (a D E) :=
  ((measurable_G hE).stronglyMeasurable.integral_prod_right').measurable

lemma integrable_G (hE : D.Inv E M) (s : ℝ) : Integrable (fun x => G D E (s, x)) :=
  Integrable.of_bound ((measurable_G hE).comp measurable_prodMk_left).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ => by rw [Real.norm_of_nonneg (G_nonneg _)]; exact G_le_one _)

lemma a_nonneg (s : ℝ) : 0 ≤ a D E s := integral_nonneg fun _ => G_nonneg _

lemma a_le_one (hE : D.Inv E M) (s : ℝ) : a D E s ≤ 1 := by
  calc a D E s ≤ ∫ _x : UnitAddTorus ι, (1:ℝ) := integral_mono (integrable_G hE s) (integrable_const _) (fun _ => G_le_one _)
    _ = 1 := by simp

lemma ofReal_a (hE : D.Inv E M) (s : ℝ) : ENNReal.ofReal (a D E s) = ∫⁻ x, ENNReal.ofReal (G D E (s, x)) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_G hE s) (Filter.Eventually.of_forall fun _ => G_nonneg _)

lemma a_zero (hE : D.Inv E M) {s : ℝ} (hs : s + D.bd < M) : a D E s = 0 := by
  unfold a
  have : ∀ x, G D E (s, x) = 0 := fun _ => by
    unfold G g
    exact indicator_of_notMem (fun h => absurd (hE.high _ h) (by simpa using hs)) _
  simp [this]

/-- The slices of `E` in the unit cube. -/
lemma ofReal_a_cube (hE : D.Inv E M) (s : ℝ) (c : ι → ℝ) :
    ENNReal.ofReal (a D E s) = ∫⁻ y in cube c, ENNReal.ofReal (E.indicator 1 (y, s + D.bd)) := by
  rw [ofReal_a hE]
  have h1 : ∫⁻ x, ENNReal.ofReal (G D E (s, x)) = ∫⁻ x, ENNReal.ofReal (g E (s + D.bd, x)) :=
    lintegral_add_right_eq_self (fun x => ENNReal.ofReal (g E (s + D.bd, x))) (tor D.b')
  rw [h1, lint_cube _ c]
  simp_rw [g_tor hE]

lemma measurable_Gtor (hE : D.Inv E M) : Measurable (fun p : ℝ × (ι → ℝ) => G D E (p.1, tor (p.1 • p.2))) := by
  have h1 : Measurable (fun p : ℝ × (ι → ℝ) => p.1 • p.2) := measurable_fst.smul measurable_snd
  have h2 : Measurable (fun p : ℝ × (ι → ℝ) => (p.1, tor (p.1 • p.2))) :=
    measurable_fst.prodMk (continuous_tor.measurable.comp h1)
  exact (measurable_G hE).comp h2

lemma measurable_Phi (hE : D.Inv E M) {T' : Set ℝ} (hT' : MeasurableSet T') :
    Measurable (fun p : (ι → ℝ) × ℝ =>
      T'.indicator (fun s => ENNReal.ofReal (G D E (s, tor (s • D.V p.1)))) p.2) := by
  have h0 : Measurable (fun p : (ι → ℝ) × ℝ => (p.2, D.V p.1)) :=
    measurable_snd.prodMk (D.measurable_V.comp measurable_fst)
  have h1 := ((measurable_Gtor hE).comp h0).ennreal_ofReal
  exact h1.indicator (measurable_snd hT')

/-- **Transfer.** -/
lemma transfer (hE : D.Inv E M) (hM : D.bd < M) (T T' : Set ℝ) (hT : MeasurableSet T) (hT' : MeasurableSet T')
    (h : ∀ x s, 0 < D.Hd x → s ∈ T → M ≤ rexp (s + D.bd) * D.Hd x + D.bd → rexp (s + D.bd) * D.Hd x ∈ T') :
    ∫⁻ s in T, ENNReal.ofReal (a D E s)
      ≤ ∫⁻ s in Ioi (0:ℝ), T'.indicator (fun s => ENNReal.ofReal s⁻¹ *
          ∫⁻ v, ENNReal.ofReal (G D E (s, tor (s • v))) ∂D.μ) s := by
  have hmE : Measurable (E.indicator (1 : (ι → ℝ) × ℝ → ℝ)) := measurable_one.indicator hE.meas
  have hGp := measurable_Gtor hE
  set Φ : (ι → ℝ) → ℝ → ℝ≥0∞ := fun x s => T'.indicator (fun s => ENNReal.ofReal (G D E (s, tor (s • D.V x)))) s with hΦ
  have hΦm : Measurable (fun p : (ι → ℝ) × ℝ => Φ p.1 p.2) := measurable_Phi hE hT'
  calc ∫⁻ s in T, ENNReal.ofReal (a D E s)
      = ∫⁻ s in T, ∫⁻ y in cube 0, ENNReal.ofReal (E.indicator 1 (y, s + D.bd)) := by
        refine lintegral_congr fun s => ofReal_a_cube hE s 0
    _ = ∫⁻ y in cube 0, ∫⁻ s in T, ENNReal.ofReal (E.indicator 1 (y, s + D.bd)) := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (hmE.comp (measurable_snd.prodMk (measurable_fst.add_const _))).ennreal_ofReal
    _ ≤ ∫⁻ y in cube 0, D.Pp.indicator (fun y => ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal s⁻¹ * Φ y s) y := by
        refine setLIntegral_mono' (measurableSet_cube 0) fun y hy => ?_
        by_cases hpos : 0 < D.Hd y
        · rw [indicator_of_mem (show y ∈ D.Pp from ⟨hy, hpos⟩)]
          have hc : 0 < rexp D.bd * D.Hd y := by positivity
          rw [← lint_exp hc (Φ y)]
          refine (setLIntegral_mono' hT fun s hs => ?_).trans (setLIntegral_le_lintegral _ _)
          have hs' : rexp s * (rexp D.bd * D.Hd y) = rexp (s + D.bd) * D.Hd y := by rw [Real.exp_add]; ring
          rw [hs']
          by_cases hin : (y, s + D.bd) ∈ E
          · have hf := hE.inv _ hin
            have hhigh := hE.high _ hf
            have hmem := h y s hpos hs hhigh
            simp only [hΦ]
            rw [indicator_of_mem hmem, G_tor hE]
            have heq : ((rexp (s + D.bd) * D.Hd y) • D.V y + D.b', rexp (s + D.bd) * D.Hd y + D.bd) = D.f (y, s + D.bd) := by
              unfold f V
              rw [smul_smul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
            rw [heq, indicator_of_mem hf, indicator_of_mem hin]; rfl
          · rw [indicator_of_notMem hin]; simp
        · have hz : ∀ s, E.indicator (1 : (ι → ℝ) × ℝ → ℝ) (y, s + D.bd) = 0 := by
            intro s
            refine indicator_of_notMem (fun hin => ?_) _
            have h1 := hE.high _ (hE.inv _ hin)
            simp only [f] at h1
            push Not at hpos
            have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (s + D.bd)).le hpos
            linarith
          simp [hz]
    _ ≤ ∫⁻ y in D.Pp, ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal s⁻¹ * Φ y s := by
        rw [← lintegral_indicator D.measurableSet_Pp]
        exact setLIntegral_le_lintegral _ _
    _ = ∫⁻ s in Ioi (0:ℝ), ∫⁻ y in D.Pp, ENNReal.ofReal s⁻¹ * Φ y s := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (ENNReal.measurable_ofReal.comp measurable_snd.inv).mul hΦm
    _ = _ := by
        refine lintegral_congr fun s => ?_
        have hm3 : Measurable (fun y => Φ y s) := hΦm.comp measurable_prodMk_right
        rw [lintegral_const_mul _ hm3]
        by_cases hs : s ∈ T'
        · rw [indicator_of_mem hs]
          congr 1
          have hm2 : Measurable (fun v : ι → ℝ => ENNReal.ofReal (G D E (s, tor (s • v)))) :=
            (hGp.comp measurable_prodMk_left).ennreal_ofReal
          rw [μ, lintegral_map hm2 D.measurable_V]
          simp only [hΦ, indicator_of_mem hs]
        · rw [indicator_of_notMem hs]
          simp only [hΦ, indicator_of_notMem hs]; simp

end Data

end ZorichMap
