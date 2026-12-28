import Mathlib
import Solutions.Zorich.Main
import Solutions.Zorich.ZorichMap

/-! Zorich maps: almost every orbit returns to a fixed ball, and the escaping set is null. -/

open MeasureTheory Set Real Filter
open scoped BigOperators ENNReal Topology NNReal

namespace ZorichMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace IsZorichMap
variable {ρ : ℝ} {h : (ι → ℝ) → (ι → ℝ) × ℝ} {F : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ} (hF : IsZorichMap ρ h F)
include hF

/-- The affine change of variable from the unit cube to the period box. -/
def aff (ρ : ℝ) (y : ι → ℝ) : ι → ℝ := fun i => 4 * ρ * y i - ρ

omit hF [Fintype ι] [DecidableEq ι] in
lemma continuous_aff : Continuous (aff ρ : (ι → ℝ) → ι → ℝ) := by unfold aff; fun_prop

lemma aff_periodic (κ : ι → ℤ) (y : ι → ℝ) (t : ℝ) :
    F (aff ρ (y + fun i => (κ i : ℝ)), t) = F (aff ρ y, t) := by
  rw [← hF.periodic κ (aff ρ y) t]
  congr 2; ext i; simp [aff]; ring

lemma aff_mem_box {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) : aff ρ y ∈ Bx ι ρ := fun i => by
  have hρ := hF.ρ_pos
  obtain ⟨h1, h2⟩ := hy i
  unfold aff; constructor <;> nlinarith

lemma measurable_aff_F : Measurable (fun y : ι → ℝ => F (aff ρ y, 0)) := by
  classical
  have h1 : (fun y : ι → ℝ => F (aff ρ y, 0))
      = (Bx ι ρ).piecewise (fun x => F (x, 0)) (fun _ => 0) ∘ aff ρ ∘ (fun y i => Int.fract (y i)) := by
    ext1 y
    have h2 : aff ρ (fun i => Int.fract (y i)) ∈ Bx ι ρ :=
      hF.aff_mem_box fun i => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    simp only [Function.comp_apply, piecewise_eq_of_mem _ _ _ h2]
    rw [← hF.aff_periodic (fun i => ⌊y i⌋) (fun i => Int.fract (y i)) 0]
    congr 3; ext i; simp [Int.fract_add_floor]
  rw [h1]
  obtain ⟨hc, hco⟩ := hF.continuousOn_box
  refine (hco.measurable_piecewise continuousOn_const hc.measurableSet).comp (continuous_aff.measurable.comp ?_)
  exact Measurable.of_eval fun i => measurable_fract.comp (measurable_pi_apply i)

omit hF [DecidableEq ι] in
lemma abs_snd_le_N (w : (ι → ℝ) × ℝ) : |w.2| ≤ N w := by
  rw [← Real.norm_eq_abs]; exact (norm_snd_le w).trans (norm_le_N w)

/-- There is a non-empty open subset of the unit cube on which the height of `A F` is negative. -/
lemma exists_neg [Nonempty ι] (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) :
    ∃ O : Set (ι → ℝ), IsOpen O ∧ O.Nonempty ∧ O ⊆ cube 0 ∩ {y | (A (F (aff ρ y, 0))).2 < 0} := by
  have hρ := hF.ρ_pos
  set U : Set (ι → ℝ) := Set.pi univ (fun _ => Ioo (0:ℝ) 1) with hU
  have hUo : IsOpen U := isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
  have hUb : ∀ y ∈ U, aff ρ y ∈ Bx ι ρ := fun y hy => hF.aff_mem_box fun i =>
    ⟨(hy i (mem_univ i)).1.le, (hy i (mem_univ i)).2.le⟩
  have hφ : Continuous (fun w : (ι → ℝ) × ℝ => (A w).2) := continuous_snd.comp A.continuous
  have hcont : ContinuousOn (fun y : ι → ℝ => (A (F (aff ρ y, 0))).2) U :=
    hφ.comp_continuousOn (hF.continuousOn_box.2.comp continuous_aff.continuousOn hUb)
  refine ⟨U ∩ (fun y : ι → ℝ => (A (F (aff ρ y, 0))).2) ⁻¹' Iio 0, hcont.isOpen_inter_preimage hUo isOpen_Iio, ?_, ?_⟩
  · -- a point of the unit sphere whose image under `A` has negative height
    set v : (ι → ℝ) × ℝ := A.symm (0, -1) with hv
    have hv0 : N v ≠ 0 := by
      intro h0
      have h1 : v = 0 := by
        have := norm_le_N v; rw [h0] at this; exact norm_le_zero_iff.mp this
      have h2 : A v = (0, -1) := by rw [hv, ContinuousLinearEquiv.apply_symm_apply]
      rw [h1, map_zero] at h2
      have := congrArg Prod.snd h2; simp at this
    have hvpos : 0 < N v := lt_of_le_of_ne (N_nonneg v) (Ne.symm hv0)
    set w : (ι → ℝ) × ℝ := (N v)⁻¹ • v with hw
    have hw1 : (∑ i, w.1 i ^ 2) + w.2 ^ 2 = 1 := by
      have h1 : N w = 1 := by rw [hw, N_smul, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hv0]
      unfold N at h1
      rwa [Real.sqrt_eq_one] at h1
    have hwneg : (A w).2 < 0 := by
      rw [hw, map_smul, hv, ContinuousLinearEquiv.apply_symm_apply]
      simp only [Prod.smul_snd, smul_eq_mul, mul_neg, mul_one]
      exact neg_neg_of_pos (inv_pos.mpr hvpos)
    obtain ⟨x0, hx0, hx0w⟩ := hF.exists_preimage hw1
    -- move it to the interior of the period box
    set xθ : ℝ → ι → ℝ := fun θ i => ρ + θ * (x0 i - ρ) with hxθ
    have hxθc : Continuous xθ := by simp only [hxθ]; fun_prop
    have hxθb : ∀ θ ∈ Icc (0:ℝ) 1, xθ θ ∈ Bx ι ρ := fun θ hθ i => by
      obtain ⟨h1, h2⟩ := hx0 i
      obtain ⟨h3, h4⟩ := hθ
      simp only [hxθ]; constructor <;> nlinarith
    have hpath : ContinuousOn (fun θ : ℝ => (A (F (xθ θ, 0))).2) (Icc 0 1) :=
      hφ.comp_continuousOn (hF.continuousOn_box.2.comp hxθc.continuousOn hxθb)
    have h1 : Tendsto (fun θ : ℝ => (A (F (xθ θ, 0))).2) (𝓝[Ioo 0 1] 1) (𝓝 (A w).2) := by
      have h2 := (hpath 1 (by simp)).tendsto
      have h3 : xθ 1 = x0 := by ext i; simp [hxθ]
      simp only [h3, hx0w] at h2
      exact h2.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have hne : (𝓝[Ioo (0:ℝ) 1] 1).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]; simp
    obtain ⟨θ, hθ1, hθ⟩ := ((h1.eventually (gt_mem_nhds hwneg)).and self_mem_nhdsWithin).exists
    have hy : aff ρ (fun i => (xθ θ i + ρ) / (4 * ρ)) = xθ θ := by ext i; simp only [aff]; field_simp; ring
    refine ⟨fun i => (xθ θ i + ρ) / (4 * ρ), fun i _ => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hx0 i
      obtain ⟨e3, e4⟩ := hθ
      refine ⟨div_pos ?_ (by positivity), ?_⟩
      · simp only [hxθ]; nlinarith
      · rw [div_lt_one (by positivity)]; simp only [hxθ]; nlinarith
    · simp only [mem_preimage, hy, mem_Iio]; exact hθ1
  · rintro y ⟨hy, hy2⟩
    refine ⟨fun i => ?_, hy2⟩
    have := hy i (mem_univ i)
    simp only [Pi.zero_apply, zero_add]; exact ⟨this.1, this.2.le⟩

/-- The data attached to `A F + b`, after the change of variable. -/
lemma exists_data [Nonempty ι] (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) (b : (ι → ℝ) × ℝ) :
    ∃ D : Data ι, (∀ y, D.Hh y = (4 * ρ)⁻¹ • (A (F (aff ρ y, 0))).1) ∧ (∀ y, D.Hd y = (A (F (aff ρ y, 0))).2) ∧
      D.b' = (fun i => (4 * ρ)⁻¹ * (b.1 i + ρ)) ∧ D.bd = b.2 := by
  have hρ := hF.ρ_pos
  have h4 : 0 < 4 * ρ := by positivity
  set A' : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ) := A.trans
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 (4 * ρ)⁻¹ (inv_ne_zero h4.ne'))).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ)) with hA'
  have hA1 : ∀ w, (A' w).1 = (4 * ρ)⁻¹ • (A w).1 := fun w => rfl
  have hA2 : ∀ w, (A' w).2 = (A w).2 := fun w => rfl
  obtain ⟨K, hK, hK2⟩ := hF.density_box A'
  obtain ⟨R, hR0, hR⟩ := N_linear_le A
  have hm := A.continuous.measurable.comp hF.measurable_aff_F
  have hHd : Measurable (fun y : ι → ℝ => (A (F (aff ρ y, 0))).2) := hm.snd
  have hHh : Measurable (fun y : ι → ℝ => (4 * ρ)⁻¹ • (A (F (aff ρ y, 0))).1) := hm.fst.const_smul (4 * ρ)⁻¹
  set c : ℝ := |((4 * ρ) ^ Fintype.card ι)⁻¹| with hc
  have hvol : ∀ S : Set (ι → ℝ), volume (aff ρ ⁻¹' S) = ENNReal.ofReal c * volume S := by
    intro S
    have h1 : (aff ρ : (ι → ℝ) → ι → ℝ) ⁻¹' S = (fun y : ι → ℝ => (4 * ρ) • y) ⁻¹' ((fun x : ι → ℝ => x + fun _ => -ρ) ⁻¹' S) := by
      ext y; simp only [mem_preimage]
      have : aff ρ y = (4 * ρ) • y + fun _ => -ρ := by ext i; simp [aff]; ring
      rw [this]
    rw [h1, Measure.addHaar_preimage_smul _ h4.ne', measure_preimage_add_right, Module.finrank_fintype_fun_eq_card]
  refine ⟨{ Hh := fun y => (4 * ρ)⁻¹ • (A (F (aff ρ y, 0))).1
            Hd := fun y => (A (F (aff ρ y, 0))).2
            mHh := hHh
            mHd := hHd
            b' := fun i => (4 * ρ)⁻¹ * (b.1 i + ρ)
            bd := b.2
            h₁ := R
            hle := fun y => ?_
            K := c * K
            K0 := mul_nonneg (abs_nonneg _) hK
            dens := ?_
            p1 := ?_ }, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  · have h1 := hR (F (aff ρ y, 0))
    rw [hF.N_F, Real.exp_zero, mul_one] at h1
    exact (le_abs_self _).trans ((abs_snd_le_N _).trans h1)
  · refine Measure.le_iff.mpr fun X hX => ?_
    have hq : Measurable (fun y : ι → ℝ =>
        ((A (F (aff ρ y, 0))).2)⁻¹ • ((4 * ρ)⁻¹ • (A (F (aff ρ y, 0))).1)) := hHd.inv.smul hHh
    rw [Measure.map_apply hq hX, Measure.smul_apply, withDensity_apply _ hX, smul_eq_mul,
      Measure.restrict_apply (hq hX), ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
    refine le_trans (measure_mono ?_) ((hvol _).le.trans (mul_le_mul_right (hK2 X hX) _))
    rintro y ⟨hy1, hy2, hy3⟩
    have hpos : 0 < (A (F (aff ρ y, 0))).2 := hy3
    refine ⟨hF.aff_mem_box fun i => ?_, by rw [hA2]; exact hpos.ne', ?_⟩
    · have := hy2 i; simp only [Pi.zero_apply, zero_add] at this; exact ⟨this.1.le, this.2⟩
    · rw [hA1, hA2]; exact hy1
  · obtain ⟨O, hO, hOne, hOs⟩ := hF.exists_neg A
    have h1 : volume (cube (0 : ι → ℝ)) = 1 := by
      have : cube (0 : ι → ℝ) = Set.pi univ (fun i => Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)) := by ext; simp [cube]
      rw [this, Real.volume_pi_Ioc]; simp
    have h2 : 0 < volume O := hO.measure_pos volume hOne
    have hdis : Disjoint (cube (0 : ι → ℝ) ∩ {y | 0 < (A (F (aff ρ y, 0))).2}) O := by
      rw [Set.disjoint_left]
      rintro y ⟨_, hy⟩ hyO
      have h3 : (A (F (aff ρ y, 0))).2 < 0 := (hOs hyO).2
      have h4 : 0 < (A (F (aff ρ y, 0))).2 := hy
      linarith
    have h3 : volume (cube (0 : ι → ℝ) ∩ {y | 0 < (A (F (aff ρ y, 0))).2}) + volume O ≤ 1 := by
      rw [← measure_union hdis hO.measurableSet, ← h1]
      exact measure_mono (union_subset inter_subset_left fun y hy => (hOs hy).1)
    have hfin : volume (cube (0 : ι → ℝ) ∩ {y | 0 < (A (F (aff ρ y, 0))).2}) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans h3)
    exact lt_of_lt_of_le (ENNReal.lt_add_right hfin h2.ne') h3

/-- The points whose whole orbit under `A F + b` stays above the height `M` form a null set, if `M` exceeds the height
of `b` by a constant which does not depend on `b`. -/
theorem exists_null_high [Nonempty ι] (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) :
    ∃ c₀ : ℝ, ∀ (b : (ι → ℝ) × ℝ) (M : ℝ), b.2 + c₀ < M →
      volume {z : (ι → ℝ) × ℝ | ∀ k : ℕ, M ≤ ((fun w => A (F w) + b)^[k] z).2} = 0 := by
  have hρ := hF.ρ_pos
  have h4 : 0 < 4 * ρ := by positivity
  have hhaar : (volume : Measure ((ι → ℝ) × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨D₀, hD1', hD2', -, -⟩ := hF.exists_data A 0
  refine ⟨max 1 (D₀.K * CP ι), fun b M hM => ?_⟩
  set D : Data ι := { D₀ with b' := fun i => (4 * ρ)⁻¹ * (b.1 i + ρ), bd := b.2 } with hD
  have hD1 : ∀ y, D.Hh y = (4 * ρ)⁻¹ • (A (F (aff ρ y, 0))).1 := hD1'
  have hD2 : ∀ y, D.Hd y = (A (F (aff ρ y, 0))).2 := hD2'
  have hD3 : D.b' = (fun i => (4 * ρ)⁻¹ * (b.1 i + ρ)) := rfl
  have hD4 : D.bd = b.2 := rfl
  set f : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ := fun w => A (F w) + b with hf
  set S : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ := fun z => (aff ρ z.1, z.2) with hS
  have hconj : ∀ z, S (D.f z) = f (S z) := by
    rintro ⟨y, t⟩
    simp only [hS, hf, Data.f]
    rw [hF.homog (aff ρ y) t, hD1, hD2, hD3, hD4, map_smul]
    refine Prod.ext ?_ ?_
    · ext i
      simp only [aff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.smul_fst]
      field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have hiter : ∀ k z, S (D.f^[k] z) = f^[k] (S z) := fun k z => (Function.Semiconj.iterate_right (f := S) hconj k) z
  have hM1 : D.bd + 1 < M := by have := le_max_left 1 (D₀.K * CP ι); rw [hD4]; linarith
  have hM2 : D.bd + D.K * CP ι < M := by
    have h1 := le_max_right 1 (D₀.K * CP ι)
    have h2 : D.K = D₀.K := rfl
    rw [hD4, h2]; linarith
  set E : Set ((ι → ℝ) × ℝ) := {z | ∀ k : ℕ, M ≤ (D.f^[k] z).2} with hE
  have hfm : Measurable D.f := by
    unfold Data.f
    refine Measurable.prodMk ?_ ?_
    · exact ((Real.measurable_exp.comp measurable_snd).smul (D.mHh.comp measurable_fst)).add_const _
    · exact ((Real.measurable_exp.comp measurable_snd).mul (D.mHd.comp measurable_fst)).add_const _
  have hInv : D.Inv E M :=
    { meas := by
        have : E = ⋂ k : ℕ, {z | M ≤ (D.f^[k] z).2} := by ext; simp [hE]
        rw [this]
        exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (measurable_snd.comp (hfm.iterate k))
      inv := fun z hz k => by rw [← Function.iterate_succ_apply]; exact hz (k + 1)
      per := fun x t κ hz k => by
        cases k with
        | zero => exact hz 0
        | succ k =>
          have h1 : D.f (x + (fun i => (κ i : ℝ)), t) = D.f (x, t) := by
            unfold Data.f; simp only [hD1, hD2, hF.aff_periodic]
          rw [Function.iterate_succ_apply, h1, ← Function.iterate_succ_apply]; exact hz (k + 1)
      high := fun z hz => hz 0 }
  have hnull : volume E = 0 := Data.null hInv hM1 hM2
  -- back to the original coordinates
  set E' : Set ((ι → ℝ) × ℝ) := {z | ∀ k : ℕ, M ≤ (f^[k] z).2} with hE'
  have hSE : S ⁻¹' E' = E := by
    ext z
    have : ∀ k, (f^[k] (S z)).2 = (D.f^[k] z).2 := fun k => by rw [← hiter]
    simp only [hE', hE, mem_preimage, mem_ofPred_eq, this]
  have hSr : ∀ z, S ((fun i => (4 * ρ)⁻¹ * (z.1 i + ρ)), z.2) = z := fun z => by
    refine Prod.ext ?_ rfl
    ext i; simp only [hS, aff]; field_simp; ring
  have hE'0 : volume E' = 0 := by
    have h1 : volume (aff ρ ⁻¹' (univ : Set (ι → ℝ))) = volume (univ : Set (ι → ℝ)) := by simp
    -- `E'` is the preimage of `E` under the inverse affine map
    have h2 : E' = (Prod.map (fun x : ι → ℝ => (4 * ρ)⁻¹ • (x + fun _ => ρ)) id) ⁻¹' E := by
      rw [← hSE]
      ext z
      have h3 : S (Prod.map (fun x : ι → ℝ => (4 * ρ)⁻¹ • (x + fun _ => ρ)) id z) = z := hSr z
      simp only [mem_preimage, h3]
    rw [h2]
    have h5 : Measure.QuasiMeasurePreserving (fun x : ι → ℝ => (4 * ρ)⁻¹ • (x + fun _ => ρ)) volume volume := by
      refine (Measure.quasiMeasurePreserving_smul (volume : Measure (ι → ℝ)) (inv_ne_zero h4.ne')).comp ?_
      exact (measurePreserving_add_right volume (fun _ : ι => ρ)).quasiMeasurePreserving
    have h6 : Measure.QuasiMeasurePreserving (Prod.map (fun x : ι → ℝ => (4 * ρ)⁻¹ • (x + fun _ => ρ)) (id : ℝ → ℝ))
        (volume : Measure ((ι → ℝ) × ℝ)) volume := by
      rw [Measure.volume_eq_prod]
      exact MeasureTheory.QuasiMeasurePreserving.prodMap h5 (Measure.QuasiMeasurePreserving.id _)
    exact MeasureTheory.QuasiMeasurePreserving.preimage_null h6 hnull
  exact hE'0

/-- Preimages of null sets under `A F + b` are null sets. -/
lemma null_preimage_linear (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) (b : (ι → ℝ) × ℝ) (Z : Set ((ι → ℝ) × ℝ))
    (hZ : volume Z = 0) : volume ((fun w => A (F w) + b) ⁻¹' Z) = 0 := by
  have hhaar : (volume : Measure ((ι → ℝ) × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have h1 : (fun w => A (F w) + b) ⁻¹' Z = F ⁻¹' (A ⁻¹' ((fun w => w + b) ⁻¹' Z)) := rfl
  rw [h1]
  refine hF.null_preimage ?_
  rw [Measure.addHaar_preimage_continuousLinearEquiv, measure_preimage_add_right, hZ, mul_zero]

/-- Almost every orbit of `A F + b` comes below the height `M` infinitely often. -/
lemma ae_low (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) (b : (ι → ℝ) × ℝ) {M : ℝ}
    (h0 : volume {z : (ι → ℝ) × ℝ | ∀ k : ℕ, M ≤ ((fun w => A (F w) + b)^[k] z).2} = 0) :
    ∀ᵐ z : (ι → ℝ) × ℝ, ∀ k : ℕ, ∃ j, ((fun w => A (F w) + b)^[j + k] z).2 < M := by
  set f : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ := fun w => A (F w) + b with hf
  set E' : Set ((ι → ℝ) × ℝ) := {z | ∀ k : ℕ, M ≤ (f^[k] z).2} with hE'
  have hall : ∀ k : ℕ, volume (f^[k] ⁻¹' E') = 0 := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have : f^[k + 1] ⁻¹' E' = f ⁻¹' (f^[k] ⁻¹' E') := by ext z; simp only [mem_preimage, Function.iterate_succ_apply]
      rw [this]; exact hF.null_preimage_linear A b _ ih
  have hae : ∀ᵐ z : (ι → ℝ) × ℝ, ∀ k : ℕ, f^[k] z ∉ E' := ae_all_iff.mpr fun k => by
    rw [ae_iff]
    have h1 : {a | ¬ f^[k] a ∉ E'} = f^[k] ⁻¹' E' := by ext a; simp only [mem_ofPred_eq, not_not, mem_preimage]
    rw [h1]; exact hall k
  filter_upwards [hae] with z hz k
  have h1 := hz k
  simp only [hE', mem_ofPred_eq, not_forall, not_le] at h1
  obtain ⟨j, hj⟩ := h1
  rw [← Function.iterate_add_apply] at hj
  exact ⟨j, hj⟩

/-- **Theorem (Zorich maps).** Let `F` be a Zorich map of `ℝ^ι × ℝ`, `A` an invertible linear map and `b` a vector.
There is `R` such that almost every orbit of `z ↦ A (F z) + b` returns infinitely often to the ball of radius `R`. -/
theorem recurrent_linear [Nonempty ι] (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) (b : (ι → ℝ) × ℝ) :
    ∃ R : ℝ, ∀ᵐ z : (ι → ℝ) × ℝ, ∃ᶠ k in atTop, ‖(fun w => A (F w) + b)^[k] z‖ ≤ R := by
  obtain ⟨c₀, hc₀⟩ := hF.exists_null_high A
  set M : ℝ := b.2 + c₀ + 1 with hM
  set f : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ := fun w => A (F w) + b with hf
  refine ⟨‖(A : ((ι → ℝ) × ℝ) →L[ℝ] ((ι → ℝ) × ℝ))‖ * rexp M + ‖b‖, ?_⟩
  filter_upwards [hF.ae_low A b (hc₀ b M (by linarith))] with z hz
  rw [frequently_atTop]
  intro k
  obtain ⟨j, hj⟩ := hz k
  refine ⟨j + k + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply']
  set w := f^[j + k] z with hw
  have h2 : ‖F w‖ ≤ rexp M := by
    refine (norm_le_N _).trans ?_
    have h3 := hF.N_F w.1 w.2
    rw [Prod.mk.eta] at h3
    rw [h3]; exact Real.exp_le_exp.mpr hj.le
  calc ‖f w‖ ≤ ‖A (F w)‖ + ‖b‖ := norm_add_le _ _
    _ ≤ ‖(A : ((ι → ℝ) × ℝ) →L[ℝ] ((ι → ℝ) × ℝ))‖ * ‖F w‖ + ‖b‖ := by
        gcongr; exact (A : ((ι → ℝ) × ℝ) →L[ℝ] ((ι → ℝ) × ℝ)).le_opNorm _
    _ ≤ _ := by gcongr

/-- The escaping set of `A F + b` has measure zero, for every invertible linear map `A`. -/
theorem escaping_null_linear [Nonempty ι] (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) (b : (ι → ℝ) × ℝ) :
    volume {z : (ι → ℝ) × ℝ | Tendsto (fun k => ‖(fun w => A (F w) + b)^[k] z‖) atTop atTop} = 0 := by
  obtain ⟨R, hR⟩ := hF.recurrent_linear A b
  refine measure_mono_null ?_ (ae_iff.mp hR)
  intro z hz hfreq
  have h1 := (tendsto_atTop.mp hz) (R + 1)
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually h1).exists
  linarith

/-- The case of a real factor: recurrence. -/
theorem recurrent [Nonempty ι] {l : ℝ} (hl : l ≠ 0) (b : (ι → ℝ) × ℝ) :
    ∃ R : ℝ, ∀ᵐ z : (ι → ℝ) × ℝ, ∃ᶠ k in atTop, ‖(fun w => l • F w + b)^[k] z‖ ≤ R :=
  hF.recurrent_linear (ContinuousLinearEquiv.smulLeft (Units.mk0 l hl)) b

/-- **The escaping set of a Zorich map has measure zero.** -/
theorem escaping_null [Nonempty ι] {l : ℝ} (hl : l ≠ 0) (b : (ι → ℝ) × ℝ) :
    volume {z : (ι → ℝ) × ℝ | Tendsto (fun k => ‖(fun w => l • F w + b)^[k] z‖) atTop atTop} = 0 :=
  hF.escaping_null_linear (ContinuousLinearEquiv.smulLeft (Units.mk0 l hl)) b

end IsZorichMap

end ZorichMap
