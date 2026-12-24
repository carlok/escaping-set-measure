import Mathlib
import Definitions.Def_ZorichMap
import Solutions.Zorich.Density

/-! Zorich maps and their structure on the period box. -/

open MeasureTheory Set Real Filter
open scoped BigOperators ENNReal Topology NNReal

namespace ZorichMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma conjd_conjd (w : (ι → ℝ) × ℝ) : reflHeight (reflHeight w) = w := by simp [reflHeight]
omit [Fintype ι] [DecidableEq ι] in
lemma conjd_smul (c : ℝ) (w : (ι → ℝ) × ℝ) : reflHeight (c • w) = c • reflHeight w := by
  ext <;> simp [reflHeight]
omit [DecidableEq ι] in
lemma N_conjd (w : (ι → ℝ) × ℝ) : N (reflHeight w) = N w := by simp [N, reflHeight]

omit [Fintype ι] in
lemma reflAt_reflAt (i : ι) (c : ℝ) (x : ι → ℝ) : reflAt i c (reflAt i c x) = x := by
  ext j; by_cases hj : j = i
  · subst hj; simp [reflAt]
  · simp [reflAt, hj]

omit [Fintype ι] in
lemma continuous_reflAt (i : ι) (c : ℝ) : Continuous (reflAt i c) := by
  unfold reflAt; fun_prop

lemma mp_reflAt (i : ι) (c : ℝ) : MeasurePreserving (reflAt i c) (volume : Measure (ι → ℝ)) volume := by
  have h1 : reflAt i c = fun x j => (if j = i then (fun y : ℝ => 2 * c - y) else id) (x j) := by
    ext x j; by_cases hj : j = i
    · subst hj; simp [reflAt]
    · simp [reflAt, hj]
  rw [h1]
  refine volume_preserving_pi (fun j => ?_)
  by_cases hj : j = i
  · simp only [hj, if_true]; exact Measure.measurePreserving_sub_left volume (2 * c)
  · simp only [hj, if_false]; exact MeasurePreserving.id _

lemma volume_preimage_reflAt (i : ι) (c : ℝ) (A : Set (ι → ℝ)) : volume (reflAt i c ⁻¹' A) = volume A := by
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.ofInvolutive (reflAt i c) (reflAt_reflAt i c)
    (continuous_reflAt i c).measurable
  have he : MeasurePreserving e volume volume := mp_reflAt i c
  exact he.measure_preimage_equiv A

/-- The period box `[-ρ, 3ρ]^ι`. -/
def Bx (ι : Type*) (ρ : ℝ) : Set (ι → ℝ) := {x | ∀ i, -ρ ≤ x i ∧ x i ≤ 3 * ρ}

/-- Folding: a property of sets which holds for the cube and passes from `A` to the union of `A` with
its mirror image holds for the period box. -/
lemma fold_induction {ρ : ℝ} (hρ : 0 < ρ) (P : Set (ι → ℝ) → Prop) (h0 : P (cubeQ ι ρ))
    (hs : ∀ i A, P A → P (A ∪ reflAt i ρ ⁻¹' A)) : P (Bx ι ρ) := by
  have key : ∀ s : Finset ι, P {x | (∀ i ∈ s, -ρ ≤ x i ∧ x i ≤ 3 * ρ) ∧ ∀ i, i ∉ s → |x i| ≤ ρ} := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [cubeQ] using h0
    | insert i s hi ih =>
      convert! hs i _ ih using 1
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_preimage, Finset.mem_insert, forall_eq_or_imp, not_or, and_imp]
      have hr : ∀ j, j ≠ i → reflAt i ρ x j = x j := fun j hj => by simp [reflAt, hj]
      have hri : reflAt i ρ x i = 2 * ρ - x i := by simp [reflAt]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases le_total (x i) ρ with hle | hle
        · left
          refine ⟨h2, fun j hj => ?_⟩
          by_cases hji : j = i
          · rw [hji, abs_le]; exact ⟨h1.1, hle⟩
          · exact h3 j hji hj
        · right
          refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · have hji : j ≠ i := fun h => hi (h ▸ hj)
            rw [hr j hji]; exact h2 j hj
          · by_cases hji : j = i
            · rw [hji, hri, abs_le]; constructor <;> linarith [h1.2]
            · rw [hr j hji]; exact h3 j hji hj
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have h3 := abs_le.mp (h2 i hi)
          exact ⟨⟨⟨h3.1, by linarith [h3.2]⟩, h1⟩, fun j _ hj => h2 j hj⟩
        · have h3 := h2 i hi
          rw [hri, abs_le] at h3
          refine ⟨⟨⟨by linarith [h3.2], by linarith [h3.1]⟩, fun j hj => ?_⟩, fun j hji hj => ?_⟩
          · have hji : j ≠ i := fun h => hi (h ▸ hj)
            rw [← hr j hji]; exact h1 j hj
          · rw [← hr j hji]; exact h2 j hj
  have h := key Finset.univ
  convert! h using 1
  ext x; simp [Bx]

namespace IsZorichMap
variable {ρ : ℝ} {h : (ι → ℝ) → (ι → ℝ) × ℝ} {F : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ} (hF : IsZorichMap ρ h F)
include hF

lemma N_h {x : ι → ℝ} (hx : x ∈ cubeQ ι ρ) : N (h x) = 1 := by
  have h1 : h x ∈ h '' cubeQ ι ρ := mem_image_of_mem h hx
  rw [hF.image] at h1
  unfold N sq; rw [h1.1, Real.sqrt_one]

lemma F_refl (i : ι) (x : ι → ℝ) (t : ℝ) : F (x, t) = reflHeight (F (reflAt i ρ x, t)) := by
  rw [hF.refl_pos, conjd_conjd]

/-- Periodicity. -/
lemma periodic (κ : ι → ℤ) (x : ι → ℝ) (t : ℝ) : F (x + fun i => 4 * ρ * (κ i : ℝ), t) = F (x, t) := by
  let S : AddSubgroup (ι → ℤ) :=
    { carrier := {κ | ∀ x t, F (x + fun i => 4 * ρ * (κ i : ℝ), t) = F (x, t)}
      zero_mem' := fun x t => by
        have : (x + fun i => 4 * ρ * (((0 : ι → ℤ) i : ℤ) : ℝ)) = x := by ext; simp
        rw [this]
      add_mem' := fun {a b} ha hb x t => by
        have : (x + fun i => 4 * ρ * (((a + b) i : ℤ) : ℝ))
            = (x + fun i => 4 * ρ * (a i : ℝ)) + fun i => 4 * ρ * (b i : ℝ) := by
          ext i; simp; ring
        rw [this, hb, ha]
      neg_mem' := fun {a} ha x t => by
        have h1 := ha (x + fun i => 4 * ρ * (((-a) i : ℤ) : ℝ)) t
        have : (x + fun i => 4 * ρ * (((-a) i : ℤ) : ℝ)) + (fun i => 4 * ρ * (a i : ℝ)) = x := by
          ext i; simp
        rw [this] at h1; exact h1.symm }
  have hsingle : ∀ i, Pi.single i (1:ℤ) ∈ S := by
    intro i x t
    have h1 : (x + fun j => 4 * ρ * ((Pi.single i (1:ℤ) : ι → ℤ) j : ℝ)) = reflAt i ρ (reflAt i (-ρ) x) := by
      ext j; by_cases hj : j = i
      · subst hj; simp [reflAt]; ring
      · simp [reflAt, hj]
    rw [h1, hF.refl_pos, hF.refl_neg, conjd_conjd]
  have hκ : κ ∈ S := by
    have h2 : κ = ∑ i, κ i • Pi.single i (1:ℤ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [h2]
    exact S.sum_mem fun i _ => S.zsmul_mem (hsingle i) _
  exact hκ x t

/-- Every point is congruent to one in the period box. -/
lemma exists_box (x : ι → ℝ) : ∃ κ : ι → ℤ, (x + fun i => 4 * ρ * (κ i : ℝ)) ∈ Bx ι ρ := by
  have hρ := hF.ρ_pos
  refine ⟨fun i => -⌊(x i + ρ) / (4 * ρ)⌋, fun i => ?_⟩
  have h1 := Int.floor_le ((x i + ρ) / (4 * ρ))
  have h2 := Int.lt_floor_add_one ((x i + ρ) / (4 * ρ))
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  simp only [Pi.add_apply]; push_cast
  constructor <;> nlinarith

lemma homog_box : ∀ x ∈ Bx ι ρ, ∀ t, F (x, t) = rexp t • F (x, 0) ∧ N (F (x, 0)) = 1 := by
  refine fold_induction hF.ρ_pos (fun A => ∀ x ∈ A, ∀ t, F (x, t) = rexp t • F (x, 0) ∧ N (F (x, 0)) = 1) ?_ ?_
  · intro x hx t
    rw [hF.beam x hx t, hF.beam x hx 0, Real.exp_zero, one_smul]
    exact ⟨rfl, hF.N_h hx⟩
  · rintro i A hA x (hx | hx) t
    · exact hA x hx t
    · obtain ⟨h1, h2⟩ := hA _ hx t
      rw [hF.F_refl i x t, hF.F_refl i x 0, h1, conjd_smul, N_conjd]
      exact ⟨rfl, h2⟩

/-- `F(x,t) = eᵗ F(x,0)` everywhere. -/
lemma homog (x : ι → ℝ) (t : ℝ) : F (x, t) = rexp t • F (x, 0) := by
  obtain ⟨κ, hκ⟩ := hF.exists_box x
  rw [← hF.periodic κ x t, ← hF.periodic κ x 0]
  exact (hF.homog_box _ hκ t).1

lemma N_F (x : ι → ℝ) (t : ℝ) : N (F (x, t)) = rexp t := by
  obtain ⟨κ, hκ⟩ := hF.exists_box x
  rw [hF.homog x t, ← hF.periodic κ x 0, N_smul, (hF.homog_box _ hκ t).2, mul_one, abs_of_pos (Real.exp_pos _)]

lemma continuousOn_h : ContinuousOn h (cubeQ ι ρ) := by
  obtain ⟨L, hL⟩ := hF.upper
  refine LipschitzOnWith.continuousOn (K := Real.toNNReal L) (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  refine (hL x hx y hy).trans ?_
  gcongr; exact Real.le_coe_toNNReal L

omit hF [DecidableEq ι] [Fintype ι] in
lemma isClosed_Qc : IsClosed (cubeQ ι ρ) := by
  have : cubeQ ι ρ = ⋂ i, {x : ι → ℝ | |x i| ≤ ρ} := by ext; simp [cubeQ]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

lemma continuousOn_box : IsClosed (Bx ι ρ) ∧ ContinuousOn (fun x => F (x, 0)) (Bx ι ρ) := by
  refine fold_induction hF.ρ_pos (fun A => IsClosed A ∧ ContinuousOn (fun x => F (x, 0)) A) ?_ ?_
  · refine ⟨isClosed_Qc, hF.continuousOn_h.congr fun x hx => ?_⟩
    rw [hF.beam x hx 0, Real.exp_zero, one_smul]
  · rintro i A ⟨hA1, hA2⟩
    have h1 : IsClosed (reflAt i ρ ⁻¹' A) := hA1.preimage (continuous_reflAt i ρ)
    refine ⟨hA1.union h1, hA2.union_of_isClosed ?_ hA1 h1⟩
    have h2 : ContinuousOn (fun x => F (reflAt i ρ x, 0)) (reflAt i ρ ⁻¹' A) :=
      hA2.comp (continuous_reflAt i ρ).continuousOn (fun x hx => hx)
    have h3 : Continuous (reflHeight : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ) := by unfold reflHeight; fun_prop
    refine (h3.comp_continuousOn h2).congr fun x _ => ?_
    exact hF.F_refl i x 0

/-- Reflection in the hyperplane of height zero, as a linear equivalence. -/
noncomputable def conjL (ι : Type*) [Fintype ι] : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ (ι → ℝ)).prodCongr (ContinuousLinearEquiv.neg ℝ)

omit hF [DecidableEq ι] in
lemma conjL_apply (w : (ι → ℝ) × ℝ) : conjL ι w = reflHeight w := rfl

/-- The density bound on the period box, for `A ∘ F` with `A` linear and invertible. -/
lemma density_box (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Set (ι → ℝ), MeasurableSet X →
      volume {x ∈ Bx ι ρ | (A (F (x, 0))).2 ≠ 0 ∧ (A (F (x, 0))).2⁻¹ • (A (F (x, 0))).1 ∈ X}
        ≤ ENNReal.ofReal K * ∫⁻ v in X, ENNReal.ofReal (W v) := by
  revert A
  refine fold_induction hF.ρ_pos (fun B => ∀ A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ),
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Set (ι → ℝ), MeasurableSet X →
      volume {x ∈ B | (A (F (x, 0))).2 ≠ 0 ∧ (A (F (x, 0))).2⁻¹ • (A (F (x, 0))).1 ∈ X}
        ≤ ENNReal.ofReal K * ∫⁻ v in X, ENNReal.ofReal (W v)) ?_ ?_
  · intro A
    obtain ⟨c, hc, hlow⟩ := hF.lower
    obtain ⟨K, hK, hK2⟩ := density_cell (cubeQ ι ρ) h hc hlow (fun x hx => hF.N_h hx) A
    refine ⟨K, hK, fun X hX => le_trans (measure_mono ?_) (hK2 X hX)⟩
    rintro x ⟨hx, h1, h2⟩
    rw [hF.beam x hx 0, Real.exp_zero, one_smul] at h1 h2
    exact ⟨hx, h1, h2⟩
  · intro i B hB A
    obtain ⟨K, hK, hK2⟩ := hB A
    obtain ⟨K', hK', hK2'⟩ := hB ((conjL ι).trans A)
    refine ⟨K + K', by positivity, fun X hX => ?_⟩
    have hsub : {x ∈ B ∪ reflAt i ρ ⁻¹' B | (A (F (x, 0))).2 ≠ 0 ∧ (A (F (x, 0))).2⁻¹ • (A (F (x, 0))).1 ∈ X}
        ⊆ {x ∈ B | (A (F (x, 0))).2 ≠ 0 ∧ (A (F (x, 0))).2⁻¹ • (A (F (x, 0))).1 ∈ X}
          ∪ reflAt i ρ ⁻¹' {x ∈ B | (((conjL ι).trans A) (F (x, 0))).2 ≠ 0 ∧
              (((conjL ι).trans A) (F (x, 0))).2⁻¹ • (((conjL ι).trans A) (F (x, 0))).1 ∈ X} := by
      rintro x ⟨hx | hx, h1, h2⟩
      · exact Or.inl ⟨hx, h1, h2⟩
      · right
        have e : ((conjL ι).trans A) (F (reflAt i ρ x, 0)) = A (F (x, 0)) := by
          rw [ContinuousLinearEquiv.trans_apply, conjL_apply, ← hF.F_refl]
        exact ⟨hx, by rw [e]; exact h1, by rw [e]; exact h2⟩
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal K * (∫⁻ v in X, ENNReal.ofReal (W v)) + ENNReal.ofReal K' * ∫⁻ v in X, ENNReal.ofReal (W v) := by
          rw [volume_preimage_reflAt]
          exact add_le_add (hK2 X hX) (hK2' X hX)
      _ = _ := by rw [ENNReal.ofReal_add hK hK', add_mul]

/-- `F(·,0)` maps the period box onto the unit sphere. -/
lemma exists_preimage [Nonempty ι] {w : (ι → ℝ) × ℝ} (hw : (∑ i, w.1 i ^ 2) + w.2 ^ 2 = 1) :
    ∃ x ∈ Bx ι ρ, F (x, 0) = w := by
  have hρ := hF.ρ_pos
  have hbeam : ∀ x ∈ cubeQ ι ρ, F (x, 0) = h x := fun x hx => by rw [hF.beam x hx 0, Real.exp_zero, one_smul]
  rcases le_total 0 w.2 with h0 | h0
  · obtain ⟨x, hx, hxw⟩ : w ∈ h '' cubeQ ι ρ := by rw [hF.image]; exact ⟨hw, h0⟩
    refine ⟨x, fun i => ?_, by rw [hbeam x hx, hxw]⟩
    have := abs_le.mp (hx i); constructor <;> linarith [this.1, this.2]
  · obtain ⟨x, hx, hxw⟩ : reflHeight w ∈ h '' cubeQ ι ρ := by
      rw [hF.image]; exact ⟨by simpa [reflHeight] using hw, by simpa [reflHeight] using h0⟩
    obtain ⟨i0⟩ := ‹Nonempty ι›
    refine ⟨reflAt i0 ρ x, fun i => ?_, by rw [hF.refl_pos, hbeam x hx, hxw, conjd_conjd]⟩
    have := abs_le.mp (hx i)
    by_cases hi : i = i0
    · subst hi; simp only [reflAt, Function.update_self]; constructor <;> linarith [this.1, this.2]
    · simp only [reflAt, Function.update_of_ne hi]; constructor <;> linarith [this.1, this.2]

/-- Preimages of null sets are null. -/
lemma null_preimage {Z : Set ((ι → ℝ) × ℝ)} (hZ : volume Z = 0) : volume (F ⁻¹' Z) = 0 := by
  have hhaar : (volume : Measure ((ι → ℝ) × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hbox : ∀ Z : Set ((ι → ℝ) × ℝ), volume Z = 0 → volume {z : (ι → ℝ) × ℝ | z.1 ∈ Bx ι ρ ∧ F z ∈ Z} = 0 := by
    refine fold_induction hF.ρ_pos (fun A => ∀ Z : Set ((ι → ℝ) × ℝ), volume Z = 0 →
      volume {z : (ι → ℝ) × ℝ | z.1 ∈ A ∧ F z ∈ Z} = 0) ?_ ?_
    · intro Z hZ
      obtain ⟨c, hc, hlow⟩ := hF.lower
      refine measure_mono_null ?_ (null_cell (cubeQ ι ρ) h hc hlow (fun x hx => hF.N_h hx) hZ)
      rintro ⟨x, t⟩ ⟨hx, h1⟩
      rw [hF.beam x hx t] at h1
      exact ⟨hx, h1⟩
    · intro i A hA Z hZ
      have hZc : volume (reflHeight ⁻¹' Z) = 0 := by
        have h1 : MeasurePreserving (Prod.map id (fun t : ℝ => -t)) (volume : Measure ((ι → ℝ) × ℝ)) volume := by
          rw [Measure.volume_eq_prod]
          exact (MeasurePreserving.id _).prod (Measure.measurePreserving_neg volume)
        exact h1.quasiMeasurePreserving.preimage_null hZ
      have h2 : MeasurePreserving (Prod.map (reflAt i ρ) id) (volume : Measure ((ι → ℝ) × ℝ)) volume := by
        rw [Measure.volume_eq_prod]
        exact (mp_reflAt i ρ).prod (MeasurePreserving.id _)
      refine measure_mono_null ?_ (measure_union_null (hA Z hZ) (h2.quasiMeasurePreserving.preimage_null (hA _ hZc)))
      rintro ⟨x, t⟩ ⟨hx | hx, h1⟩
      · exact Or.inl ⟨hx, h1⟩
      · right
        refine ⟨hx, ?_⟩
        show reflHeight (F (reflAt i ρ x, t)) ∈ Z
        rw [← hF.F_refl]; exact h1
  have hcov : F ⁻¹' Z ⊆ ⋃ κ : ι → ℤ, (fun z : (ι → ℝ) × ℝ => z + (fun i => 4 * ρ * (κ i : ℝ), 0)) ⁻¹'
      {z | z.1 ∈ Bx ι ρ ∧ F z ∈ Z} := by
    rintro ⟨x, t⟩ hz
    obtain ⟨κ, hκ⟩ := hF.exists_box x
    refine mem_iUnion.mpr ⟨κ, ?_⟩
    show (x + fun i => 4 * ρ * (κ i : ℝ)) ∈ Bx ι ρ ∧ F (x + (fun i => 4 * ρ * (κ i : ℝ)), t + 0) ∈ Z
    rw [add_zero, hF.periodic κ x t]
    exact ⟨hκ, hz⟩
  refine measure_mono_null hcov (measure_iUnion_null fun κ => ?_)
  rw [measure_preimage_add_right]; exact hbox Z hZ

end IsZorichMap

end ZorichMap
