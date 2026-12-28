import Mathlib
import Solutions.Zorich.Sieve

/-! The projected measure of a bi-Lipschitz parametrisation of (part of) the sphere has density at most
a multiple of `W`. -/

open MeasureTheory Set Real Filter
open scoped BigOperators ENNReal Topology NNReal

namespace ZorichMap

variable {ι : Type*} [Fintype ι]

/-- The Euclidean norm on `(ι → ℝ) × ℝ`. -/
noncomputable def N (w : (ι → ℝ) × ℝ) : ℝ := √(sq w.1 + w.2 ^ 2)

/-- `N` as a norm in a Euclidean space. -/
noncomputable def toE (w : (ι → ℝ) × ℝ) : EuclideanSpace ℝ (Option ι) :=
  WithLp.toLp 2 (fun o : Option ι => o.elim w.2 w.1)

lemma N_eq (w : (ι → ℝ) × ℝ) : N w = ‖toE w‖ := by
  unfold N toE
  rw [EuclideanSpace.norm_eq, Fintype.sum_option]
  simp [sq, add_comm]

omit [Fintype ι] in
lemma toE_sub (w z : (ι → ℝ) × ℝ) : toE (w - z) = toE w - toE z := by
  unfold toE; ext o; cases o <;> simp
omit [Fintype ι] in
lemma toE_smul (c : ℝ) (w : (ι → ℝ) × ℝ) : toE (c • w) = c • toE w := by
  unfold toE; ext o; cases o <;> simp

lemma N_nonneg (w : (ι → ℝ) × ℝ) : 0 ≤ N w := Real.sqrt_nonneg _
lemma N_smul (c : ℝ) (w : (ι → ℝ) × ℝ) : N (c • w) = |c| * N w := by
  rw [N_eq, N_eq, toE_smul, norm_smul, Real.norm_eq_abs]
lemma N_sub_le (w z : (ι → ℝ) × ℝ) : N (w - z) ≤ N w + N z := by
  rw [N_eq, N_eq, N_eq, toE_sub]; exact norm_sub_le _ _
lemma abs_N_sub_le (w z : (ι → ℝ) × ℝ) : |N w - N z| ≤ N (w - z) := by
  rw [N_eq, N_eq, N_eq, toE_sub]; exact abs_norm_sub_norm_le _ _

lemma norm_le_N (w : (ι → ℝ) × ℝ) : ‖w‖ ≤ N w := by
  have h1 := norm_sq_le_sq w.1
  have h2 := sq_nonneg' w.1
  refine max_le ?_ ?_
  · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg w.2])
  · refine Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs]; linarith

lemma sq_le_norm (v : ι → ℝ) : sq v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  unfold sq
  calc ∑ i, v i ^ 2 ≤ ∑ _i : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs, ← Real.norm_eq_abs]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = _ := by simp

lemma N_le_norm (w : (ι → ℝ) × ℝ) : N w ≤ √(Fintype.card ι + 1) * ‖w‖ := by
  unfold N
  rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have h1 := sq_le_norm w.1
  have h2 : ‖w.1‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le w) 2
  have h3 : w.2 ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le w) 2
  have h4 : (0:ℝ) ≤ Fintype.card ι := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h4]

/-- Scaling in `lintegral`. -/
lemma lint_scale {r : ℝ} (hr : r ≠ 0) (F : (ι → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w, F (r⁻¹ • w) = ENNReal.ofReal (|r| ^ Fintype.card ι) * ∫⁻ v, F v := by
  have h := Measure.map_addHaar_smul (volume : Measure (ι → ℝ)) (inv_ne_zero hr)
  rw [← lintegral_map hF (measurable_const_smul r⁻¹), h, lintegral_smul_measure, smul_eq_mul]
  congr 2
  rw [Module.finrank_fintype_fun_eq_card, inv_pow, inv_inv, abs_pow]

/-- Lipschitz images and Lebesgue measure. -/
lemma volume_image_le {f : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ} {s : Set ((ι → ℝ) × ℝ)} {L : ℝ≥0}
    (h : LipschitzOnWith L f s) :
    volume (f '' s) ≤ (L : ℝ≥0∞) ^ (Fintype.card ι + 1) * volume s := by
  set d := Module.finrank ℝ ((ι → ℝ) × ℝ) with hd
  have hdc : d = Fintype.card ι + 1 := by simp [hd]
  have hhaar : (volume : Measure ((ι → ℝ) × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (volume : Measure ((ι → ℝ) × ℝ)) = c • (Measure.hausdorffMeasure (d : ℝ)) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have h1 := h.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity)
  rw [hc, Measure.smul_apply, Measure.smul_apply, ← hdc]
  rw [ENNReal.rpow_natCast] at h1
  calc c • Measure.hausdorffMeasure (d : ℝ) (f '' s)
      ≤ c • ((L : ℝ≥0∞) ^ d * Measure.hausdorffMeasure (d : ℝ) s) := by gcongr
    _ = _ := by rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]; ring

/-- The part of the cone over `X` in the ball of radius `r`. -/
def Zc (r : ℝ) (X : Set (ι → ℝ)) : Set ((ι → ℝ) × ℝ) :=
  {w | w.2 ≠ 0 ∧ w.2⁻¹ • w.1 ∈ X ∧ N w ≤ r}

lemma N_cone {w : (ι → ℝ) × ℝ} (hw : w.2 ≠ 0) : |w.2| * √(1 + sq (w.2⁻¹ • w.1)) = N w := by
  have h1 : sq (w.2⁻¹ • w.1) = (w.2⁻¹) ^ 2 * sq w.1 := by
    unfold sq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h0 := sq_nonneg' w.1
  rw [h1, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
  unfold N; congr 1; field_simp; ring

lemma W_eq (v : ι → ℝ) : ((√(1 + sq v))⁻¹) ^ (Fintype.card ι + 1) = W v := by
  have h0 := sq_nonneg' v
  have h1 : 0 < 1 + sq v := by positivity
  unfold W
  rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1.le, one_div (1 + sq v),
    Real.inv_rpow h1.le]
  congr 2; unfold hd; push_cast; ring

/-- The volume of the region over `X`. -/
lemma volume_Zc {r : ℝ} (hr : 0 ≤ r) {X : Set (ι → ℝ)} (hX : MeasurableSet X) :
    volume (Zc r X) ≤ ENNReal.ofReal (2 * r ^ (Fintype.card ι + 1)) * ∫⁻ v in X, ENNReal.ofReal (W v) := by
  set n := Fintype.card ι with hn
  set D : Set (ℝ × (ι → ℝ)) := {p | p.2 ∈ X ∧ |p.1| * √(1 + sq p.2) ≤ r} with hD
  set F : ℝ × (ι → ℝ) → ℝ≥0∞ := D.indicator 1 with hF
  have hsqm : Measurable (sq : (ι → ℝ) → ℝ) := continuous_sq.measurable
  have hDm : MeasurableSet D := by
    refine (measurable_snd hX).inter (measurableSet_le (measurable_fst.abs.mul (Measurable.sqrt ?_)) measurable_const)
    exact measurable_const.add (hsqm.comp measurable_snd)
  have hFm : Measurable F := measurable_one.indicator hDm
  have hFs : ∀ s, Measurable (fun v => F (s, v)) := fun s => hFm.comp measurable_prodMk_left
  set F0 : ℝ × (ι → ℝ) → ℝ≥0∞ := {p | p.1 ≠ 0}.indicator (fun p => F (p.1, p.1⁻¹ • p.2)) with hF0
  have hF0m : Measurable F0 :=
    (hFm.comp (measurable_fst.prodMk (measurable_fst.inv.smul measurable_snd))).indicator
      (measurable_fst (measurableSet_singleton (0:ℝ)).compl)
  have hle : volume (Zc r X) ≤ ∫⁻ s, ∫⁻ w, F0 (s, w) := by
    rw [lintegral_lintegral_swap (f := fun (s : ℝ) (w : ι → ℝ) => F0 (s, w)) hF0m.aemeasurable]
    have hm2 : Measurable (fun z : (ι → ℝ) × ℝ => F0 (z.2, z.1)) := hF0m.comp measurable_swap
    rw [← lintegral_prod (fun z : (ι → ℝ) × ℝ => F0 (z.2, z.1)) hm2.aemeasurable, ← Measure.volume_eq_prod]
    calc volume (Zc r X) = ∫⁻ _z in Zc r X, 1 := by simp
      _ ≤ ∫⁻ z in Zc r X, F0 (z.2, z.1) := by
          refine setLIntegral_mono hm2 fun z hz => ?_
          obtain ⟨h1, h2, h3⟩ := hz
          have h4 : (z.2, z.2⁻¹ • z.1) ∈ D := ⟨h2, by simp only; rw [N_cone h1]; exact h3⟩
          rw [hF0, indicator_of_mem (show (z.2, z.1) ∈ {p : ℝ × (ι → ℝ) | p.1 ≠ 0} from h1), hF,
            indicator_of_mem h4]
          rfl
      _ ≤ _ := setLIntegral_le_lintegral _ _
  refine hle.trans ?_
  have hstep : ∀ s : ℝ, ∫⁻ w, F0 (s, w) ≤ ENNReal.ofReal (|s| ^ n) * ∫⁻ v, F (s, v) := by
    intro s
    by_cases hs : s ≠ 0
    · rw [← lint_scale hs (fun v => F (s, v)) (hFs s)]
      refine lintegral_mono fun w => ?_
      rw [hF0, indicator_of_mem (show (s, w) ∈ {p : ℝ × (ι → ℝ) | p.1 ≠ 0} from hs)]
    · have : ∀ w, F0 (s, w) = 0 := fun w =>
        indicator_of_notMem (show (s, w) ∉ {p : ℝ × (ι → ℝ) | p.1 ≠ 0} from hs) _
      rw [lintegral_congr this, lintegral_zero]; exact zero_le
  have hpm : Measurable (fun s : ℝ => ENNReal.ofReal (|s| ^ n)) := by fun_prop
  calc ∫⁻ s, ∫⁻ w, F0 (s, w)
      ≤ ∫⁻ s, ENNReal.ofReal (|s| ^ n) * ∫⁻ v, F (s, v) := lintegral_mono hstep
    _ = ∫⁻ s, ∫⁻ v, ENNReal.ofReal (|s| ^ n) * F (s, v) := by
        refine lintegral_congr fun s => ?_
        rw [lintegral_const_mul _ (hFs s)]
    _ = ∫⁻ v, ∫⁻ s, ENNReal.ofReal (|s| ^ n) * F (s, v) := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (hpm.comp measurable_fst).mul hFm
    _ ≤ ∫⁻ v, X.indicator (fun v => ENNReal.ofReal (2 * r ^ (n + 1)) * ENNReal.ofReal (W v)) v := by
        refine lintegral_mono fun v => ?_
        by_cases hv : v ∈ X
        · rw [indicator_of_mem hv]
          have h0 := sq_nonneg' v
          have hsq : 0 < √(1 + sq v) := Real.sqrt_pos.mpr (by positivity)
          set c : ℝ := r * (√(1 + sq v))⁻¹ with hc
          have hc0 : 0 ≤ c := by positivity
          calc ∫⁻ s, ENNReal.ofReal (|s| ^ n) * F (s, v)
              ≤ ∫⁻ s, (Icc (-c) c).indicator (fun _ => ENNReal.ofReal (c ^ n)) s := by
                refine lintegral_mono fun s => ?_
                by_cases hs : (s, v) ∈ D
                · have hs2 : |s| ≤ c := by rw [hc, ← div_eq_mul_inv, le_div_iff₀ hsq]; exact hs.2
                  rw [hF, indicator_of_mem hs, indicator_of_mem (show s ∈ Icc (-c) c from abs_le.mp hs2)]
                  simp only [Pi.one_apply, mul_one]
                  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hs2 _)
                · rw [hF, indicator_of_notMem hs, mul_zero]
                  exact zero_le
            _ = ENNReal.ofReal (c ^ n) * ENNReal.ofReal (2 * c) := by
                rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
                congr 2; ring
            _ = _ := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← W_eq v]
                congr 1; rw [hc, ← hn]; simp only [mul_pow, pow_succ]; ring
        · rw [indicator_of_notMem hv]
          have : ∀ s, F (s, v) = 0 := fun s => indicator_of_notMem (show (s, v) ∉ D from fun h => hv h.1) _
          simp [this]
    _ = _ := by
        have hWm : Measurable (fun v : ι → ℝ => ENNReal.ofReal (W v)) :=
          ENNReal.measurable_ofReal.comp continuous_W.measurable
        rw [lintegral_indicator hX, lintegral_const_mul _ hWm]

/-- Linear maps are bounded for `N`. -/
lemma N_linear_le (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ w, N (A w) ≤ R * N w := by
  refine ⟨√(Fintype.card ι + 1) * ‖(A : ((ι → ℝ) × ℝ) →L[ℝ] ((ι → ℝ) × ℝ))‖, by positivity, fun w => ?_⟩
  calc N (A w) ≤ √(Fintype.card ι + 1) * ‖A w‖ := N_le_norm _
    _ ≤ √(Fintype.card ι + 1) * (‖(A : ((ι → ℝ) × ℝ) →L[ℝ] ((ι → ℝ) × ℝ))‖ * ‖w‖) := by
        gcongr; exact (A : ((ι → ℝ) × ℝ) →L[ℝ] ((ι → ℝ) × ℝ)).le_opNorm w
    _ ≤ √(Fintype.card ι + 1) * (‖(A : ((ι → ℝ) × ℝ) →L[ℝ] ((ι → ℝ) × ℝ))‖ * N w) := by
        gcongr; exact norm_le_N w
    _ = _ := by ring

/-- On `Q × (0,1]` the map `(x,t) ↦ eᵗ h x` expands distances up to a constant. -/
lemma expand_cell (Q : Set (ι → ℝ)) (h : (ι → ℝ) → (ι → ℝ) × ℝ) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x ∈ Q, ∀ y ∈ Q, c * ‖x - y‖ ≤ ‖h x - h y‖) (hN : ∀ x ∈ Q, N (h x) = 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ Q ×ˢ Ioc (0:ℝ) 1, ∀ w ∈ Q ×ˢ Ioc (0:ℝ) 1,
      ‖z - w‖ ≤ L * ‖rexp z.2 • h z.1 - rexp w.2 • h w.1‖ := by
  set n := Fintype.card ι with hn
  set r : ℝ := √(n + 1) with hr
  have hr1 : 1 ≤ r := by rw [hr, Real.one_le_sqrt]; have : (0:ℝ) ≤ n := by positivity
                         linarith
  have hr0 : 0 < r := by linarith
  set L : ℝ := max (2 * r / c) r with hL
  have hL0 : 0 ≤ L := hr0.le.trans (le_max_right _ _)
  set Ψ : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ := fun z => rexp z.2 • h z.1 with hΨ
  -- `Ψ` expands distances
  refine ⟨L, hL0, ?_⟩
  have hexp : ∀ z ∈ Q ×ˢ Ioc (0:ℝ) 1, ∀ w ∈ Q ×ˢ Ioc (0:ℝ) 1, ‖z - w‖ ≤ L * ‖Ψ z - Ψ w‖ := by
    intro z hz w hw
    have hNz : N (Ψ z) = rexp z.2 := by
      simp only [hΨ]; rw [N_smul, hN _ hz.1, mul_one, abs_of_pos (Real.exp_pos _)]
    have hNw : N (Ψ w) = rexp w.2 := by
      simp only [hΨ]; rw [N_smul, hN _ hw.1, mul_one, abs_of_pos (Real.exp_pos _)]
    set δ := N (Ψ z - Ψ w) with hδ
    have hδr : δ ≤ r * ‖Ψ z - Ψ w‖ := N_le_norm _
    have h1 : |rexp z.2 - rexp w.2| ≤ δ := by rw [← hNz, ← hNw]; exact abs_N_sub_le _ _
    have h2 : |z.2 - w.2| ≤ |rexp z.2 - rexp w.2| := by
      have hmono : ∀ u v : ℝ, 0 < v → v ≤ u → u - v ≤ rexp u - rexp v := by
        intro u v hv huv
        have e1 := Real.add_one_le_exp (u - v)
        have e2 : rexp u = rexp (u - v) * rexp v := by rw [← Real.exp_add]; congr 1; ring
        have e3 : 1 ≤ rexp v := Real.one_le_exp hv.le
        rw [e2]; nlinarith
      rcases le_total w.2 z.2 with hle | hle
      · have := hmono _ _ hw.2.1 hle
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact this
      · have := hmono _ _ hz.2.1 hle
        rw [abs_sub_comm, abs_sub_comm (rexp z.2), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact this
    have h3 : N (h z.1 - h w.1) ≤ 2 * δ := by
      have e1 : rexp z.2 • (h z.1 - h w.1) = (Ψ z - Ψ w) - (rexp z.2 - rexp w.2) • h w.1 := by
        simp only [hΨ]; module
      have e2 : rexp z.2 * N (h z.1 - h w.1) ≤ δ + δ := by
        calc rexp z.2 * N (h z.1 - h w.1) = N (rexp z.2 • (h z.1 - h w.1)) := by
              rw [N_smul, abs_of_pos (Real.exp_pos _)]
          _ ≤ δ + N ((rexp z.2 - rexp w.2) • h w.1) := by rw [e1]; exact N_sub_le _ _
          _ ≤ δ + δ := by rw [N_smul, hN _ hw.1, mul_one]; linarith
      have e3 : 1 ≤ rexp z.2 := Real.one_le_exp hz.2.1.le
      nlinarith [N_nonneg (h z.1 - h w.1)]
    refine max_le ?_ ?_
    · have e1 := (hlow _ hz.1 _ hw.1).trans (norm_le_N _)
      calc ‖(z - w).1‖ ≤ (2 * r / c) * ‖Ψ z - Ψ w‖ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hc, Prod.fst_sub]; linarith
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · calc ‖(z - w).2‖ ≤ r * ‖Ψ z - Ψ w‖ := by
            rw [Real.norm_eq_abs, Prod.snd_sub]; linarith
        _ ≤ _ := by gcongr; exact le_max_right _ _
  exact hexp

/-- Volume of a set in terms of its image under an expanding map. -/
lemma volume_le_image {Ψ : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ} {Y : Set ((ι → ℝ) × ℝ)} {L : ℝ} (hL0 : 0 ≤ L)
    (hexp : ∀ z ∈ Y, ∀ w ∈ Y, ‖z - w‖ ≤ L * ‖Ψ z - Ψ w‖) :
    volume Y ≤ ENNReal.ofReal L ^ (Fintype.card ι + 1) * volume (Ψ '' Y) := by
  have hinj : InjOn Ψ Y := by
    intro z hz w hw hzw
    have := hexp z hz w hw
    rw [hzw, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hLip : LipschitzOnWith (Real.toNNReal L) (Function.invFunOn Ψ Y) (Ψ '' Y) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [hinj.leftInvOn_invFunOn hz, hinj.leftInvOn_invFunOn hw, dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ hL0]
    exact hexp z hz w hw
  have himg : Function.invFunOn Ψ Y '' (Ψ '' Y) = Y := by
    rw [hinj.leftInvOn_invFunOn.image_image]
  have h := volume_image_le hLip
  rwa [himg] at h

/-- The density bound on one cell, for the map `A ∘ h` with `A` linear and invertible. -/
lemma density_cell (Q : Set (ι → ℝ)) (h : (ι → ℝ) → (ι → ℝ) × ℝ) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x ∈ Q, ∀ y ∈ Q, c * ‖x - y‖ ≤ ‖h x - h y‖) (hN : ∀ x ∈ Q, N (h x) = 1)
    (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Set (ι → ℝ), MeasurableSet X →
      volume {x ∈ Q | (A (h x)).2 ≠ 0 ∧ (A (h x)).2⁻¹ • (A (h x)).1 ∈ X}
        ≤ ENNReal.ofReal K * ∫⁻ v in X, ENNReal.ofReal (W v) := by
  have hhaar : (volume : Measure ((ι → ℝ) × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  set n := Fintype.card ι with hn
  obtain ⟨L, hL0, hexp⟩ := expand_cell Q h hc hlow hN
  obtain ⟨R, hR0, hR⟩ := N_linear_le A
  set Ψ : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ := fun z => rexp z.2 • h z.1 with hΨ
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ ∀ s : Set ((ι → ℝ) × ℝ), volume (A ⁻¹' s) = ENNReal.ofReal δ * volume s :=
    ⟨_, abs_nonneg _, fun s => Measure.addHaar_preimage_continuousLinearEquiv _ _ _⟩
  refine ⟨L ^ (n + 1) * (δ * (2 * (R * rexp 1) ^ (n + 1))), by positivity, fun X hX => ?_⟩
  set Q' : Set (ι → ℝ) := {x ∈ Q | (A (h x)).2 ≠ 0 ∧ (A (h x)).2⁻¹ • (A (h x)).1 ∈ X} with hQ'
  set Y : Set ((ι → ℝ) × ℝ) := Q' ×ˢ Ioc (0:ℝ) 1 with hY
  have hYsub : Y ⊆ Q ×ˢ Ioc (0:ℝ) 1 := prod_mono (fun x hx => hx.1) subset_rfl
  have hvolY : volume Y = volume Q' := by
    rw [hY, Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hsub : Ψ '' Y ⊆ A ⁻¹' Zc (R * rexp 1) X := by
    rintro _ ⟨z, ⟨⟨hzQ, hz2, hzX⟩, hzt⟩, rfl⟩
    have hez : 0 < rexp z.2 := Real.exp_pos _
    have hAΨ : A (Ψ z) = rexp z.2 • A (h z.1) := by simp only [hΨ, map_smul]
    have hvec : (A (Ψ z)).2⁻¹ • (A (Ψ z)).1 = (A (h z.1)).2⁻¹ • (A (h z.1)).1 := by
      rw [hAΨ]
      simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, smul_smul]
      congr 1; field_simp
    refine ⟨?_, by rw [hvec]; exact hzX, ?_⟩
    · rw [hAΨ]; simp only [Prod.smul_snd, smul_eq_mul]; exact mul_ne_zero hez.ne' hz2
    · refine (hR _).trans ?_
      have h1 : N (Ψ z) = rexp z.2 := by simp only [hΨ]; rw [N_smul, hN _ hzQ, mul_one, abs_of_pos hez]
      rw [h1]; gcongr; exact hzt.2
  calc volume Q' = volume Y := hvolY.symm
    _ ≤ ENNReal.ofReal L ^ (n + 1) * volume (Ψ '' Y) :=
        volume_le_image hL0 fun z hz w hw => hexp z (hYsub hz) w (hYsub hw)
    _ ≤ ENNReal.ofReal L ^ (n + 1) * volume (A ⁻¹' Zc (R * rexp 1) X) := by gcongr
    _ = ENNReal.ofReal L ^ (n + 1) * (ENNReal.ofReal δ * volume (Zc (R * rexp 1) X)) := by
        rw [hδ]
    _ ≤ ENNReal.ofReal L ^ (n + 1) * (ENNReal.ofReal δ *
        (ENNReal.ofReal (2 * (R * rexp 1) ^ (n + 1)) * ∫⁻ v in X, ENNReal.ofReal (W v))) := by
        gcongr; exact volume_Zc (by positivity) hX
    _ = _ := by
        rw [ENNReal.ofReal_mul (p := L ^ (n + 1)) (by positivity), ENNReal.ofReal_pow hL0,
          ENNReal.ofReal_mul hδ0]; ring

/-- Preimages of null sets under `(x,t) ↦ eᵗ h x` are null on `Q × ℝ`. -/
lemma null_cell (Q : Set (ι → ℝ)) (h : (ι → ℝ) → (ι → ℝ) × ℝ) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x ∈ Q, ∀ y ∈ Q, c * ‖x - y‖ ≤ ‖h x - h y‖) (hN : ∀ x ∈ Q, N (h x) = 1)
    {Z : Set ((ι → ℝ) × ℝ)} (hZ : volume Z = 0) :
    volume {z : (ι → ℝ) × ℝ | z.1 ∈ Q ∧ rexp z.2 • h z.1 ∈ Z} = 0 := by
  have hhaar : (volume : Measure ((ι → ℝ) × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨L, hL0, hexp⟩ := expand_cell Q h hc hlow hN
  have hcov : {z : (ι → ℝ) × ℝ | z.1 ∈ Q ∧ rexp z.2 • h z.1 ∈ Z}
      ⊆ ⋃ j : ℤ, {z : (ι → ℝ) × ℝ | z.1 ∈ Q ∧ rexp z.2 • h z.1 ∈ Z ∧ z.2 - j ∈ Ioc (0:ℝ) 1} := by
    intro z hz
    refine mem_iUnion.mpr ⟨⌈z.2⌉ - 1, hz.1, hz.2, ?_⟩
    have h1 := Int.ceil_lt_add_one z.2
    have h2 := Int.le_ceil z.2
    push_cast
    constructor <;> linarith
  refine measure_mono_null hcov (measure_iUnion_null fun j => ?_)
  -- translate to `(0,1]`
  set Y : Set ((ι → ℝ) × ℝ) := {z | z.1 ∈ Q ∧ z.2 ∈ Ioc (0:ℝ) 1 ∧ rexp (j:ℝ) • (rexp z.2 • h z.1) ∈ Z} with hY
  have hpre : {z : (ι → ℝ) × ℝ | z.1 ∈ Q ∧ rexp z.2 • h z.1 ∈ Z ∧ z.2 - j ∈ Ioc (0:ℝ) 1}
      = (fun z : (ι → ℝ) × ℝ => z + (0, -(j:ℝ))) ⁻¹' Y := by
    ext z
    have he : rexp (j:ℝ) • (rexp (z.2 - (j:ℝ)) • h z.1) = rexp z.2 • h z.1 := by
      rw [smul_smul, ← Real.exp_add]; congr 2; ring
    simp only [mem_ofPred_eq, mem_preimage, hY, Prod.fst_add, Prod.snd_add, add_zero, ← sub_eq_add_neg, he]
    tauto
  rw [hpre, measure_preimage_add_right]
  have h1 := volume_le_image (Ψ := fun z => rexp z.2 • h z.1) (Y := Y) hL0
    (fun z hz w hw => hexp z ⟨hz.1, hz.2.1⟩ w ⟨hw.1, hw.2.1⟩)
  have h2 : (fun z : (ι → ℝ) × ℝ => rexp z.2 • h z.1) '' Y ⊆ (fun w => rexp (j:ℝ) • w) ⁻¹' Z := by
    rintro _ ⟨z, hz, rfl⟩; exact hz.2.2
  have h3 : volume ((fun w : (ι → ℝ) × ℝ => rexp (j:ℝ) • w) ⁻¹' Z) = 0 := by
    rw [Measure.addHaar_preimage_smul _ (Real.exp_pos _).ne', hZ, mul_zero]
  rw [measure_mono_null h2 h3, mul_zero] at h1
  exact le_antisymm h1 zero_le

end ZorichMap
