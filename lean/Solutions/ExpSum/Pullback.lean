import Mathlib
import Solutions.ExpSum.Density

/-! Densities are carried back along orbits, one iterate at a time; growth of almost every escaping orbit. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace ExpSum

variable {q : ℕ}

/-- The density of `E` in the disc of centre `z` and radius `r`, up to the factor `π`. -/
noncomputable def dens (E : Set ℂ) (z : ℂ) (r : ℝ) : ℝ := (volume (E ∩ closedBall z r)).toReal / r ^ 2

lemma vol_inter_ne_top (E : Set ℂ) (z : ℂ) (r : ℝ) : volume (E ∩ closedBall z r) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne

lemma dens_nonneg (E : Set ℂ) (z : ℂ) (r : ℝ) : 0 ≤ dens E z r := by unfold dens; positivity

lemma dens_le {E : Set ℂ} {z : ℂ} {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y)
    (h : volume (E ∩ closedBall z r) ≤ ENNReal.ofReal (y * r ^ 2)) : dens E z r ≤ y := by
  unfold dens
  rw [div_le_iff₀ (by positivity)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

lemma dens_le_pi (E : Set ℂ) (z : ℂ) {r : ℝ} (hr : 0 < r) : dens E z r ≤ Real.pi :=
  dens_le hr Real.pi_pos.le ((measure_mono inter_subset_right).trans (vol_closedBall z hr.le).le)

/-- One step: a disc about `f z` is pulled back to a disc about `z`. -/
theorem pull_back {b : Fin q → ℂ} (hb : Function.Injective b) (hb0 : ∀ j, b j ≠ 0) (hq : 0 < q) {c₀ : Fin q → ℂ}
    (hc₀ : c₀ ≠ 0) : ∃ C Λ₀ : ℝ, 1 ≤ C ∧ 0 < Λ₀ ∧ ∀ E : Set ℂ, MeasurableSet E → (∀ w ∈ E, es b c₀ w ∈ E) →
      ∀ z, Λ₀ ≤ ‖tr b c₀ z‖ → ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
        dens E z r ≤ C * dens E (es b c₀ z) s ^ (1 / (q:ℝ)) := by
  obtain ⟨t₀, C, κ, ht0, ht1, hC, hκ, H⟩ := preimage_pow hb hb0 hq
  have hpi := Real.pi_pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  refine ⟨max C Real.pi, 1 / (κ * t₀ ^ (q - 1) * t₀), hC.trans (le_max_left _ _), by positivity,
    fun E hEm hE z hz s hs hs1 => ?_⟩
  set c := tr b c₀ z with hc
  have hc0 : c ≠ 0 := tr_ne_zero hc₀ z
  have hcd : Continuous (deriv (es b c)) := continuous_deriv_of_entire (differentiable_es b c)
  set M : ℝ → ℝ := fun r => sSup ((fun x : ℂ => ‖deriv (es b c) ((r:ℂ) * x)‖) '' closedBall 0 1) with hM
  have hMc : Continuous M := by
    refine (isCompact_closedBall (0:ℂ) 1).continuous_sSup (f := fun (r : ℝ) (x : ℂ) => ‖deriv (es b c) ((r:ℂ) * x)‖) ?_
    exact (hcd.comp (by fun_prop : Continuous fun p : ℝ × ℂ => (p.1 : ℂ) * p.2)).norm
  have hMco : ∀ r : ℝ, ContinuousOn (fun x : ℂ => ‖deriv (es b c) ((r:ℂ) * x)‖) (closedBall 0 1) := fun r =>
    (hcd.comp (by fun_prop : Continuous fun x : ℂ => (r:ℂ) * x)).norm.continuousOn
  have hMle : ∀ r : ℝ, 0 < r → ∀ ζ : ℂ, ‖ζ‖ ≤ r → ‖deriv (es b c) ζ‖ ≤ M r := fun r hr ζ hζ => by
    refine le_csSup ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn (hMco r)).bddAbove ⟨ζ / r, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_one hr]
      exact hζ
    · have : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      change ‖deriv (es b c) ((r:ℂ) * (ζ / r))‖ = _
      rw [mul_div_cancel₀ _ this]
  -- choice of the radius
  have hend : s ≤ t₀ * M t₀ := by
    obtain ⟨⟨ζ, hζ, h1⟩, -⟩ := H c hc0 t₀ ht0 le_rfl
    have h2 := h1.trans (hMle t₀ ht0 ζ hζ)
    rw [div_le_iff₀ (by positivity)] at hz
    calc s ≤ 1 := hs1
      _ ≤ ‖c‖ * (κ * t₀ ^ (q - 1) * t₀) := hz
      _ = t₀ * (κ * ‖c‖ * t₀ ^ (q - 1)) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨r, ⟨hr0, hrt⟩, hr⟩ := intermediate_value_Icc ht0.le (f := fun r => r * M r)
    (continuous_id'.mul hMc).continuousOn
    (show s ∈ Icc _ _ from ⟨by simpa using hs.le, hend⟩)
  have hr' : r * M r = s := hr
  have hrpos : 0 < r := by
    rcases hr0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hr'; linarith
  refine ⟨r, hrpos, hrt.trans ht1, ?_⟩
  -- the disc of radius `r` is mapped into the disc of radius `s`
  have himg : ∀ ζ : ℂ, ‖ζ‖ ≤ r → ‖es b c ζ - es b c₀ z‖ ≤ s := fun ζ hζ => by
    have h1 := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le (f := es b c)
      (fun x _ => differentiable_es b c x) (fun x hx => hMle r hrpos x (mem_closedBall_zero_iff.mp hx))
      (mem_closedBall_self hrpos.le) (mem_closedBall_zero_iff.mpr hζ)
    have h2 : es b c 0 = es b c₀ z := by rw [hc, ← es_add, add_zero]
    rw [h2, sub_zero] at h1
    refine h1.trans ?_
    rw [← hr', mul_comm]
    have : 0 ≤ M r := (norm_nonneg _).trans (hMle r hrpos ζ hζ)
    gcongr
  obtain ⟨x₀, hx₀, hx₀M⟩ := (isCompact_closedBall (0:ℂ) 1).exists_sSup_image_eq ⟨0, mem_closedBall_self zero_le_one⟩
    (hMco r)
  have hζ₀ : ‖(r:ℂ) * x₀‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
    exact mul_le_of_le_one_right hrpos.le (mem_closedBall_zero_iff.mp hx₀)
  set X := E ∩ closedBall (es b c₀ z) s with hX
  set D := dens E (es b c₀ z) s with hD
  have hD0 : 0 ≤ D := dens_nonneg _ _ _
  have hXD : volume X = ENNReal.ofReal (D * s ^ 2) := by
    rw [hD, dens, div_mul_cancel₀ _ (by positivity), ENNReal.ofReal_toReal (vol_inter_ne_top _ _ _)]
  have hsub : volume (E ∩ closedBall z r) ≤ volume {ζ | ‖ζ‖ ≤ r ∧ es b c ζ ∈ X} := by
    have h1 : E ∩ closedBall z r ⊆ (fun x => z + x) '' {ζ | ‖ζ‖ ≤ r ∧ es b c ζ ∈ X} := fun w hw => by
      have h2 : ‖w - z‖ ≤ r := by rw [← dist_eq_norm]; exact hw.2
      refine ⟨w - z, ⟨h2, ?_, ?_⟩, by simp⟩
      · rw [hc, ← es_add, add_sub_cancel]; exact hE w hw.1
      · rw [mem_closedBall, dist_eq_norm]; exact himg _ h2
    refine (measure_mono h1).trans (le_of_eq ?_)
    rw [image_add_left, measure_preimage_add]
  have hDq : 0 ≤ D ^ (1 / (q:ℝ)) := by positivity
  refine dens_le hrpos (by positivity) ?_
  by_cases hD1 : D ≤ 1
  · refine hsub.trans (((H c hc0 r hrpos hrt).2.2 X (hEm.inter measurableSet_closedBall) D s hD0 hD1 hs hXD.le
      ((r:ℂ) * x₀) hζ₀ ?_).trans (ENNReal.ofReal_le_ofReal ?_))
    · have : ‖deriv (es b c) ((r:ℂ) * x₀)‖ = M r := hx₀M.symm
      rw [this, hr']
    · calc _ = C * D ^ (1 / (q:ℝ)) * r ^ 2 := by ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
  · push Not at hD1
    calc _ ≤ volume (closedBall z r) := measure_mono inter_subset_right
      _ = ENNReal.ofReal (Real.pi * r ^ 2) := vol_closedBall z hrpos.le
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        calc Real.pi ≤ max C Real.pi * 1 := by rw [mul_one]; exact le_max_right _ _
          _ ≤ _ := by gcongr; exact Real.one_le_rpow hD1.le (by positivity)

/-- `n` steps. -/
theorem pull_back_iterate {b : Fin q → ℂ} (hb : Function.Injective b) (hb0 : ∀ j, b j ≠ 0) (hq : 2 ≤ q)
    {c₀ : Fin q → ℂ} (hc₀ : c₀ ≠ 0) : ∃ C Λ₀ : ℝ, 1 ≤ C ∧ 0 < Λ₀ ∧ ∀ E : Set ℂ, MeasurableSet E →
      (∀ w ∈ E, es b c₀ w ∈ E ∧ Λ₀ ≤ ‖tr b c₀ w‖) → ∀ n : ℕ, ∀ z ∈ E, ∀ s : ℝ, 0 < s → s ≤ 1 →
        ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ dens E z r ≤ C * dens E ((es b c₀)^[n] z) s ^ (1 / (q:ℝ) ^ n) := by
  obtain ⟨C, Λ₀, hC, hΛ₀, H⟩ := pull_back hb hb0 (by omega) hc₀
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  refine ⟨C ^ 2, Λ₀, one_le_pow₀ hC, hΛ₀, fun E hEm hE n => ?_⟩
  induction n with
  | zero =>
    intro z _ s hs hs1
    refine ⟨s, hs, hs1, ?_⟩
    simp only [pow_zero, div_one, Real.rpow_one, Function.iterate_zero, id]
    exact le_mul_of_one_le_left (dens_nonneg _ _ _) (one_le_pow₀ hC)
  | succ n ih =>
    intro z hz s hs hs1
    obtain ⟨r₁, hr₁, hr₁1, h1⟩ := ih (es b c₀ z) (hE z hz).1 s hs hs1
    obtain ⟨r, hr, hr1, h2⟩ := H E hEm (fun w hw => (hE w hw).1) z (hE z hz).2 r₁ hr₁ hr₁1
    refine ⟨r, hr, hr1, h2.trans ?_⟩
    rw [Function.iterate_succ_apply]
    set d := dens E ((es b c₀)^[n] (es b c₀ z)) s with hd
    have hd0 : 0 ≤ d := dens_nonneg _ _ _
    have h3 : (C ^ 2) ^ (1 / (q:ℝ)) ≤ C := by
      calc (C ^ 2) ^ (1 / (q:ℝ)) ≤ (C ^ 2) ^ (1 / (2:ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hC) (one_div_le_one_div_of_le (by norm_num) hq2)
        _ = C := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have h4 : (d ^ (1 / (q:ℝ) ^ n)) ^ (1 / (q:ℝ)) = d ^ (1 / (q:ℝ) ^ (n + 1)) := by
      rw [← Real.rpow_mul hd0, pow_succ]; congr 1; field_simp
    calc C * dens E (es b c₀ z) r₁ ^ (1 / (q:ℝ))
        ≤ C * (C ^ 2 * d ^ (1 / (q:ℝ) ^ n)) ^ (1 / (q:ℝ)) := by
          gcongr; exact dens_nonneg _ _ _
      _ = C * ((C ^ 2) ^ (1 / (q:ℝ)) * d ^ (1 / (q:ℝ) ^ (n + 1))) := by
          rw [Real.mul_rpow (by positivity) (by positivity), h4]
      _ ≤ C * (C * d ^ (1 / (q:ℝ) ^ (n + 1))) := by gcongr
      _ = _ := by ring

/-- Preimages of null sets are null. -/
lemma null_preimage {b : Fin q → ℂ} (hb : Function.Injective b) (hb0 : ∀ j, b j ≠ 0) (hq : 0 < q) {c₀ : Fin q → ℂ}
    (hc₀ : c₀ ≠ 0) {Y : Set ℂ} (hY : volume Y = 0) : volume (es b c₀ ⁻¹' Y) = 0 := by
  obtain ⟨t₀, C, κ, ht0, ht1, hC, hκ, H⟩ := preimage_pow hb hb0 hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  refine measure_null_of_locally_null _ fun z _ => ?_
  refine ⟨closedBall z t₀ ∩ es b c₀ ⁻¹' Y, inter_comm (es b c₀ ⁻¹' Y) _ ▸
    inter_mem_nhdsWithin _ (closedBall_mem_nhds z ht0), ?_⟩
  set c := tr b c₀ z with hc
  have hc0 : c ≠ 0 := tr_ne_zero hc₀ z
  obtain ⟨⟨ζ₀, hζ₀, hlow⟩, -, hpre⟩ := H c hc0 t₀ ht0 le_rfl
  have hd : 0 < ‖deriv (es b c) ζ₀‖ := lt_of_lt_of_le (by have := norm_pos_iff.mpr hc0; positivity) hlow
  have h1 := hpre (toMeasurable volume Y) (measurableSet_toMeasurable _ _) 0 (t₀ * ‖deriv (es b c) ζ₀‖) le_rfl
    zero_le_one (by positivity) (by rw [measure_toMeasurable, hY]; exact zero_le) ζ₀ hζ₀ le_rfl
  rw [Real.zero_rpow (by positivity), mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h1
  refine measure_mono_null (t := (fun x => z + x) '' {ζ | ‖ζ‖ ≤ t₀ ∧ es b c ζ ∈ toMeasurable volume Y}) (fun w hw => ?_) ?_
  · refine ⟨w - z, ⟨by rw [← dist_eq_norm]; exact hw.1, ?_⟩, by simp⟩
    rw [hc, ← es_add, add_sub_cancel]; exact subset_toMeasurable _ _ hw.2
  · rw [image_add_left, measure_preimage_add]; exact h1

/-- **Growth of almost every escaping orbit**, for frequencies in the right half-plane. -/
theorem log_bound {b : Fin q → ℂ} (hb : Function.Injective b) {β : ℝ} (hβ0 : 0 < β) (hβ : ∀ j, β ≤ (b j).re)
    (hq : 2 ≤ q) {c₀ : Fin q → ℂ} (hc₀ : c₀ ≠ 0) :
    ∀ᵐ z, Tendsto (fun n => ‖(es b c₀)^[n] z‖) atTop atTop →
      ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, Real.log ‖(es b c₀)^[n] z‖ ≤ A * (q:ℝ) ^ n := by
  have hb0 : ∀ j, b j ≠ 0 := fun j h => by
    have := hβ j; rw [h, Complex.zero_re] at this; linarith
  have hq' : 0 < q := by omega
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  obtain ⟨ρ, D, γ, hρ, hD, hγ, H1⟩ := density hb hβ0 hβ hq' hc₀
  obtain ⟨C, Λ₀, hC, hΛ₀, H2⟩ := pull_back_iterate hb hb0 hq hc₀
  set f := es b c₀ with hf
  have hfc : Continuous f := continuous_es b c₀
  set R : ℝ := q * max 1 Λ₀ with hR
  have hR1 : 1 ≤ R := by
    calc (1:ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ q * max 1 Λ₀ := by gcongr; linarith; exact le_max_left _ _
  set E : Set ℂ := {z | ∀ k : ℕ, R ≤ ‖f^[k] z‖} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋂ k : ℕ, {z | R ≤ ‖f^[k] z‖} := by ext z; simp [hE]
    rw [this]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (hfc.iterate k).norm.measurable
  have hEinv : ∀ w ∈ E, f w ∈ E := fun w hw k => by
    have := hw (k + 1); rwa [Function.iterate_succ_apply] at this
  have hEΛ : ∀ w ∈ E, max 1 Λ₀ ≤ ‖tr b c₀ w‖ := fun w hw => by
    have h1 : R ≤ ‖f w‖ := hw 1
    have h2 := h1.trans (norm_es_le b c₀ w)
    exact le_of_mul_le_mul_left h2 hq0
  have hd1 := H1 E hEm fun w hw => ⟨(le_max_left _ _).trans (hEΛ w hw), hR1.trans (hw 1), hEinv w hw⟩
  have hd2 := H2 E hEm fun w hw => ⟨hEinv w hw, (le_max_right _ _).trans (hEΛ w hw)⟩
  -- the conclusion at the points of density
  set s : ℝ := min 1 ρ with hs
  have hs0 : 0 < s := lt_min one_pos hρ
  have key : ∀ w ∈ E, Tendsto (fun r => volume (E ∩ closedBall w r) / volume (closedBall w r)) (𝓝[>] 0) (𝓝 1) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, Real.log ‖f^[n + 1] w‖ ≤ A * (q:ℝ) ^ n := fun w hw hdens => by
    have hpi := Real.pi_pos
    obtain ⟨r₀, hr₀, hr₀1, h1⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ r, 0 < r → r ≤ r₀ →
        ENNReal.ofReal (Real.pi / 2 * r ^ 2) ≤ volume (E ∩ closedBall w r) := by
      have h2 : ∀ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal (1 / 2) < volume (E ∩ closedBall w r) / volume (closedBall w r) :=
        hdens.eventually_const_lt (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num))
      obtain ⟨r₁, hr₁, h3⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h2
      refine ⟨min r₁ 1, lt_min hr₁ one_pos, min_le_right _ _, fun r hr hrr => ?_⟩
      have h4' : ENNReal.ofReal (1 / 2) < volume (E ∩ closedBall w r) / volume (closedBall w r) :=
        h3 ⟨hr, hrr.trans (min_le_left _ _)⟩
      have h4 := h4'.le
      have h5 : volume (closedBall w r) ≠ 0 := (measure_closedBall_pos volume w hr).ne'
      rw [ENNReal.le_div_iff_mul_le (Or.inl h5) (Or.inl measure_closedBall_lt_top.ne), vol_closedBall w hr.le,
        ← ENNReal.ofReal_mul (by norm_num)] at h4
      refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))) h4
    set δ : ℝ := Real.pi / 2 * r₀ ^ 2 with hδ
    have hδ0 : 0 < δ := by positivity
    have h2 : ∀ r, 0 < r → r ≤ 1 → δ ≤ dens E w r := fun r hr hr1 => by
      unfold dens
      rw [le_div_iff₀ (by positivity)]
      refine (ENNReal.ofReal_le_iff_le_toReal (vol_inter_ne_top _ _ _)).mp ?_
      rcases le_total r r₀ with h | h
      · refine (ENNReal.ofReal_le_ofReal ?_).trans (h1 r hr h)
        rw [hδ]
        have : r₀ ^ 2 ≤ 1 := pow_le_one₀ hr₀.le hr₀1
        calc _ ≤ Real.pi / 2 * 1 * r ^ 2 := by gcongr
          _ = _ := by ring
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((h1 r₀ hr₀ le_rfl).trans
          (measure_mono (inter_subset_inter_right _ (closedBall_subset_closedBall h))))
        have : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
        calc _ ≤ δ * 1 := by gcongr
          _ = _ := by rw [mul_one]
    set D' : ℝ := D / s ^ 2 with hD'
    have hD'0 : 0 < D' := by positivity
    set A₀ : ℝ := |Real.log D'| + |Real.log C| + |Real.log δ| with hA₀
    have hA₀0 : 0 ≤ A₀ := by positivity
    refine ⟨Real.log q + A₀ / γ, add_nonneg (Real.log_nonneg (by linarith)) (by positivity), fun n => ?_⟩
    have hwn : f^[n] w ∈ E := by
      intro k; rw [← Function.iterate_add_apply]; exact hw _
    have hΛ1 : 1 ≤ ‖tr b c₀ (f^[n] w)‖ := (le_max_left _ _).trans (hEΛ _ hwn)
    set Λ := ‖tr b c₀ (f^[n] w)‖ with hΛ
    have hΛ0 : 0 < Λ := by linarith
    have hqn : 1 ≤ (q:ℝ) ^ n := one_le_pow₀ (by linarith)
    have hqn0 : 0 < (q:ℝ) ^ n := by linarith
    have h3 : dens E (f^[n] w) s ≤ D' * Λ ^ (-γ) := by
      refine dens_le hs0 (by positivity) ?_
      refine (measure_mono (inter_subset_inter_right _ (closedBall_subset_closedBall (min_le_right _ _)))).trans
        ((hd1 (f^[n] w)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
      rw [hD', ← hΛ]; field_simp
    obtain ⟨r, hr, hr1, h4⟩ := hd2 n w hw s hs0 (min_le_left _ _)
    have h5 : δ ≤ C * (D' * Λ ^ (-γ)) ^ (1 / (q:ℝ) ^ n) := by
      refine (h2 r hr hr1).trans (h4.trans ?_)
      have := dens_nonneg E (f^[n] w) s
      gcongr
    have h6 := Real.log_le_log hδ0 h5
    have hΛγ : 0 < Λ ^ (-γ) := Real.rpow_pos_of_pos hΛ0 _
    rw [Real.log_mul (by linarith : C ≠ 0) (by positivity), Real.log_rpow (by positivity), Real.log_mul hD'0.ne' hΛγ.ne',
      Real.log_rpow hΛ0] at h6
    have h7 : γ * Real.log Λ ≤ A₀ * (q:ℝ) ^ n := by
      have h8 : (q:ℝ) ^ n * Real.log δ ≤ (q:ℝ) ^ n * Real.log C + (Real.log D' + -γ * Real.log Λ) := by
        calc _ ≤ (q:ℝ) ^ n * (Real.log C + 1 / (q:ℝ) ^ n * (Real.log D' + -γ * Real.log Λ)) := by gcongr
          _ = _ := by field_simp
      have h9 : Real.log D' ≤ |Real.log D'| * (q:ℝ) ^ n := (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hqn)
      have h10 : (q:ℝ) ^ n * Real.log C ≤ |Real.log C| * (q:ℝ) ^ n := by rw [mul_comm]; gcongr; exact le_abs_self _
      have h11 : -((q:ℝ) ^ n * Real.log δ) ≤ |Real.log δ| * (q:ℝ) ^ n := by
        have := neg_abs_le (Real.log δ)
        calc _ = -Real.log δ * (q:ℝ) ^ n := by ring
          _ ≤ _ := by gcongr; linarith
      rw [hA₀, add_mul, add_mul]; linarith
    have h12 : f^[n + 1] w = f (f^[n] w) := Function.iterate_succ_apply' f n w
    have h13 : 0 < ‖f^[n + 1] w‖ := by have := hw (n + 1); linarith
    have h14 : Real.log ‖f^[n + 1] w‖ ≤ Real.log q + Real.log Λ := by
      rw [← Real.log_mul hq0.ne' hΛ0.ne']
      refine Real.log_le_log h13 ?_
      rw [h12]; exact norm_es_le b c₀ _
    have h15 : Real.log Λ ≤ A₀ / γ * (q:ℝ) ^ n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ, mul_comm]; exact h7
    have h16 : Real.log q ≤ Real.log q * (q:ℝ) ^ n := le_mul_of_one_le_right (Real.log_nonneg (by linarith)) hqn
    rw [add_mul]; linarith
  -- almost every point
  set Bad : Set ℂ := {w | w ∈ E ∧
    ¬ Tendsto (fun r => volume (E ∩ closedBall w r) / volume (closedBall w r)) (𝓝[>] 0) (𝓝 1)} with hBad
  have hBad0 : volume Bad = 0 := by
    have h1 := (ae_restrict_iff' hEm).mp (Besicovitch.ae_tendsto_measure_inter_div volume E)
    refine measure_mono_null (fun w hw => ?_) (ae_iff.mp h1)
    simp only [mem_ofPred_eq, Classical.not_imp]; exact hw
  have hBadk : ∀ k : ℕ, volume (f^[k] ⁻¹' Bad) = 0 := fun k => by
    induction k with
    | zero => simpa using hBad0
    | succ k ih =>
      rw [Function.iterate_succ, preimage_comp]
      exact null_preimage hb hb0 hq' hc₀ ih
  filter_upwards [ae_all_iff.mpr fun k => measure_eq_zero_iff_ae_notMem.mp (hBadk k)] with z hz hesc
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hesc.eventually_ge_atTop R)
  have hkE : f^[k] z ∈ E := fun m => by
    rw [← Function.iterate_add_apply]; exact hk _ (by omega)
  have hkd : Tendsto (fun r => volume (E ∩ closedBall (f^[k] z) r) / volume (closedBall (f^[k] z) r)) (𝓝[>] 0) (𝓝 1) := by
    by_contra h; exact hz k ⟨hkE, h⟩
  obtain ⟨A, hA0, hA⟩ := key _ hkE hkd
  refine ⟨A, eventually_atTop.mpr ⟨k + 1, fun n hn => ?_⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = (m + 1) + k := ⟨n - (k + 1), by omega⟩
  rw [Function.iterate_add_apply]
  refine (hA m).trans ?_
  have : (q:ℝ) ^ m ≤ (q:ℝ) ^ (m + 1 + k) := pow_le_pow_right₀ (by linarith) (by omega)
  gcongr

end ExpSum
