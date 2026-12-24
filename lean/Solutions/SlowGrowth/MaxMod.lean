import Definitions.Def_FastEscaping

/-! The maximum modulus: continuity, growth, and the sets `level f ε`. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

variable {f : ℂ → ℂ}

lemma maxMod_bdd (hf : Continuous f) (r : ℝ) : BddAbove ((fun z => ‖f z‖) '' closedBall 0 r) :=
  ((isCompact_closedBall (0:ℂ) r).image hf.norm).bddAbove

lemma le_maxMod (hf : Continuous f) {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) : ‖f z‖ ≤ maxMod f r :=
  le_csSup (maxMod_bdd hf r) ⟨z, by simpa using h, rfl⟩

lemma maxMod_nonneg (f : ℂ → ℂ) (r : ℝ) : 0 ≤ maxMod f r :=
  Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _)

lemma maxMod_le {r B : ℝ} (hr : 0 ≤ r) (h : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ B) : maxMod f r ≤ B := by
  refine csSup_le ⟨_, 0, by simpa using hr, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h z (by simpa using hz)

lemma maxMod_mono (hf : Continuous f) {r t : ℝ} (hr : 0 ≤ r) (h : r ≤ t) : maxMod f r ≤ maxMod f t :=
  maxMod_le hr fun _ hz => le_maxMod hf (hz.trans h)

lemma maxMod_continuousOn (hf : Continuous f) : ContinuousOn (maxMod f) (Ici 0) := by
  have h1 : Continuous fun r : ℝ => sSup ((fun u : ℂ => ‖f (r * u)‖) '' closedBall 0 1) :=
    (isCompact_closedBall (0:ℂ) 1).continuous_sSup (by fun_prop)
  refine h1.continuousOn.congr fun r hr => ?_
  have hr0 : (0:ℝ) ≤ r := hr
  unfold maxMod
  congr 1
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases hr0.eq_or_lt with rfl | hr1
    · exact ⟨0, by simp, by have : z = 0 := by simpa using hz
                            simp [this]⟩
    · refine ⟨z / r, ?_, ?_⟩
      · simp only [mem_closedBall, dist_zero_right] at hz ⊢
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0, div_le_one hr1]; exact hz
      · have : (r:ℂ) ≠ 0 := by exact_mod_cast hr1.ne'
        simp only; rw [mul_div_cancel₀ _ this]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨r * u, ?_, rfl⟩
    simp only [mem_closedBall, dist_zero_right] at hu ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    nlinarith

/-- The maximum modulus of an entire function that is not a polynomial grows faster than every power. -/
theorem maxMod_superpoly (hf : Differentiable ℂ f) (hp : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) (N : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r, R ≤ r → r ^ N < maxMod f r := by
  by_contra hc
  push Not at hc
  refine hp ⟨∑ n ∈ Finset.range (N + 1), Polynomial.C (((n.factorial : ℂ))⁻¹ * iteratedDeriv n f 0) * Polynomial.X ^ n,
    fun z => ?_⟩
  have h0 : ∀ n, N < n → iteratedDeriv n f 0 = 0 := fun n hn => by
    by_contra hne
    have h1 := norm_pos_iff.mpr hne
    obtain ⟨r, hr, hM⟩ := hc (max 1 (n.factorial / ‖iteratedDeriv n f 0‖ + 1)) (le_max_left _ _)
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hr2 : n.factorial / ‖iteratedDeriv n f 0‖ < r := by linarith [(le_max_right _ _).trans hr]
    have h2 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := f) (c := 0) (R := r) (C := r ^ N) n (by linarith)
      hf.diffContOnCl fun z hz => (le_maxMod hf.continuous (by simpa using (mem_sphere_iff_norm.mp hz).le)).trans hM
    rw [div_lt_iff₀ h1] at hr2
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : r ^ N * r ≤ r ^ n := by rw [← pow_succ]; exact pow_le_pow_right₀ hr1 hn
    have h4 : 0 < r ^ N := by positivity
    nlinarith
  have h1 := Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) hf
  rw [← h1, tsum_eq_sum (s := Finset.range (N + 1)) fun n hn => by
    rw [h0 n (by simpa [Nat.lt_succ_iff] using hn)]; simp]
  simp [Polynomial.eval_finsetSum]

/-- The points of `level f ε` escape. -/
theorem level_escaping (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ level f ε) :
    Tendsto (fun n => ‖f^[n] z‖) atTop atTop := by
  obtain ⟨R, hR, hgt, l, hl⟩ := hz
  set μ : ℝ → ℝ := fun r => maxMod f r ^ ε with hμ
  have h1 : ∀ n, R ≤ μ^[n] R := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hgt _ ih).le
  have h2 : Monotone fun n => μ^[n] R := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']; exact (hgt _ (h1 n)).le
  have h3 : Tendsto (fun n => μ^[n] R) atTop atTop := by
    rcases tendsto_atTop_of_monotone h2 with h | ⟨L, hL⟩
    · exact h
    · exfalso
      have hRL : R ≤ L := ge_of_tendsto' hL h1
      have hc : ContinuousAt μ L :=
        ((maxMod_continuousOn hf).continuousAt (Ici_mem_nhds (by linarith))).rpow_const (Or.inr hε.le)
      have h4 := hc.tendsto.comp hL
      have h5 : Tendsto (fun n => μ^[n + 1] R) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
      have h6 := tendsto_nhds_unique (h5.congr fun n => Function.iterate_succ_apply' μ n R) h4
      exact absurd h6 (hgt L hRL).ne
  exact (tendsto_add_atTop_iff_nat l).mp (tendsto_atTop_mono hl h3)

/-- A plane set of positive area has Hausdorff dimension two. -/
theorem dimH_eq_two {E : Set ℂ} (h : volume E ≠ 0) : dimH E = 2 := by
  have h1 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  refine le_antisymm ?_ ?_
  · have := (dimH_mono (subset_univ E)).trans_eq (Real.dimH_univ_eq_finrank ℂ)
    rwa [h1] at this
  · have h2 : (μH[Module.finrank ℝ ℂ] : Measure ℂ) E ≠ 0 := fun h3 => h
      ((volume : Measure ℂ).absolutelyContinuous_isAddHaarMeasure μH[Module.finrank ℝ ℂ] h3)
    rw [h1] at h2
    exact_mod_cast le_dimH_of_hausdorffMeasure_ne_zero (d := 2) (by exact_mod_cast h2)

end SlowGrowth
