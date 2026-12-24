import Mathlib

/-! Area of images and preimages under holomorphic maps, and separated points in plane sets. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace ExpSum

lemma vol_closedBall (a : ℂ) {r : ℝ} (hr : 0 ≤ r) : volume (closedBall a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_closedBall, mul_comm Real.pi, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr]
  congr 1
  rw [ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_pos.le]; rfl

/-- A plane set has small area, or it contains many separated points. -/
lemma exists_separated (S : Set ℂ) {d : ℝ} (hd : 0 ≤ d) (K : ℕ) :
    volume S ≤ ENNReal.ofReal (K * (Real.pi * d ^ 2)) ∨
      ∃ s : Fin (K + 1) → ℂ, (∀ i, s i ∈ S) ∧ ∀ i j, i ≠ j → d < ‖s i - s j‖ := by
  induction K with
  | zero =>
    rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · left; simp [h]
    · right
      refine ⟨fun _ => x, fun _ => hx, fun i j hij => ?_⟩
      have hi := i.isLt; have hj := j.isLt
      exact absurd (Fin.ext (by omega)) hij
  | succ K ih =>
    rcases ih with h | ⟨s, hs, hsd⟩
    · left
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have := Real.pi_pos
      push_cast; nlinarith [mul_nonneg this.le (sq_nonneg d)]
    · by_cases hc : S ⊆ ⋃ i, closedBall (s i) d
      · left
        calc volume S ≤ volume (⋃ i, closedBall (s i) d) := measure_mono hc
          _ ≤ ∑ i, volume (closedBall (s i) d) := measure_iUnion_fintype_le _ _
          _ = _ := by
            simp only [vol_closedBall _ hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      · right
        obtain ⟨x, hxS, hx⟩ := not_subset.mp hc
        simp only [mem_iUnion, mem_closedBall, not_exists, not_le, dist_eq_norm] at hx
        refine ⟨Fin.cons x s, fun i => ?_, fun i j hij => ?_⟩
        · refine Fin.cases ?_ (fun i => ?_) i
          · simpa using hxS
          · simpa using hs i
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;> rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          · exact absurd rfl hij
          · simpa using hx j
          · simpa [norm_sub_rev] using hx i
          · simpa using hsd i j fun h => hij (by rw [h])

/-- The derivative of a holomorphic map as a real linear map has determinant `|f'|²`. -/
theorem det_deriv (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply, Algebra.norm_apply,
    ContinuousLinearMap.det]
  congr 1
  ext x
  simp [mul_comm]

/-- The area of the image under an injective holomorphic map. -/
lemma lint_eq_image {g : ℂ → ℂ} (hg : Differentiable ℂ g) {A : Set ℂ} (hA : MeasurableSet A) (hi : InjOn g A) :
    ∫⁻ ζ in A, ENNReal.ofReal (‖deriv g ζ‖ ^ 2) = volume (g '' A) := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hA
    (f' := fun ζ => (ContinuousLinearMap.toSpanSingleton ℂ (deriv g ζ)).restrictScalars ℝ)
    (fun ζ _ => ((hg ζ).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hi]
  refine lintegral_congr fun ζ => ?_
  rw [det_deriv, abs_of_nonneg (by positivity)]

/-- A holomorphic map whose derivative is close to a constant `a ≠ 0` on a convex set is injective there. -/
lemma injOn_of_deriv_close {g : ℂ → ℂ} (hg : Differentiable ℂ g) {U : Set ℂ} (hU : Convex ℝ U) {a : ℂ} (ha : a ≠ 0)
    (h : ∀ ζ ∈ U, ‖deriv g ζ - a‖ ≤ ‖a‖ / 2) : InjOn g U := by
  intro x hx y hy hxy
  have h1 := hU.norm_image_sub_le_of_norm_deriv_le (f := fun ζ => g ζ - a * ζ) (C := ‖a‖ / 2)
    (fun ζ _ => by fun_prop) (fun ζ hζ => by
      have : deriv (fun ζ => g ζ - a * ζ) ζ = deriv g ζ - a := by
        rw [deriv_fun_sub (hg ζ) (by fun_prop), deriv_const_mul _ differentiableAt_fun_id]; simp
      rw [this]; exact h ζ hζ) hx hy
  have h2 : g y - a * y - (g x - a * x) = -(a * (y - x)) := by rw [hxy]; ring
  rw [h2, norm_neg, norm_mul] at h1
  have h3 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h4 : ‖y - x‖ ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h4)).symm

lemma continuous_deriv_of_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g) : Continuous (deriv g) :=
  (hg.contDiff (n := 1)).continuous_deriv le_rfl

/-- If a holomorphic map takes every value at most `q` times on `A` and maps `A` into `X`, then the area of the image,
counted with multiplicity, is at most `q |X|`. -/
theorem lint_le_card_mul {g : ℂ → ℂ} (hg : Differentiable ℂ g) {A X : Set ℂ} (hA : MeasurableSet A)
    (hX : MeasurableSet X) (h0 : ∀ ζ ∈ A, deriv g ζ ≠ 0) (hAX : MapsTo g A X) {q : ℕ}
    (hq : ∀ w : ℂ, ∀ T : Finset ℂ, (∀ ζ ∈ T, ζ ∈ A ∧ g ζ = w) → T.card ≤ q) :
    ∫⁻ ζ in A, ENNReal.ofReal (‖deriv g ζ‖ ^ 2) ≤ q * volume X := by
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · simp [hAe]
  have hcd := continuous_deriv_of_entire hg
  -- a countable cover by balls on which `g` is injective
  have h1 : ∀ ζ : ℂ, ∃ U : Set ℂ, IsOpen U ∧ (ζ ∈ A → ζ ∈ U ∧ InjOn g U) := fun ζ => by
    by_cases hζ : ζ ∈ A
    · have h2 : ∀ᶠ ξ in 𝓝 ζ, ‖deriv g ξ - deriv g ζ‖ < ‖deriv g ζ‖ / 2 := by
        have h3 : Tendsto (fun ξ => ‖deriv g ξ - deriv g ζ‖) (𝓝 ζ) (𝓝 0) := by
          have := ((hcd.sub continuous_const).norm.tendsto ζ : Tendsto (fun ξ => ‖deriv g ξ - deriv g ζ‖) _ _)
          simpa using this
        exact h3.eventually (gt_mem_nhds (half_pos (norm_pos_iff.mpr (h0 ζ hζ))))
      obtain ⟨ε, hε, hε2⟩ := Metric.eventually_nhds_iff_ball.mp h2
      exact ⟨ball ζ ε, isOpen_ball, fun _ => ⟨mem_ball_self hε,
        injOn_of_deriv_close hg (convex_ball ζ ε) (h0 ζ hζ) fun ξ hξ => (hε2 ξ hξ).le⟩⟩
    · exact ⟨∅, isOpen_empty, fun h => absurd h hζ⟩
  choose U hUo hU using h1
  obtain ⟨t, htA, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := U) (s := A)
    fun ζ hζ => mem_nhdsWithin_of_mem_nhds ((hUo ζ).mem_nhds (hU ζ hζ).1)
  have htne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hAne
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨y, hy⟩
  obtain ⟨e, rfl⟩ := htc.exists_eq_range htne
  set V : ℕ → Set ℂ := fun n => A ∩ disjointed (fun n => U (e n)) n with hV
  have hVm : ∀ n, MeasurableSet (V n) := fun n =>
    hA.inter (MeasurableSet.disjointed (fun n => (hUo (e n)).measurableSet) n)
  have hVd : Pairwise (Function.onFun Disjoint V) := fun i j hij =>
    (disjoint_disjointed (fun n => U (e n)) hij).mono inter_subset_right inter_subset_right
  have hVi : ∀ n, InjOn g (V n) := fun n => ((hU (e n) (htA (mem_range_self n))).2).mono
    (inter_subset_right.trans (disjointed_subset _ n))
  have hVU : ⋃ n, V n = A := by
    rw [hV, ← inter_iUnion, iUnion_disjointed, inter_eq_left]
    intro x hx
    obtain ⟨y, ⟨n, rfl⟩, hy⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨n, hy⟩
  have him : ∀ n, MeasurableSet (g '' V n) := fun n =>
    (hVm n).image_of_continuousOn_injOn hg.continuous.continuousOn (hVi n)
  have hpt : ∀ w : ℂ, ∑' n, (g '' V n).indicator (1 : ℂ → ℝ≥0∞) w ≤ X.indicator (fun _ => (q : ℝ≥0∞)) w := fun w => by
    classical
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    set F' := F.filter (fun n => w ∈ g '' V n) with hF'
    have h3 : ∑ n ∈ F, (g '' V n).indicator (1 : ℂ → ℝ≥0∞) w = F'.card := by
      simp only [indicator_apply, Pi.one_apply, hF', Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    rw [h3]
    have h4 : ∀ n : ℕ, ∃ ζ : ℂ, w ∈ g '' V n → ζ ∈ V n ∧ g ζ = w := fun n => by
      by_cases h : w ∈ g '' V n
      · obtain ⟨ζ, h5, h6⟩ := h; exact ⟨ζ, fun _ => ⟨h5, h6⟩⟩
      · exact ⟨0, fun h5 => absurd h5 h⟩
    choose Z hZ using h4
    have hZF : ∀ n ∈ F', Z n ∈ V n ∧ g (Z n) = w := fun n hn => hZ n (Finset.mem_filter.mp hn).2
    have hinj : Set.InjOn Z F' := fun i hi j hj hij => by
      by_contra hne
      exact Set.disjoint_left.mp (hVd hne) (hZF i hi).1 (hij ▸ (hZF j hj).1)
    have h7 : (F'.image Z).card ≤ q := hq w _ fun ζ hζ => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hζ
      exact ⟨(hZF n hn).1.1, (hZF n hn).2⟩
    rw [Finset.card_image_of_injOn hinj] at h7
    by_cases hw : w ∈ X
    · rw [indicator_of_mem hw]; exact_mod_cast h7
    · have : F' = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun n hn => hw ?_
        rw [← (hZF n hn).2]; exact hAX (hZF n hn).1.1
      simp [this]
  calc ∫⁻ ζ in A, ENNReal.ofReal (‖deriv g ζ‖ ^ 2) = ∑' n, ∫⁻ ζ in V n, ENNReal.ofReal (‖deriv g ζ‖ ^ 2) := by
        rw [← hVU, lintegral_iUnion hVm hVd]
    _ = ∑' n, ∫⁻ w, (g '' V n).indicator (1 : ℂ → ℝ≥0∞) w := by
        refine tsum_congr fun n => ?_
        rw [lint_eq_image hg (hVm n) (hVi n), lintegral_indicator_one (him n)]
    _ = ∫⁻ w, ∑' n, (g '' V n).indicator (1 : ℂ → ℝ≥0∞) w :=
        (lintegral_tsum fun n => (measurable_one.indicator (him n)).aemeasurable).symm
    _ ≤ ∫⁻ w, X.indicator (fun _ => (q : ℝ≥0∞)) w := lintegral_mono hpt
    _ = q * volume X := by rw [lintegral_indicator_const hX]

end ExpSum
