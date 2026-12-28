import Solutions.SlowGrowth.Core

/-! Entire functions with `log M(r) ≤ (log r)^b`: a set that contains all good points, far out, misses little
logarithmic area. The escaping set is an example. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

variable {f : ℂ → ℂ}

/-- The growth condition for a translated copy of `f`, in the form used by `core`. -/
lemma slow_translate (hf : Differentiable ℂ f) {b R₀ : ℝ}
    (hg : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖f z‖ ≤ Real.exp (Real.log ‖z‖ ^ b)) (p : ℂ) :
    ∃ C : ℝ, ∃ n : ℕ, 1 ≤ C ∧ Slow (fun z => f (z + p) - p) C n := by
  set R := max R₀ (Real.exp 1) with hR
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hf.continuous.continuousOn
  set n := ⌈b⌉₊ with hn
  set c := Real.log (1 + ‖p‖) with hc
  have hp0 := norm_nonneg p
  have hc0 : 0 ≤ c := Real.log_nonneg (by linarith)
  have hec : Real.exp c = 1 + ‖p‖ := Real.exp_log (by linarith)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp; positivity))
  have hL := Real.log_nonneg (show 1 ≤ B + ‖p‖ + 1 by linarith)
  refine ⟨Real.log (B + ‖p‖ + 1) + (1 + c) ^ n, n, by linarith [one_le_pow₀ (show 1 ≤ 1 + c by linarith) (n := n)],
    fun s hs z hz => ?_⟩
  have hX : 0 ≤ (s + c) ^ n := by positivity
  have h1 : ‖f (z + p)‖ ≤ B + Real.exp ((s + c) ^ n) := by
    by_cases h : ‖z + p‖ ≤ R
    · linarith [hB (z + p) (by simpa using h), Real.exp_pos ((s + c) ^ n)]
    · push Not at h
      have h2 : Real.exp 1 < ‖z + p‖ := (le_max_right _ _).trans_lt h
      have h3 : 0 < ‖z + p‖ := (Real.exp_pos 1).trans h2
      have h4 : 1 ≤ Real.log ‖z + p‖ := (Real.le_log_iff_exp_le h3).mpr h2.le
      have h5 : Real.log ‖z + p‖ ≤ s + c := by
        rw [Real.log_le_iff_le_exp h3, Real.exp_add, hec]
        have := norm_add_le z p
        nlinarith [Real.one_le_exp hs]
      have h6 : Real.log ‖z + p‖ ^ b ≤ (s + c) ^ n := by
        calc Real.log ‖z + p‖ ^ b ≤ Real.log ‖z + p‖ ^ (n:ℝ) := Real.rpow_le_rpow_of_exponent_le h4 (Nat.le_ceil b)
          _ = Real.log ‖z + p‖ ^ n := Real.rpow_natCast _ _
          _ ≤ _ := pow_le_pow_left₀ (by linarith) h5 n
      linarith [(hg (z + p) ((le_max_left _ _).trans h.le)).trans (Real.exp_le_exp.mpr h6)]
  have h2 : 1 ≤ Real.exp ((s + c) ^ n) := Real.one_le_exp hX
  have h3 : (s + c) ^ n ≤ (1 + c) ^ n * (1 + s) ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
  have h4 : 1 ≤ (1 + s) ^ n := one_le_pow₀ (by linarith)
  calc ‖f (z + p) - p‖ ≤ (B + ‖p‖ + 1) * Real.exp ((s + c) ^ n) := by
        refine (norm_sub_le _ _).trans ?_; nlinarith
    _ = Real.exp (Real.log (B + ‖p‖ + 1) + (s + c) ^ n) := by rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

/-- Translation changes logarithmic area by a factor of at most `4` away from the origin. -/
lemma la_translate (p : ℂ) (B : Set ℂ) : la {z | ‖p‖ ≤ ‖z‖ ∧ 0 < ‖z‖ ∧ 0 < ‖z - p‖ ∧ z - p ∈ B} ≤ 4 * la B := by
  set B' := toMeasurable la B with hB'
  have hBm : MeasurableSet B' := measurableSet_toMeasurable _ _
  set A := {z : ℂ | (‖p‖ ≤ ‖z‖ ∧ 0 < ‖z‖ ∧ 0 < ‖z - p‖) ∧ z - p ∈ B'} with hA
  have hAm : MeasurableSet A :=
    ((measurableSet_le (measurable_const (a := ‖p‖)) measurable_norm).inter
      ((measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_norm).inter
        (measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_id.sub_const p).norm))).inter
          ((measurable_id.sub_const p) hBm)
  refine (measure_mono (show {z | ‖p‖ ≤ ‖z‖ ∧ 0 < ‖z‖ ∧ 0 < ‖z - p‖ ∧ z - p ∈ B} ⊆ A from fun z hz => ⟨⟨hz.1, hz.2.1, hz.2.2.1⟩, subset_toMeasurable _ _ hz.2.2.2⟩)).trans ?_
  rw [← measure_toMeasurable B, ← hB']
  unfold la
  rw [withDensity_apply _ hAm, withDensity_apply _ hBm]
  calc ∫⁻ z in A, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ≤ ∫⁻ z in A, 4 * ENNReal.ofReal ((‖z - p‖ ^ 2)⁻¹) := by
        refine setLIntegral_mono' hAm fun z hz => ?_
        obtain ⟨⟨h1, h2, h3⟩, -⟩ := hz
        rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 : ‖z - p‖ ≤ 2 * ‖z‖ := (norm_sub_le _ _).trans (by linarith)
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ = 4 * ∫⁻ z in A, ENNReal.ofReal ((‖z - p‖ ^ 2)⁻¹) := lintegral_const_mul' _ _ (by simp)
    _ ≤ 4 * ∫⁻ z, B'.indicator (fun w => ENNReal.ofReal ((‖w‖ ^ 2)⁻¹)) (z - p) := by
        refine mul_le_mul_right ?_ 4
        rw [← lintegral_indicator hAm]
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ A
        · rw [indicator_of_mem hz, indicator_of_mem hz.2]
        · rw [indicator_of_notMem hz]; exact zero_le
    _ = _ := by rw [lintegral_sub_right_eq_self (B'.indicator fun w => ENNReal.ofReal ((‖w‖ ^ 2)⁻¹)) p,
        lintegral_indicator hBm]

lemma iterate_translate (f : ℂ → ℂ) (p z : ℂ) (n : ℕ) : f^[n] (z + p) = (fun z => f (z + p) - p)^[n] z + p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; ring

lemma escape_translate {f : ℂ → ℂ} {p z : ℂ}
    (h : Tendsto (fun n => ‖(fun z => f (z + p) - p)^[n] z‖) atTop atTop) :
    Tendsto (fun n => ‖f^[n] (z + p)‖) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right atTop (-‖p‖) h)
  rw [iterate_translate]
  have := norm_sub_le ((fun z => f (z + p) - p)^[n] z + p) p
  rw [add_sub_cancel_right] at this
  linarith

/-- `f`, conjugated by the translation by `p`. -/
def conj (f : ℂ → ℂ) (p : ℂ) : ℂ → ℂ := fun z => f (z + p) - p

/-- **Main estimate.** Let `f` be entire and not a polynomial, with `|f z| ≤ exp ((log |z|)^b)` for large `|z|`. After a
translation by some `p`, `f` is a product over its zeros. If `E` contains `w + p` for all `w`, far out, whose orbit never
meets the bad set for the exponent `q`, then `E` misses only the logarithmic area `O((log S)^(q+1))` of `1 < |z| < e^S`. -/
theorem outside_la_le (hf : Differentiable ℂ f) (hp : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) {b R₀ : ℝ}
    (hg : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖f z‖ ≤ Real.exp (Real.log ‖z‖ ^ b)) : ∃ p : ℂ,
    Factored (conj f p) (root : Zer (conj f p) → ℂ) ∧ ∀ (q : ℕ) (E : Set ℂ),
      (∃ t : ℝ, ∀ w, Real.exp t ≤ ‖w‖ → (∀ j, (conj f p)^[j] w ∉ pit (conj f p) (root : Zer (conj f p) → ℂ) q) → w + p ∈ E) →
      ∃ C : ℝ, ∀ S : ℝ, 2 ≤ S → la {z | 1 < ‖z‖ ∧ ‖z‖ < Real.exp S ∧ z ∉ E} ≤ ENNReal.ofReal (C * Real.log S ^ (q + 1)) := by
  obtain ⟨p, hfp⟩ : ∃ p, f p ≠ p := by
    by_contra hc
    push Not at hc
    exact hp ⟨Polynomial.X, fun z => by simp [hc z]⟩
  obtain ⟨C, n, hC, H⟩ := slow_translate hf hg p
  have hd : Differentiable ℂ (conj f p) := (hf.comp (by fun_prop)).sub_const p
  have h00 : conj f p 0 ≠ 0 := by simpa [conj, sub_eq_zero] using hfp
  have hnp : ¬ ∃ q : Polynomial ℂ, ∀ z, conj f p z = q.eval z := by
    rintro ⟨q, hq⟩
    refine hp ⟨q.comp (Polynomial.X - Polynomial.C p) + Polynomial.C p, fun z => ?_⟩
    have := hq (z - p)
    simp only [conj, sub_add_cancel] at this
    simp [← this]
  refine ⟨p, factored hd h00 hC H hnp, fun q E ⟨t, ht⟩ => ?_⟩
  obtain ⟨s₀, K, hs0, hK, hcore⟩ := core hd h00 hC H hnp q
  obtain ⟨m, hm⟩ := exists_nat_ge (s₀ + |t|)
  have h1 := hcore m (by linarith [abs_nonneg t])
  have htm : t ≤ m := by linarith [le_abs_self t]
  set s₁ : ℝ := (m:ℝ) with hs1d
  have hs1 : 0 ≤ s₁ := Nat.cast_nonneg m
  have hp0 := norm_nonneg p
  set c := Real.log (1 + ‖p‖) with hc
  have hc0 : 0 ≤ c := Real.log_nonneg (by linarith)
  have hec : Real.exp c = 1 + ‖p‖ := Real.exp_log (by linarith)
  set r := s₁ + c + 1 with hr
  have hrp : Real.exp s₁ + ‖p‖ ≤ Real.exp r := by
    have h2 := Real.one_le_exp hs1
    have h3 : Real.exp (s₁ + c) ≤ Real.exp r := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, hec] at h3
    nlinarith
  have hpi := Real.pi_pos
  have hlc := Real.log_nonneg (show 1 ≤ 2 + c + s₁ by linarith)
  set D := 2 * (1 + Real.log (2 + c + s₁)) + 1 with hD
  refine ⟨2 ^ (q + 1) * (2 * Real.pi * r) + 4 * (K * D ^ (q + 1)), fun S hS => ?_⟩
  have hlS : 1 / 2 ≤ Real.log S := by
    have := Real.log_le_log two_pos hS
    linarith [Real.log_two_gt_d9]
  have hsub : {z | 1 < ‖z‖ ∧ ‖z‖ < Real.exp S ∧ z ∉ E} ⊆ ann 0 r ∪
      {z | ‖p‖ ≤ ‖z‖ ∧ 0 < ‖z‖ ∧ 0 < ‖z - p‖ ∧ z - p ∈ {w | w ∈ ann s₁ (S + c + s₁) ∧
        ∃ j, (conj f p)^[j] w ∈ pit (conj f p) (root : Zer (conj f p) → ℂ) q}} := by
    rintro z ⟨h2, h3, h4⟩
    by_cases h5 : ‖z‖ < Real.exp r
    · exact Or.inl ⟨by simpa using h2.le, h5⟩
    push Not at h5
    have h6 : Real.exp s₁ ≤ ‖z - p‖ := by linarith [norm_sub_norm_le z p]
    have h7 := Real.exp_pos s₁
    refine Or.inr ⟨by linarith, by linarith, by linarith, ⟨h6, ?_⟩, ?_⟩
    · have h8 : Real.exp (S + c) ≤ Real.exp (S + c + s₁) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_add, hec] at h8
      nlinarith [norm_sub_le z p, Real.one_le_exp (show 0 ≤ S by linarith)]
    · by_contra hne
      push Not at hne
      exact h4 (by simpa using ht (z - p) ((Real.exp_le_exp.mpr htm).trans h6) hne)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (la_ann (by linarith)).le
    ((la_translate p _).trans (mul_le_mul_right (h1 (S + c + s₁) (by linarith)) 4))).trans ?_))
  have hlog : Real.log (1 + (S + c + s₁)) ≤ Real.log (2 + c + s₁) + Real.log S := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h0 : 0 ≤ Real.log (1 + (S + c + s₁)) := Real.log_nonneg (by linarith)
  rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by rw [sub_zero]; positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (1 + Real.log (1 + (S + c + s₁))) ^ (q + 1) ≤ D ^ (q + 1) * Real.log S ^ (q + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by rw [hD]; nlinarith) _
  have h3 : 2 * Real.pi * (r - 0) ≤ 2 ^ (q + 1) * (2 * Real.pi * r) * Real.log S ^ (q + 1) := by
    have h4 : 0 ≤ 2 * Real.pi * r := by positivity
    have h5 : 1 ≤ (2 * Real.log S) ^ (q + 1) := one_le_pow₀ (by linarith)
    calc 2 * Real.pi * (r - 0) = 2 * Real.pi * r * 1 := by ring
      _ ≤ 2 * Real.pi * r * (2 * Real.log S) ^ (q + 1) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have h4 := mul_le_mul_of_nonneg_left h2 hK
  linarith

/-- A set that misses only `O((log S)^k)` of the annulus `1 < |z| < e^S` has infinite logarithmic area. -/
theorem la_eq_top {E : Set ℂ} {C : ℝ} {k : ℕ}
    (hC : ∀ S : ℝ, 2 ≤ S → la {z | 1 < ‖z‖ ∧ ‖z‖ < Real.exp S ∧ z ∉ E} ≤ ENNReal.ofReal (C * Real.log S ^ k)) :
    la E = ⊤ := by
  by_contra hne
  set A := la E with hA
  have hpi := Real.pi_gt_three
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := k)).bound (show 0 < 1 / (|C| + 1) by positivity)
  obtain ⟨S, h2, hS2, hSA⟩ := (h1.and ((eventually_ge_atTop 2).and (eventually_gt_atTop (A.toReal + 2)))).exists
  have hA0 : 0 ≤ A.toReal := ENNReal.toReal_nonneg
  have h3 : la (ann 1 S) ≤ A + ENNReal.ofReal (C * Real.log S ^ k) := by
    refine (measure_mono fun z hz => ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl (hC S hS2)))
    by_cases h : z ∈ E
    · exact Or.inl h
    · exact Or.inr ⟨(Real.one_lt_exp_iff.mpr one_pos).trans_le hz.1, hz.2, h⟩
  have hl0 : 0 ≤ Real.log S ^ k := pow_nonneg (Real.log_nonneg (by linarith)) k
  have h4 : C * Real.log S ^ k ≤ S := by
    rw [Real.norm_of_nonneg hl0, id, Real.norm_of_nonneg (by linarith), one_div, ← div_eq_inv_mul,
      le_div_iff₀ (by positivity)] at h2
    nlinarith [le_abs_self C]
  have h5 := h3.trans (add_le_add_right (ENNReal.ofReal_le_ofReal h4) A)
  rw [la_ann (by linarith), ← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_add hA0 (by linarith),
    ENNReal.ofReal_le_ofReal_iff (by linarith)] at h5
  nlinarith

lemma volume_ne_zero {E : Set ℂ} (h : la E = ⊤) : volume E ≠ 0 := fun h0 => by
  rw [show la E = 0 from withDensity_absolutelyContinuous _ _ h0] at h
  exact ENNReal.zero_ne_top h

/-- The points of `1 < |z| < e^S` that do not escape have logarithmic area `O(log S)`. -/
theorem nonescaping_la_le (hf : Differentiable ℂ f) (hp : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) {b R₀ : ℝ}
    (hg : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖f z‖ ≤ Real.exp (Real.log ‖z‖ ^ b)) :
    ∃ C : ℝ, ∀ S : ℝ, 2 ≤ S → la {z | 1 < ‖z‖ ∧ ‖z‖ < Real.exp S ∧ ¬ Tendsto (fun n => ‖f^[n] z‖) atTop atTop} ≤
      ENNReal.ofReal (C * Real.log S) := by
  obtain ⟨p, F, h⟩ := outside_la_le hf hp hg
  obtain ⟨s₀, hs0, hbig⟩ := big F 0
  have hE : ∀ w, Real.exp s₀ ≤ ‖w‖ → (∀ j, (conj f p)^[j] w ∉ pit (conj f p) (root : Zer (conj f p) → ℂ) 0) →
      w + p ∈ {z | Tendsto (fun n => ‖f^[n] z‖) atTop atTop} := fun w hw hgood => by
    have h4 : ∀ n : ℕ, 2 ^ n * ‖w‖ ≤ ‖(conj f p)^[n] w‖ := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have h5 : ‖w‖ ≤ 2 ^ n * ‖w‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)
        rw [Function.iterate_succ_apply', pow_succ]
        linarith [(hbig 0 _ (hw.trans (h5.trans ih)) (hgood n)).2.2]
    exact escape_translate (tendsto_atTop_mono h4
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const ((Real.exp_pos _).trans_le hw)))
  obtain ⟨C, hC⟩ := h 0 _ ⟨s₀, hE⟩
  exact ⟨C, fun S hS => by simpa using hC S hS⟩

/-- **The escaping set has infinite logarithmic area.** -/
theorem la_escaping_eq_top (hf : Differentiable ℂ f) (hp : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) {b R₀ : ℝ}
    (hg : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖f z‖ ≤ Real.exp (Real.log ‖z‖ ^ b)) :
    la {z | Tendsto (fun n => ‖f^[n] z‖) atTop atTop} = ⊤ := by
  obtain ⟨C, hC⟩ := nonescaping_la_le hf hp hg
  exact la_eq_top (C := C) (k := 1) fun S hS => by simpa using hC S hS

/-- **The escaping set has positive area.** -/
theorem volume_escaping_pos (hf : Differentiable ℂ f) (hp : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) {b R₀ : ℝ}
    (hg : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖f z‖ ≤ Real.exp (Real.log ‖z‖ ^ b)) :
    0 < volume {z | Tendsto (fun n => ‖f^[n] z‖) atTop atTop} :=
  pos_iff_ne_zero.mpr (volume_ne_zero (la_escaping_eq_top hf hp hg))

end SlowGrowth
