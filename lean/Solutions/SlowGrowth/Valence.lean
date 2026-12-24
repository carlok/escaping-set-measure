import Solutions.SlowGrowth.Factor
import Solutions.SlowGrowth.Point
import Solutions.SlowGrowth.Markov

/-! How often `f` takes a value in a disc. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

lemma count_pts {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h0 : g 0 ≠ 0) {r M : ℝ} (hr : 0 < r) (hM : 1 ≤ M)
    (H : ∀ z, ‖z‖ ≤ Real.exp 1 * r → ‖g z‖ ≤ M) (J : Finset ℂ) (hJ : ∀ z ∈ J, ‖z‖ ≤ r ∧ g z = 0) :
    (J.card : ℝ) ≤ Real.log (M / ‖g 0‖) := by
  classical
  have hpos : ∀ z, g z = 0 → 0 < analyticOrderNatAt g z := fun z hz => by
    refine Nat.pos_of_ne_zero fun h => ?_
    have h1 := Nat.cast_analyticOrderNatAt (order_ne_top hg h0 z)
    rw [h] at h1
    exact analyticOrderAt_ne_zero.mpr ⟨ana hg z, hz⟩ (by simpa using h1.symm)
  let e : {z // z ∈ J} → Zer g := fun z => ⟨⟨z.1, (hJ z.1 z.2).2⟩, ⟨0, hpos _ (hJ z.1 z.2).2⟩⟩
  have he : ∀ z, root (e z) = z.1 := fun z => rfl
  have hinj : Function.Injective e := fun x y hxy => Subtype.ext (by rw [← he x, ← he y, hxy])
  have h1 := card_le hg h0 hr hM H (J.attach.image e) fun i hi => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hi
    rw [he]; exact (hJ z.1 z.2).1
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_attach] at h1

lemma la_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) : la {z | f z = 0} = 0 := by
  have h1 : {z | f z = 0}.Countable := by
    have h2 : {z | f z = 0} ⊆ ⋃ n : ℕ, Subtype.val '' {z : {z : ℂ // f z = 0} | ‖(z:ℂ)‖ ≤ n} := fun z hz => by
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact mem_iUnion.mpr ⟨n, ⟨z, hz⟩, hn, rfl⟩
    exact (countable_iUnion fun n : ℕ => ((zeros_finite hf h0 n).image _).countable).mono h2
  exact withDensity_absolutelyContinuous _ _ (h1.measure_zero volume)

variable {ι : Type} {a : ι → ℂ} {f : ℂ → ℂ}

lemma upper (H : Factored f a) {t : ℝ} {z : ℂ} (hz : ‖z‖ ≤ Real.exp t) :
    ‖f z‖ ≤ Real.exp (Real.log ‖f 0‖ + Ph a t) := by
  by_cases h0 : f z = 0
  · rw [h0, norm_zero]; positivity
  have h1 := H.log_norm z h0
  have h2 := hasSum_le (fun i => ?_) h1 (summ_Ph H.summ t).hasSum
  · rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr h0)]
    unfold Ph; linarith
  · have h3 : 1 - z / a i ≠ 0 := fun h => h0 (by
      rw [sub_eq_zero, eq_div_iff (H.ne i), one_mul] at h; rw [← h]; exact H.root i)
    refine Real.log_le_log (norm_pos_iff.mpr h3) ((norm_sub_le _ _).trans ?_)
    rw [norm_one, norm_div]; gcongr

/-- A point of the shell where the local sum is under control. -/
lemma good_point (H : Factored f a) (s : ℝ) :
    ∃ z ∈ ann s (s + 1), f z ≠ 0 ∧ G a s z ≤ 5 * (T a (s + 4) + 1) := by
  by_contra hc
  push Not at hc
  have hT := T_nonneg (a := a) (s + 4)
  have hL : cnt a (s + 4) - cnt a (s - 2) ≤ T a (s + 4) := by
    linarith [cnt_le_T H.ne H.summ (s + 4), cnt_nonneg (a := a) (s - 2)]
  have h1 := markov H.ne H.summ (summ_ker H.ne H.summ) s (show 0 < 5 * (T a (s + 4) + 1) by linarith)
  have h2 : la (ann s (s + 1)) ≤ la {z | f z = 0} + la {z | z ∈ ann s (s + 1) ∧ 5 * (T a (s + 4) + 1) ≤ G a s z} :=
    (measure_mono fun z hz => by
      by_cases h : f z = 0
      · exact Or.inl h
      · exact Or.inr ⟨hz, (hc z hz h).le⟩).trans (measure_union_le _ _)
  rw [la_zeros H.diff H.zero, zero_add, la_ann (by linarith)] at h2
  have h3 := h2.trans h1
  rw [ENNReal.ofReal_le_ofReal_iff' ] at h3
  have hpi := Real.pi_pos
  have h4 : 9 * Real.pi * (cnt a (s + 4) - cnt a (s - 2)) / (5 * (T a (s + 4) + 1)) < 2 * Real.pi := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  rcases h3 with h3 | h3 <;> nlinarith

theorem valence (H : Factored f a) : ∃ s₀ K : ℝ, 0 ≤ s₀ ∧ 1 ≤ K ∧ ∀ s, s₀ ≤ s → ∀ w : ℂ, ∀ J : Finset ℂ,
    (∀ z ∈ J, ‖z‖ ≤ Real.exp (s + 1) ∧ f z = w) → (J.card : ℝ) ≤ K * T a (s + 4) := by
  have := H.inf
  obtain ⟨s₁, hs1, h1⟩ := cnt_unbounded H.ne H.summ 1
  obtain ⟨s₂, hs2, h2⟩ := Ph_superlinear H.ne H.summ 1
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  refine ⟨s₁ + s₂ + |Real.log ‖f 0‖| + |Real.log ‖a i₀‖|, 11 + Real.exp 3 + 10 * Real.exp 4, by positivity,
    by linarith [Real.exp_pos 3, Real.exp_pos 4], fun s hs w J hJ => ?_⟩
  have ha1 := abs_nonneg (Real.log ‖f 0‖)
  have ha2 := abs_nonneg (Real.log ‖a i₀‖)
  have ha3 := neg_abs_le (Real.log ‖f 0‖)
  have ha4 := le_abs_self (Real.log ‖a i₀‖)
  have hT1 : 1 ≤ T a (s + 4) := by
    have := (h1 (s + 4) (by linarith)).trans (cnt_le_T H.ne H.summ _); simpa using this
  have hE0 : 0 ≤ Real.log ‖f 0‖ + Ph a s := by
    have := h2 s (by linarith); simp at this; linarith
  obtain ⟨z₀, hz0, hf0, hG⟩ := good_point H s
  have hlow := log_lower H hz0 hf0
  have hPh := Ph_le H.summ s (show (0:ℝ) ≤ 3 by norm_num)
  set E := Real.log ‖f 0‖ + Ph a (s + 3) with hE
  have hE1 : 0 ≤ E := by linarith [Ph_mono H.summ (show s ≤ s + 3 by linarith)]
  have hp0 := norm_pos_iff.mpr hf0
  have hup : ∀ z, ‖z‖ ≤ Real.exp (s + 3) → ‖f z‖ ≤ Real.exp E := fun z hz => upper H hz
  have hz0le : ‖z₀‖ ≤ Real.exp (s + 1) := hz0.2.le
  have e13 : Real.exp (s + 1) ≤ Real.exp (s + 3) := Real.exp_le_exp.mpr (by linarith)
  have hz0E := hup z₀ (hz0le.trans e13)
  -- the final numerical bound
  have hfin : Real.log (4 * Real.exp E / ‖f z₀‖) ≤ (11 + Real.exp 3 + 10 * Real.exp 4) * T a (s + 4) := by
    rw [Real.log_div (by positivity) hp0.ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
    have h5 : Real.exp 4 * G a s z₀ ≤ Real.exp 4 * (10 * T a (s + 4)) := by gcongr; linarith
    nlinarith
  -- counting around a centre `c`
  have key : ∀ c : ℂ, ‖c‖ ≤ Real.exp (s + 1) → f c ≠ w → ∀ M : ℝ, 1 ≤ M → Real.exp E + ‖w‖ ≤ M →
      M / ‖f c - w‖ ≤ 4 * Real.exp E / ‖f z₀‖ → (J.card : ℝ) ≤ (11 + Real.exp 3 + 10 * Real.exp 4) * T a (s + 4) := by
    intro c hc hcw M hM hM2 hM3
    have hcw' : 0 < ‖f c - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcw)
    have hd : Differentiable ℂ fun z => f (z + c) - w := (H.diff.comp (by fun_prop)).sub_const w
    have h6 := count_pts hd (by simpa [sub_eq_zero] using hcw) (r := 2 * Real.exp (s + 1)) (M := M) (by positivity) hM
      (fun z hz => by
        refine (norm_sub_le _ _).trans (le_trans ?_ hM2)
        gcongr
        refine hup _ ((norm_add_le _ _).trans ?_)
        have e3 : Real.exp (s + 3) = Real.exp 2 * Real.exp (s + 1) := by rw [← Real.exp_add]; ring_nf
        have e1 := Real.exp_one_lt_d9
        rw [e3]; nlinarith [exp_two_ge.1, Real.exp_pos (s + 1)])
      (J.image fun z => z - c) (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨h7, h8⟩ := hJ z hz
        exact ⟨(norm_sub_le _ _).trans (by linarith), by simp [h8]⟩)
    rw [Finset.card_image_of_injective _ (sub_left_injective)] at h6
    simp only [zero_add] at h6
    exact h6.trans ((Real.log_le_log (by positivity) hM3).trans hfin)
  have hEe : 1 ≤ Real.exp E := Real.one_le_exp hE1
  by_cases hw : ‖w‖ ≤ ‖f z₀‖ / 2
  · have h7 : ‖f z₀‖ / 2 ≤ ‖f z₀ - w‖ := by linarith [norm_sub_norm_le (f z₀) w]
    refine key z₀ hz0le (fun h => ?_) (2 * Real.exp E) (by linarith) (by linarith) ?_
    · have h8 := hp0
      rw [h, sub_self, norm_zero] at h7; rw [h] at h8; linarith
    · rw [div_le_div_iff₀ (by linarith) hp0]; nlinarith
  · push Not at hw
    have hw0 : 0 < ‖w‖ := by linarith
    refine key (a i₀) ?_ (fun h => ?_) (Real.exp E + ‖w‖) (by linarith) le_rfl ?_
    · rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr (H.ne i₀))]; linarith
    · rw [H.root i₀] at h; rw [← h, norm_zero] at hw0; exact lt_irrefl _ hw0
    · rw [H.root i₀, zero_sub, norm_neg, div_le_div_iff₀ hw0 hp0]
      nlinarith [mul_le_mul_of_nonneg_right hz0E hw0.le, mul_lt_mul_of_pos_left hw (Real.exp_pos E)]

end SlowGrowth
