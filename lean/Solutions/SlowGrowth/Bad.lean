import Solutions.SlowGrowth.Valence

/-! The bad set is small. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

variable {ι : Type} {a : ι → ℂ} {f : ℂ → ℂ}

lemma floor_ann {s : ℕ} {z : ℂ} (hz : z ∈ ann s (s + 1)) : ⌊Real.log ‖z‖⌋₊ = s := by
  have h0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz.1
  have h1 : (s:ℝ) ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le h0).mpr hz.1
  have h2 : Real.log ‖z‖ < s + 1 := (Real.log_lt_iff_lt_exp h0).mpr hz.2
  exact (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) s])).mpr ⟨h1, h2⟩

/-- The increments that control the bad set in the shell `s`. -/
noncomputable def inc (a : ι → ℂ) (s : ℝ) : ℝ :=
  (Real.log (T a (s + 4)) - Real.log (T a (s - 3))) + (Real.log (cnt a (s + 4)) - Real.log (cnt a (s - 2)))
    + (Real.log (Ph a (s + 5)) - Real.log (Ph a s))

/-- The loss allowed in the lower bound for `log |f|` in the shell `s`. -/
noncomputable def th (q : ℕ) (s : ℝ) : ℝ := 1 / 8 / (1 + Real.log (1 + s)) ^ q

lemma th_pos (q : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 < th q s := by
  have := Real.log_nonneg (show 1 ≤ 1 + s by linarith)
  unfold th; positivity

lemma th_le (q : ℕ) {s : ℝ} (hs : 0 ≤ s) : th q s ≤ 1 / 8 := by
  have := Real.log_nonneg (show 1 ≤ 1 + s by linarith)
  exact div_le_self (by norm_num) (one_le_pow₀ (by linarith))

/-- The points of the shell `s` where `log |f z|` falls short of its upper bound by the factor `1 - θ`, or where the
logarithmic derivative is small. -/
def pits (f : ℂ → ℂ) (a : ι → ℂ) (s : ℕ) (θ : ℝ) : Set ℂ :=
  {z | ‖f z‖ < Real.exp ((1 - θ) * Ph a (s + 3)) ∨ ‖z‖ * ‖deriv f z‖ < 1 / 10 * T a (s + 4) * ‖f z‖}

/-- The bad set for the exponent `q`. -/
def pit (f : ℂ → ℂ) (a : ι → ℂ) (q : ℕ) : Set ℂ := {z | z ∈ pits f a ⌊Real.log ‖z‖⌋₊ (th q ⌊Real.log ‖z‖⌋₊)}

lemma pits_sub (H : Factored f a) (s : ℝ) {θ : ℝ} (hθ : 0 < θ) (hP0 : Ph a s ≤ Ph a (s + 3))
    (hP3 : Ph a (s + 3) ≤ Ph a s + 21 * T a (s + 4)) (hT41 : 1 + |Real.log ‖f 0‖| ≤ T a (s + 4))
    (hB : 120 * T a (s + 4) < θ * Ph a s) (hA : T a (s + 4) / 2 ≤ cnt a (s - 2)) :
    {z | ‖f z‖ < Real.exp ((1 - θ) * Ph a (s + 3)) ∨ ‖z‖ * ‖deriv f z‖ < 1 / 10 * T a (s + 4) * ‖f z‖} ∩ ann s (s + 1) ⊆
      {z | f z = 0} ∪ ({z | z ∈ ann s (s + 1) ∧ 2 / 25 * T a (s + 4) ≤ G a s z} ∪
        {z | z ∈ ann s (s + 1) ∧ θ * Ph a s / 162 ≤ G a s z}) := by
  have hlf := abs_nonneg (Real.log ‖f 0‖)
  have he4 : Real.exp 4 ≤ 81 := by
    have h5 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [h5]; nlinarith [exp_two_ge.1, exp_two_ge.2]
  have hG0 : ∀ z, 0 ≤ G a s z := fun z => tsum_nonneg fun i => ker_nonneg s z i
  rintro z ⟨hzb, hz⟩
  by_cases h0 : f z = 0
  · exact Or.inl h0
  refine Or.inr ?_
  have hp := norm_pos_iff.mpr h0
  rcases hzb with hzb | hzb
  · right
    refine ⟨hz, ?_⟩
    have h3 := log_lower H hz h0
    have h4 := (Real.log_lt_iff_lt_exp hp).mpr hzb
    have h5 := neg_abs_le (Real.log ‖f 0‖)
    have h6 : Real.exp 4 * G a s z ≤ 81 * G a s z := mul_le_mul_of_nonneg_right he4 (hG0 z)
    have h7 : θ * Ph a s ≤ θ * Ph a (s + 3) := by gcongr
    rw [div_le_iff₀ (by norm_num)]
    linarith
  · left
    refine ⟨hz, ?_⟩
    have h3 := lt_of_mul_lt_mul_right ((der_lower H hz h0).trans_lt hzb) hp.le
    have h6 : Real.exp 1 * G a s z ≤ 2.8 * G a s z := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (hG0 z)
    linarith

lemma arith_final {p k x y I₁ I₂ I₃ : ℝ} (hp : 0 < p) (hk : 1 ≤ k) (h1 : 0 ≤ I₁) (h2 : 0 ≤ I₂) (h3 : 0 ≤ I₃)
    (hx : x ≤ I₂) (hy : y ≤ 8 * I₃) :
    112.5 * p * x + 1458 * (p * k) * y ≤ 40000 * p * k * (I₁ + I₂ + I₃) := by
  have hpk : 0 < p * k := by positivity
  have h4 : p * x ≤ p * k * I₂ := by
    calc p * x ≤ p * I₂ := by gcongr
      _ ≤ p * k * I₂ := by nlinarith [mul_nonneg hp.le h2]
  have h5 : p * k * y ≤ p * k * (8 * I₃) := by gcongr
  nlinarith [mul_nonneg hpk.le h1, mul_nonneg hpk.le h2, mul_nonneg hpk.le h3]

lemma arith_full {p k θ I : ℝ} (hp : 0 < p) (hk : 0 < k) (hkθ : k * θ = 1) (h : θ / 481 ≤ I) :
    2 * p ≤ 40000 * p * k * I := by
  have h1 : 40000 * p * k * (θ / 481) = 40000 * p / 481 * (k * θ) := by ring
  have h2 : 40000 * p * k * (θ / 481) ≤ 40000 * p * k * I := by gcongr
  rw [h1, hkθ] at h2
  linarith

lemma frac_le {P θ : ℝ} (hP : 0 < P) (hθ : 0 < θ) (hθ1 : θ ≤ 1) : P / (P + 1 / 480 * (θ * P)) ≤ 1 - θ / 481 := by
  rw [div_le_iff₀ (by positivity)]
  have : 0 ≤ P * θ * (1 - θ) := by
    have : 0 ≤ 1 - θ := by linarith
    positivity
  nlinarith

lemma ratio_le {t P P' : ℝ} (ht : 0 < t) (htP : t ≤ P) (h : P + 1 / 4 * t ≤ P') : t / P ≤ 8 * (Real.log P' - Real.log P) := by
  have hP : 0 < P := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < P' / P by have : 0 < P' := by linarith
                                                                positivity)
  rw [inv_div, Real.log_div (by linarith) hP.ne'] at h1
  have h2 : P / P' ≤ 1 - 1 / 8 * (t / P) := by
    rw [div_le_iff₀ (by linarith)]
    have h3 : t / P * P = t := by field_simp
    have h4 : t / P ≤ 1 := by rw [div_le_one hP]; exact htP
    have h5 : 0 < t / P := by positivity
    have h6 : 0 ≤ 1 - 1 / 8 * (t / P) := by linarith
    have h7 := mul_le_mul_of_nonneg_left h h6
    nlinarith
  linarith

/-- The estimate for one shell. -/
theorem shell_le (H : Factored f a) {n : ℕ} {s θ : ℝ} (hsn : s = n) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hT3 : 1 + |Real.log ‖f 0‖| ≤ T a (s - 3)) (hn2 : 1 ≤ cnt a (s - 2)) (hP1 : 1 ≤ Ph a s) :
    la (pits f a n θ ∩ ann s (s + 1)) ≤ ENNReal.ofReal (40000 * Real.pi * (1 / θ) * inc a s) := by
  have hlf := abs_nonneg (Real.log ‖f 0‖)
  unfold pits
  rw [← hsn]
  have hpi := Real.pi_pos
  set T4 := T a (s + 4) with hT4
  obtain ⟨k, hk⟩ : ∃ k, k = 1 / θ := ⟨_, rfl⟩
  rw [← hk]
  have hk1 : 1 ≤ k := by rw [hk, le_div_iff₀ hθ]; linarith
  have hkθ : k * θ = 1 := by rw [hk]; field_simp
  have hTm : T a (s - 3) ≤ T4 := T_mono H.summ (by linarith)
  have hcm : cnt a (s - 2) ≤ cnt a (s + 4) := cnt_mono H.ne H.summ (by linarith)
  have hcT : cnt a (s + 4) ≤ T4 := cnt_le_T H.ne H.summ _
  have hPg : Ph a s + 1 / 4 * T4 ≤ Ph a (s + 5) := Ph_grow H.summ s
  have hP3 : Ph a (s + 3) ≤ Ph a s + 21 * T4 := by
    have h3 := Ph_le H.summ s (show (0:ℝ) ≤ 3 by norm_num)
    have h4 : Real.exp 3 ≤ 21 := by
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (by positivity) Real.exp_one_lt_d9.le 3
        _ ≤ 21 := by norm_num
    have h5 : 0 ≤ T4 := by linarith
    nlinarith
  have hP0 : Ph a s ≤ Ph a (s + 3) := Ph_mono H.summ (by linarith)
  have hT41 : 1 + |Real.log ‖f 0‖| ≤ T4 := hT3.trans hTm
  -- the three increments are nonnegative
  have i1 : 0 ≤ Real.log T4 - Real.log (T a (s - 3)) := sub_nonneg.mpr (Real.log_le_log (by linarith) hTm)
  have i2 : 0 ≤ Real.log (cnt a (s + 4)) - Real.log (cnt a (s - 2)) := sub_nonneg.mpr (Real.log_le_log (by linarith) hcm)
  have hlog : ∀ x y : ℝ, 0 < x → 0 < y → 1 - x / y ≤ Real.log y - Real.log x := fun x y hx hy => by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < y / x by positivity)
    rwa [inv_div, Real.log_div hy.ne' hx.ne'] at this
  have i3 : 0 ≤ Real.log (Ph a (s + 5)) - Real.log (Ph a s) := sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  have hfull : la ({z | ‖f z‖ < Real.exp ((1 - θ) * Ph a (s + 3)) ∨ ‖z‖ * ‖deriv f z‖ < 1 / 10 * T4 * ‖f z‖} ∩ ann s (s + 1)) ≤
      ENNReal.ofReal (2 * Real.pi) := by
    refine (measure_mono inter_subset_right).trans ?_
    rw [la_ann (by linarith)]; simp
  unfold inc
  generalize hI1 : Real.log T4 - Real.log (T a (s - 3)) = I1 at *
  generalize hI2 : Real.log (cnt a (s + 4)) - Real.log (cnt a (s - 2)) = I2 at *
  generalize hI3 : Real.log (Ph a (s + 5)) - Real.log (Ph a s) = I3 at *
  have hkp : 0 < Real.pi * k := by positivity
  by_cases hA : cnt a (s - 2) < T4 / 2
  · -- few zeros inside
    refine hfull.trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 := T_shift H.ne H.summ s
    have h4 := hlog (T a (s - 3)) T4 (by linarith) (by linarith)
    have h5 : T a (s - 3) / T4 ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    exact arith_full hpi (by linarith) hkθ (by linarith)
  push Not at hA
  by_cases hB : θ * Ph a s ≤ 120 * T4
  · refine hfull.trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 : Real.log (Ph a s + 1 / 480 * (θ * Ph a s)) ≤ Real.log (Ph a (s + 5)) :=
      Real.log_le_log (by nlinarith) (by linarith)
    have h5 := hlog (Ph a s) (Ph a s + 1 / 480 * (θ * Ph a s)) (by linarith) (by nlinarith)
    have h6 := frac_le (P := Ph a s) (by linarith) hθ hθ1
    exact arith_full hpi (by linarith) hkθ (by linarith)
  push Not at hB
  have hker := summ_ker H.ne H.summ
  have hsub := pits_sub H s hθ hP0 hP3 hT41 hB hA
  set L := cnt a (s + 4) - cnt a (s - 2) with hL
  have hL0 : 0 ≤ L := by linarith
  have hPp : 0 < Ph a s := by linarith
  have hT4p : 0 < T4 := by linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [la_zeros H.diff H.zero, zero_add]
  refine (measure_union_le _ _).trans ((add_le_add (markov H.ne H.summ hker s (by linarith))
    (markov H.ne H.summ hker s (by positivity))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : L / T4 ≤ I2 := by
    rw [← hI2]
    refine le_trans ?_ (hlog _ _ (by linarith) (by linarith))
    rw [one_sub_div (by linarith), ← hL]; gcongr; linarith
  have hTP : T4 ≤ Ph a s := by
    have h5 : θ * Ph a s ≤ Ph a s := mul_le_of_le_one_left hPp.le hθ1
    linarith
  have h4 : T4 / Ph a s ≤ 8 * I3 := by rw [← hI3]; exact ratio_le hT4p hTP hPg
  have h5 : 9 * Real.pi * L / (2 / 25 * T4) = 112.5 * Real.pi * (L / T4) := by field_simp; ring
  have h6 : 9 * Real.pi * L / (θ * Ph a s / 162) ≤ 1458 * (Real.pi * k) * (T4 / Ph a s) := by
    rw [show 9 * Real.pi * L / (θ * Ph a s / 162) = 1458 * (Real.pi * k) * (L / Ph a s) by rw [hk]; field_simp; ring]
    gcongr; linarith
  rw [h5]
  exact (add_le_add le_rfl h6).trans (arith_final hpi hk1 i1 i2 i3 h3 h4)

theorem pit_shell (H : Factored f a) : ∃ s₀ : ℝ, 3 ≤ s₀ ∧ (∀ s, s₀ ≤ s → 1 ≤ T a (s - 3) ∧ 1 ≤ cnt a (s - 2) ∧ 1 ≤ Ph a s) ∧
    ∀ s : ℕ, s₀ ≤ s → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      la (pits f a s θ ∩ ann s (s + 1)) ≤ ENNReal.ofReal (40000 * Real.pi * (1 / θ) * inc a s) := by
  have := H.inf
  obtain ⟨s₁, hs1, h1⟩ := cnt_unbounded H.ne H.summ (⌈|Real.log ‖f 0‖|⌉₊ + 1)
  obtain ⟨s₂, hs2, h2⟩ := Ph_superlinear H.ne H.summ 5
  have hlf := abs_nonneg (Real.log ‖f 0‖)
  have hcl := Nat.le_ceil |Real.log ‖f 0‖|
  push_cast at h1
  have hall : ∀ s, s₁ + s₂ + 4 ≤ s → 1 + |Real.log ‖f 0‖| ≤ T a (s - 3) ∧ 1 ≤ cnt a (s - 2) ∧ 1 ≤ Ph a s := by
    intro s hs
    refine ⟨?_, ?_, ?_⟩
    · linarith [(h1 (s - 3) (by linarith)).trans (cnt_le_T H.ne H.summ _)]
    · linarith [h1 (s - 2) (by linarith)]
    · have := h2 s (by linarith); push_cast at this; linarith
  refine ⟨s₁ + s₂ + 4, by linarith, fun s hs => ⟨by linarith [(hall s hs).1], (hall s hs).2⟩, fun n hs θ hθ hθ1 => ?_⟩
  obtain ⟨hT3, hn2, hP1⟩ := hall n hs
  exact shell_le H rfl hθ hθ1 hT3 hn2 hP1

lemma telescope {u : ℕ → ℝ} {m : ℕ} (hu : ∀ k, m ≤ k → u k ≤ u (k + 1)) (h0 : ∀ k, m ≤ k → 0 ≤ u k) (p : ℕ) {n : ℕ}
    (hn : m ≤ n) : ∑ s ∈ Finset.Ico m n, (u (s + p) - u s) ≤ p * u (n + p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h1 : ∑ s ∈ Finset.Ico m n, (u (s + (p + 1)) - u s) =
        ∑ s ∈ Finset.Ico m n, (u (s + p) - u s) + ∑ s ∈ Finset.Ico m n, (u (s + 1 + p) - u (s + p)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [show s + (p + 1) = s + 1 + p by ring]; ring
    have h2 := Finset.sum_Ico_sub (fun s => u (s + p)) hn
    have h3 := hu (n + p) (by omega)
    have h4 := h0 (m + p) (by omega)
    have h5 := h0 (n + p) (by omega)
    rw [h1, h2, show n + (p + 1) = n + p + 1 by ring]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) p)]

end SlowGrowth
