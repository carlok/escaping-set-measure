import Solutions.SlowGrowth.Bad
import Solutions.SlowGrowth.Pull
import Solutions.SlowGrowth.Iterate

/-! The estimate for functions with `f 0 ≠ 0`. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

variable {f : ℂ → ℂ}

lemma ell_scale {A : ℝ} (hA : 1 ≤ A) (n : ℕ) {S X : ℝ} (hS : 0 ≤ S) (hX : 0 < X) (h : X ≤ A * (1 + S) ^ n) :
    Real.log X ≤ (Real.log A + n) * (1 + Real.log (1 + S)) := by
  have h1 := Real.log_le_log hX h
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
  have h2 := Real.log_nonneg hA
  have h3 := Real.log_nonneg (show 1 ≤ 1 + S by linarith)
  nlinarith [mul_nonneg h2 h3, Nat.cast_nonneg (α := ℝ) n]

theorem core (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) {C : ℝ} {b : ℕ} (hC : 1 ≤ C) (H : Slow f C b)
    (hp : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) :
    ∃ s₁ K : ℝ, 0 ≤ s₁ ∧ 0 ≤ K ∧ ∀ S, s₁ ≤ S →
      la {z | z ∈ ann s₁ S ∧ ¬ Tendsto (fun n => ‖f^[n] z‖) atTop atTop} ≤ ENNReal.ofReal (K * (1 + Real.log (1 + S))) := by
  have F := factored hf h0 hC H hp
  obtain ⟨D, hD, hFew⟩ := few_of_slow hf h0 hC H
  obtain ⟨δ, hδ, hd⟩ := root_away hf h0
  obtain ⟨K₂, hK2, hPhg⟩ := Ph_growth hD hFew hδ hd
  obtain ⟨s₀, hs0, hone, hbad⟩ := bad_shell F
  set β := 1 + (Real.log (C + 2) + (b + 1 : ℕ)) with hβ
  have hC2 := Real.log_nonneg (show 1 ≤ C + 2 by linarith)
  have hβ1 : 1 ≤ β := by rw [hβ]; have := Nat.cast_nonneg (α := ℝ) (b + 1); linarith
  obtain ⟨s₂, hs2, hpull⟩ := pull F (show 0 < 1 / (2 * β) by positivity)
  obtain ⟨m, hm⟩ := exists_nat_ge (s₀ + s₂)
  set a : Zer f → ℂ := root with ha
  set M := Real.log (2 * K₂ * 7 ^ (b + 1)) + (b + 1 : ℕ) with hM
  have hA1 : 1 ≤ 2 * K₂ * 7 ^ (b + 1) := by
    nlinarith [one_le_pow₀ (M₀ := ℝ) (show (1:ℝ) ≤ 7 by norm_num) (n := b + 1)]
  have hM0 : 0 ≤ M := by have := Real.log_nonneg hA1; positivity
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hpi := Real.pi_pos
  set ℓ : ℝ → ℝ := fun S => 40000 * Real.pi * (18 * M) * (1 + Real.log (1 + S)) with hℓ
  have hlog0 : ∀ S, (m:ℝ) ≤ S → 0 ≤ Real.log (1 + S) := fun S hS => Real.log_nonneg (by linarith)
  -- area of the bad set up to radius `e^S`
  have hW : ∀ S, (m:ℝ) ≤ S → la (bad f a (1 / 10) ∩ ann m S) ≤ ENNReal.ofReal (ℓ S) := fun S hS => by
    set n := ⌈S⌉₊ with hn
    have hnS : S ≤ n := Nat.le_ceil S
    have hnS' : (n:ℝ) < S + 1 := Nat.ceil_lt_add_one (by linarith)
    have hmn : m ≤ n := by exact_mod_cast hS.trans hnS
    have hsub : bad f a (1 / 10) ∩ ann m S ⊆ ⋃ s ∈ Finset.Ico m n, bad f a (1 / 10) ∩ ann s (s + 1) := by
      rintro z ⟨hzb, hz⟩
      have h1 : 1 ≤ ‖z‖ := (Real.one_le_exp hm0).trans hz.1
      have h2 := ann_floor h1
      have hz0 : 0 < ‖z‖ := by linarith
      have h3 : m ≤ ⌊Real.log ‖z‖⌋₊ := Nat.le_floor ((Real.le_log_iff_exp_le hz0).mpr hz.1)
      have h4 : ⌊Real.log ‖z‖⌋₊ < n := by
        have h5 := (Real.log_lt_iff_lt_exp hz0).mpr hz.2
        have h6 := Nat.floor_le (Real.log_nonneg h1)
        exact_mod_cast (h6.trans_lt h5).trans_le hnS
      simp only [mem_iUnion]
      exact ⟨_, Finset.mem_Ico.mpr ⟨h3, h4⟩, hzb, h2⟩
    have hge : ∀ k : ℕ, m ≤ k → s₀ ≤ (k:ℝ) := fun k hk => by
      have : (m:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun s hs =>
      hbad s (hge s (Finset.mem_Ico.mp hs).1)).trans ?_))
    have hTm := T_mono (a := a) F.summ
    have hcm := cnt_mono (a := a) F.ne F.summ
    have hPm := Ph_mono (a := a) F.summ
    have hinc : ∀ s ∈ Finset.Ico m n, 0 ≤ 40000 * Real.pi * inc a s := fun s hs => by
      obtain ⟨h1, h2, h3⟩ := hone s (hge s (Finset.mem_Ico.mp hs).1)
      have i1 := Real.log_le_log (by linarith) (hTm (show (s:ℝ) - 3 ≤ s + 4 by linarith))
      have i2 := Real.log_le_log (by linarith) (hcm (show (s:ℝ) - 2 ≤ s + 4 by linarith))
      have i3 := Real.log_le_log (by linarith) (hPm (show (s:ℝ) ≤ s + 5 by linarith))
      unfold inc
      exact mul_nonneg (by positivity) (by linarith)
    rw [← ENNReal.ofReal_sum_of_nonneg hinc, ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have t1 := telescope (u := fun k : ℕ => Real.log (T a ((k:ℝ) - 3))) (m := m)
      (fun k hk => Real.log_le_log (by linarith [(hone k (hge k hk)).1]) (hTm (by push_cast; linarith)))
      (fun k hk => Real.log_nonneg (hone k (hge k hk)).1) 7 hmn
    have t2 := telescope (u := fun k : ℕ => Real.log (cnt a ((k:ℝ) - 2))) (m := m)
      (fun k hk => Real.log_le_log (by linarith [(hone k (hge k hk)).2.1]) (hcm (by push_cast; linarith)))
      (fun k hk => Real.log_nonneg (hone k (hge k hk)).2.1) 6 hmn
    have t3 := telescope (u := fun k : ℕ => Real.log (Ph a (k:ℝ))) (m := m)
      (fun k hk => Real.log_le_log (by linarith [(hone k (hge k hk)).2.2]) (hPm (by push_cast; linarith)))
      (fun k hk => Real.log_nonneg (hone k (hge k hk)).2.2) 5 hmn
    have e1 : ∀ k : ℕ, (((k + 7 : ℕ) : ℝ) - 3) = k + 4 := fun k => by push_cast; ring
    have e2 : ∀ k : ℕ, (((k + 6 : ℕ) : ℝ) - 2) = k + 4 := fun k => by push_cast; ring
    have e3 : ∀ k : ℕ, ((k + 5 : ℕ) : ℝ) = k + 5 := fun k => by push_cast; ring
    simp only [e1] at t1
    simp only [e2] at t2
    simp only [e3] at t3
    have hsum : ∑ s ∈ Finset.Ico m n, inc a s ≤ 7 * Real.log (T a (n + 4)) + 6 * Real.log (cnt a (n + 4))
        + 5 * Real.log (Ph a (n + 5)) := by
      unfold inc
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      push_cast at t1 t2 t3
      linarith
    obtain ⟨o1, o2, o3⟩ := hone n (hge n hmn)
    have hPn : 2 * Ph a (n + 5) ≤ 2 * K₂ * 7 ^ (b + 1) * (1 + S) ^ (b + 1) := by
      have h1 := hPhg (n + 5) (by positivity)
      have h2 : (1 + ((n:ℝ) + 5)) ^ (b + 1) ≤ 7 ^ (b + 1) * (1 + S) ^ (b + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
      nlinarith
    have hP5 : 1 ≤ Ph a (n + 5) := o3.trans (hPm (by linarith))
    have hP45 : Ph a (n + 4) ≤ Ph a (n + 5) := hPm (by linarith)
    have hT4 : 1 ≤ T a (n + 4) := o1.trans (hTm (by linarith))
    have hc4 : 1 ≤ cnt a (n + 4) := o2.trans (hcm (by linarith))
    have hTP : T a (n + 4) ≤ 2 * Ph a (n + 5) := (T_le_Ph F.summ _).trans (by linarith)
    have hcP : cnt a (n + 4) ≤ 2 * Ph a (n + 5) := (cnt_le_T F.ne F.summ _).trans hTP
    have hS0 : 0 ≤ S := hm0.trans hS
    have g1 := ell_scale hA1 (b + 1) hS0 (by linarith) (hTP.trans hPn)
    have g2 := ell_scale hA1 (b + 1) hS0 (by linarith) (hcP.trans hPn)
    have g3 := ell_scale hA1 (b + 1) hS0 (by linarith) ((show Ph a (n + 5) ≤ 2 * Ph a (n + 5) by linarith).trans hPn)
    rw [← hM] at g1 g2 g3
    have hS' : ∑ s ∈ Finset.Ico m n, inc a s ≤ 18 * M * (1 + Real.log (1 + S)) := by linarith
    calc 40000 * Real.pi * ∑ s ∈ Finset.Ico m n, inc a s
        ≤ 40000 * Real.pi * (18 * M * (1 + Real.log (1 + S))) := by gcongr
      _ = ℓ S := by rw [hℓ]; ring
  refine ⟨m, 2 * (40000 * Real.pi * (18 * M)), hm0, by positivity, fun S hS => ?_⟩
  have := escape (P := fun S => C * (1 + S) ^ b + S + 1) (ℓ := ℓ) (β := β) (κ := 1 / (2 * β)) (W := bad f a (1 / 10))
    hf.continuous.measurable (meas_bad hf _)
    (fun z hz => by simp only [bad, mem_ofPred_eq, not_or, not_lt] at hz; exact hz.1)
    (fun S hS => by
      have hS0 : 0 ≤ S := hm0.trans hS
      have h1 : 0 ≤ C * (1 + S) ^ b := by positivity
      exact ⟨by linarith, fun z hz => (H S hS0 z hz.2.le).trans_lt (Real.exp_lt_exp.mpr (by linarith))⟩)
    (fun S hS => mul_nonneg (by positivity) (by linarith [hlog0 S hS])) (by positivity)
    (by field_simp; exact le_rfl)
    (fun S hS => by
      have hS0 : 0 ≤ S := hm0.trans hS
      have h1 : 1 + (C * (1 + S) ^ b + S + 1) ≤ (C + 2) * (1 + S) ^ (b + 1) := by
        have h2 : 1 ≤ (1 + S) ^ b := one_le_pow₀ (by linarith)
        rw [pow_succ]
        nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ C) (by linarith : 0 ≤ (1 + S) ^ b)) hS0,
          mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 1 + S)]
      have h3 := ell_scale (by linarith) (b + 1) hS0 (by positivity) h1
      have h4 := hlog0 S hS
      have h5 : 1 + Real.log (1 + (C * (1 + S) ^ b + S + 1)) ≤ β * (1 + Real.log (1 + S)) := by rw [hβ]; linarith
      calc ℓ (C * (1 + S) ^ b + S + 1)
          = 40000 * Real.pi * (18 * M) * (1 + Real.log (1 + (C * (1 + S) ^ b + S + 1))) := rfl
        _ ≤ 40000 * Real.pi * (18 * M) * (β * (1 + Real.log (1 + S))) := by gcongr
        _ = β * ℓ S := by rw [hℓ]; ring)
    hW (fun E hE => hpull m (by linarith) E hE) hS
  refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hℓ]; ring

end SlowGrowth
