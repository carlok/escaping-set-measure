import Solutions.SlowGrowth.Bad
import Solutions.SlowGrowth.Pull
import Solutions.SlowGrowth.Iterate

/-! The estimate for functions with `f 0 ≠ 0`: few orbits ever meet the bad set. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

variable {ι : Type} {a : ι → ℂ} {f : ℂ → ℂ}

lemma ell_scale {A : ℝ} (hA : 1 ≤ A) (n : ℕ) {S X : ℝ} (hS : 0 ≤ S) (hX : 0 < X) (h : X ≤ A * (1 + S) ^ n) :
    Real.log X ≤ (Real.log A + n) * (1 + Real.log (1 + S)) := by
  have h1 := Real.log_le_log hX h
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
  have h2 := Real.log_nonneg hA
  have h3 := Real.log_nonneg (show 1 ≤ 1 + S by linarith)
  nlinarith [mul_nonneg h2 h3, Nat.cast_nonneg (α := ℝ) n]

lemma ann_th (q : ℕ) {s : ℕ} : pit f (ι := ι) a q ∩ ann s (s + 1) ⊆ pits f a s (th q s) ∩ ann s (s + 1) := by
  rintro z ⟨h, hz⟩
  refine ⟨?_, hz⟩
  have h1 : z ∈ pits f a ⌊Real.log ‖z‖⌋₊ (th q ⌊Real.log ‖z‖⌋₊) := h
  rwa [floor_ann hz] at h1

lemma meas_pit (hf : Differentiable ℂ f) (q : ℕ) : MeasurableSet (pit f a q) := by
  have h1 := meas_shell fun n => T a (n + 4)
  have h0 := meas_shell fun n => Real.exp ((1 - th q n) * Ph a (n + 3))
  have h2 := hf.continuous.measurable
  have h3 : Measurable (deriv f) := measurable_deriv f
  exact (measurableSet_lt h2.norm h0).union
    (measurableSet_lt (measurable_norm.mul h3.norm) ((h1.const_mul (1 / 10)).mul h2.norm))

/-- Far out, the image of a good point is much larger than the point. -/
lemma big (F : Factored f a) (N : ℕ) : ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ q : ℕ, ∀ z : ℂ, Real.exp s₀ ≤ ‖z‖ → z ∉ pit f a q →
    N * (⌊Real.log ‖z‖⌋₊ + 1 : ℝ) ≤ Real.log ‖f z‖ ∧ ‖z‖ ≤ ‖f z‖ ∧ 2 * ‖z‖ ≤ ‖f z‖ := by
  have := F.inf
  obtain ⟨s₀, hs0, h⟩ := Ph_superlinear F.ne F.summ (2 * N + 4)
  refine ⟨s₀, hs0, fun q z hz hzp => ?_⟩
  have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz
  have hz1 : 1 ≤ ‖z‖ := (Real.one_le_exp hs0).trans hz
  have h1 : s₀ ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le hz0).mpr hz
  have h2 := Nat.lt_floor_add_one (Real.log ‖z‖)
  set n := ⌊Real.log ‖z‖⌋₊ with hn
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h3 := h (n + 3) (by linarith)
  have h4 := th_le q hn0
  have h5 : z ∉ pits f a n (th q n) := hzp
  simp only [pits, mem_ofPred_eq, not_or, not_lt] at h5
  have hf0 : 0 < ‖f z‖ := (Real.exp_pos _).trans_le h5.1
  have h6 := (Real.le_log_iff_exp_le hf0).mpr h5.1
  push_cast at h3
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h7 : (N + 2) * (n + 3 : ℝ) ≤ Real.log ‖f z‖ := by nlinarith [Ph_nonneg (a := a) (n + 3 : ℝ)]
  have h8 : 2 * ‖z‖ ≤ ‖f z‖ := by
    rw [← Real.log_le_log_iff (by positivity) hf0, Real.log_mul two_ne_zero hz0.ne']
    nlinarith [Real.log_two_lt_d9]
  exact ⟨by nlinarith, by linarith, h8⟩

theorem core (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) {C : ℝ} {b : ℕ} (hC : 1 ≤ C) (H : Slow f C b)
    (hp : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) (q : ℕ) :
    ∃ s₁ K : ℝ, 0 ≤ s₁ ∧ 0 ≤ K ∧ ∀ m : ℕ, s₁ ≤ m → ∀ S, (m:ℝ) ≤ S →
      la {z | z ∈ ann m S ∧ ∃ j, f^[j] z ∈ pit f (root : Zer f → ℂ) q} ≤
        ENNReal.ofReal (K * (1 + Real.log (1 + S)) ^ (q + 1)) := by
  have F := factored hf h0 hC H hp
  obtain ⟨D, hD, hFew⟩ := few_of_slow hf h0 hC H
  obtain ⟨δ, hδ, hd⟩ := root_away hf h0
  obtain ⟨K₂, hK2, hPhg⟩ := Ph_growth hD hFew hδ hd
  obtain ⟨s₀, hs0, hone, hbad⟩ := pit_shell F
  obtain ⟨s₃, hs3, hbig⟩ := big F 0
  set β := 1 + (Real.log (C + 2) + (b + 1 : ℕ)) with hβ
  have hC2 := Real.log_nonneg (show 1 ≤ C + 2 by linarith)
  have hβ1 : 1 ≤ β := by rw [hβ]; have := Nat.cast_nonneg (α := ℝ) (b + 1); linarith
  obtain ⟨s₂, hs2, hpull⟩ := pull F (show 0 < 1 / (2 * β ^ (q + 1)) by positivity)
  set a : Zer f → ℂ := root with ha
  set M := Real.log (2 * K₂ * 7 ^ (b + 1)) + (b + 1 : ℕ) with hM
  have hA1 : 1 ≤ 2 * K₂ * 7 ^ (b + 1) := by
    nlinarith [one_le_pow₀ (M₀ := ℝ) (show (1:ℝ) ≤ 7 by norm_num) (n := b + 1)]
  have hM0 : 0 ≤ M := by have := Real.log_nonneg hA1; positivity
  have hpi := Real.pi_pos
  set K₀ := 40000 * Real.pi * 8 * (18 * M) with hK0
  refine ⟨s₀ + s₂ + s₃, 2 * K₀, by linarith, by positivity, fun m hm => ?_⟩
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  set ℓ : ℝ → ℝ := fun S => K₀ * (1 + Real.log (1 + S)) ^ (q + 1) with hℓ
  have hlog0 : ∀ S, (m:ℝ) ≤ S → 0 ≤ Real.log (1 + S) := fun S hS => Real.log_nonneg (by linarith)
  -- area of the bad set up to radius `e^S`
  have hW : ∀ S, (m:ℝ) ≤ S → la (pit f a q ∩ ann m S) ≤ ENNReal.ofReal (ℓ S) := fun S hS => by
    set n := ⌈S⌉₊ with hn
    have hnS : S ≤ n := Nat.le_ceil S
    have hnS' : (n:ℝ) < S + 1 := Nat.ceil_lt_add_one (by linarith)
    have hmn : m ≤ n := by exact_mod_cast hS.trans hnS
    have hsub : pit f a q ∩ ann m S ⊆ ⋃ s ∈ Finset.Ico m n, pits f a s (th q s) ∩ ann s (s + 1) := by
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
      exact ⟨_, Finset.mem_Ico.mpr ⟨h3, h4⟩, ann_th q ⟨hzb, h2⟩⟩
    have hge : ∀ k : ℕ, m ≤ k → s₀ ≤ (k:ℝ) := fun k hk => by
      have : (m:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hS0 : 0 ≤ S := hm0.trans hS
    set Λ := 1 + Real.log (1 + S) with hΛ
    have hΛ1 : 1 ≤ Λ := by have := hlog0 S hS; linarith
    have hth : ∀ s ∈ Finset.Ico m n, 1 / th q s ≤ 8 * Λ ^ q := fun s hs => by
      have h1 : (s:ℝ) ≤ S := by
        have : (s:ℝ) + 1 ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hs).2
        linarith
      have h2 : (0:ℝ) ≤ s := Nat.cast_nonneg s
      have h3 := Real.log_nonneg (show 1 ≤ 1 + (s:ℝ) by linarith)
      have h4 := Real.log_le_log (by linarith) (show 1 + (s:ℝ) ≤ 1 + S by linarith)
      have h5 : (1 + Real.log (1 + (s:ℝ))) ^ q ≤ Λ ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
      calc 1 / th q s = 8 * (1 + Real.log (1 + (s:ℝ))) ^ q := by unfold th; field_simp
        _ ≤ _ := by gcongr
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun s hs =>
      hbad s (hge s (Finset.mem_Ico.mp hs).1) (th q s) (th_pos q (Nat.cast_nonneg s))
        ((th_le q (Nat.cast_nonneg s)).trans (by norm_num))).trans ?_))
    have hTm := T_mono (a := a) F.summ
    have hcm := cnt_mono (a := a) F.ne F.summ
    have hPm := Ph_mono (a := a) F.summ
    have hinc : ∀ s ∈ Finset.Ico m n, 0 ≤ inc a s := fun s hs => by
      obtain ⟨h1, h2, h3⟩ := hone s (hge s (Finset.mem_Ico.mp hs).1)
      have i1 := Real.log_le_log (by linarith) (hTm (show (s:ℝ) - 3 ≤ s + 4 by linarith))
      have i2 := Real.log_le_log (by linarith) (hcm (show (s:ℝ) - 2 ≤ s + 4 by linarith))
      have i3 := Real.log_le_log (by linarith) (hPm (show (s:ℝ) ≤ s + 5 by linarith))
      unfold inc
      linarith
    have hterm : ∀ s ∈ Finset.Ico m n, ENNReal.ofReal (40000 * Real.pi * (1 / th q s) * inc a s) ≤
        ENNReal.ofReal (40000 * Real.pi * (8 * Λ ^ q) * inc a s) := fun s hs =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hth s hs) (by positivity)) (hinc s hs))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s hs => mul_nonneg (by positivity) (hinc s hs)), ← Finset.mul_sum]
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
    have g1 := ell_scale hA1 (b + 1) hS0 (by linarith) (hTP.trans hPn)
    have g2 := ell_scale hA1 (b + 1) hS0 (by linarith) (hcP.trans hPn)
    have g3 := ell_scale hA1 (b + 1) hS0 (by linarith) ((show Ph a (n + 5) ≤ 2 * Ph a (n + 5) by linarith).trans hPn)
    rw [← hM, ← hΛ] at g1 g2 g3
    have hS' : ∑ s ∈ Finset.Ico m n, inc a s ≤ 18 * M * Λ := by linarith
    calc 40000 * Real.pi * (8 * Λ ^ q) * ∑ s ∈ Finset.Ico m n, inc a s
        ≤ 40000 * Real.pi * (8 * Λ ^ q) * (18 * M * Λ) := by gcongr
      _ = ℓ S := by rw [hℓ, hK0]; ring
  have hesm : Real.exp s₃ ≤ Real.exp m := Real.exp_le_exp.mpr (by linarith)
  have hbp : ∀ z : ℂ, Real.exp m ≤ ‖z‖ → z ∉ pit f a q → z ∉ bad f a (1 / 10) := fun z h1 h2 hb => by
    have h4 : z ∉ pits f a ⌊Real.log ‖z‖⌋₊ (th q ⌊Real.log ‖z‖⌋₊) := h2
    simp only [pits, mem_ofPred_eq, not_or, not_lt] at h4
    rcases hb with hb | hb
    · exact absurd hb (not_lt.mpr (hbig q z (hesm.trans h1) h2).2.2)
    · exact absurd hb (not_lt.mpr h4.2)
  have hpull' : ∀ E, MeasurableSet E → la {z | Real.exp m ≤ ‖z‖ ∧ z ∉ pit f a q ∧ f z ∈ E} ≤
      ENNReal.ofReal (1 / (2 * β ^ (q + 1))) * la E := fun E hE =>
    (measure_mono (show {z | Real.exp m ≤ ‖z‖ ∧ z ∉ pit f a q ∧ f z ∈ E} ⊆
        {z | Real.exp m ≤ ‖z‖ ∧ z ∉ bad f a (1 / 10) ∧ f z ∈ E} from
      fun z hz => ⟨hz.1, hbp z hz.1 hz.2.1, hz.2.2⟩)).trans (hpull m (by linarith) E hE)
  intro S hS
  have := hits (P := fun S => C * (1 + S) ^ b + S + 1) (ℓ := ℓ) (β := β ^ (q + 1)) (κ := 1 / (2 * β ^ (q + 1)))
    (W := pit f a q) (s₁ := m) hf.continuous.measurable (meas_pit hf q)
    (fun z hz hzp => (hbig q z (hesm.trans hz) hzp).2.1)
    (fun S hS => by
      have hS0 : 0 ≤ S := hm0.trans hS
      have h1 : 0 ≤ C * (1 + S) ^ b := by positivity
      exact ⟨by linarith, fun z hz => (H S hS0 z hz.2.le).trans_lt (Real.exp_lt_exp.mpr (by linarith))⟩)
    (fun S hS => mul_nonneg (by positivity) (pow_nonneg (by linarith [hlog0 S hS]) _)) (by positivity)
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
      have h6 : 0 ≤ C * (1 + S) ^ b := by positivity
      have h7 := Real.log_nonneg (show 1 ≤ 1 + (C * (1 + S) ^ b + S + 1) by linarith)
      have h5 : 1 + Real.log (1 + (C * (1 + S) ^ b + S + 1)) ≤ β * (1 + Real.log (1 + S)) := by rw [hβ]; linarith
      calc ℓ (C * (1 + S) ^ b + S + 1)
          = K₀ * (1 + Real.log (1 + (C * (1 + S) ^ b + S + 1))) ^ (q + 1) := rfl
        _ ≤ K₀ * (β * (1 + Real.log (1 + S))) ^ (q + 1) := by gcongr
        _ = β ^ (q + 1) * ℓ S := by rw [hℓ, mul_pow]; ring)
    hW hpull' hS
  refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hℓ]; ring

end SlowGrowth
