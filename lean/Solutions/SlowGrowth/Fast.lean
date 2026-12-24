import Solutions.SlowGrowth.Main
import Solutions.SlowGrowth.MaxMod
import Solutions.SlowGrowth.Compare

/-! Good orbits lie in the quite fast escaping set, and, for the stricter bad set, in the fast escaping set. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

variable {ι : Type} {a : ι → ℂ} {f : ℂ → ℂ} {p : ℂ}

/-- An upper bound for `log M(e^t, f)`. -/
noncomputable def Psi (a : ι → ℂ) (B t : ℝ) : ℝ := Ph a (t + 1) + B

lemma maxMod_le_Psi (F : Factored (conj f p) a) {t : ℝ} (hp : ‖p‖ ≤ Real.exp t) :
    maxMod f (Real.exp t) ≤ Real.exp (Psi a (|Real.log ‖conj f p 0‖| + Real.log (1 + ‖p‖)) t) := by
  have hp0 := norm_nonneg p
  refine maxMod_le (Real.exp_pos t).le fun z hz => ?_
  have h1 : ‖z - p‖ ≤ Real.exp (t + 1) := by
    rw [Real.exp_add]
    nlinarith [norm_sub_le z p, Real.exp_one_gt_d9, Real.exp_pos t]
  have h2 := upper F h1
  have h3 : f z = conj f p (z - p) + p := by simp [conj]
  have h4 : Real.exp (Real.log ‖conj f p 0‖ + Ph a (t + 1)) ≤ Real.exp (|Real.log ‖conj f p 0‖| + Ph a (t + 1)) :=
    Real.exp_le_exp.mpr (by linarith [le_abs_self (Real.log ‖conj f p 0‖)])
  have h5 : 1 ≤ Real.exp (|Real.log ‖conj f p 0‖| + Ph a (t + 1)) :=
    Real.one_le_exp (add_nonneg (abs_nonneg _) (Ph_nonneg _))
  rw [h3, Psi, show Ph a (t + 1) + (|Real.log ‖conj f p 0‖| + Real.log (1 + ‖p‖)) =
    |Real.log ‖conj f p 0‖| + Ph a (t + 1) + Real.log (1 + ‖p‖) by ring, Real.exp_add _ (Real.log _),
    Real.exp_log (by linarith)]
  nlinarith [norm_add_le (conj f p (z - p)) p]

/-- What a good orbit satisfies, far out. Here `s n` is the shell of the `n`-th point. -/
theorem orbit (F : Factored (conj f p) a) (q : ℕ) : ∃ B t₀ : ℝ, 0 ≤ B ∧ 0 ≤ t₀ ∧
    (∀ t, t₀ ≤ t → maxMod f (Real.exp t) ≤ Real.exp (Psi a B t)) ∧
    ∀ t, t₀ ≤ t → ∀ w, Real.exp (t + 1) ≤ ‖w‖ → (∀ j, (conj f p)^[j] w ∉ pit (conj f p) a q) →
      ∃ s : ℕ → ℝ, ∀ n, 0 < ‖f^[n] (w + p)‖ ∧ t ≤ Real.log ‖f^[n] (w + p)‖ ∧ (3:ℝ) ^ n ≤ s n + 1 ∧ 0 ≤ s n ∧
        (1 - 2 * th q (s n)) * Psi a B (Real.log ‖f^[n] (w + p)‖) ≤ Real.log ‖f^[n + 1] (w + p)‖ := by
  have := F.inf
  have hp0 := norm_nonneg p
  set g := conj f p with hg
  set B := |Real.log ‖g 0‖| + Real.log (1 + ‖p‖) with hB
  have hB0 : 0 ≤ B := add_nonneg (abs_nonneg _) (Real.log_nonneg (by linarith))
  obtain ⟨s₀, hs0, hbig⟩ := big F 3
  obtain ⟨s₁, hs1, hPh⟩ := Ph_superlinear F.ne F.summ 1
  obtain ⟨s₂, hs2⟩ : ∃ s₂ : ℝ, ∀ s, s₂ ≤ s → 8 * (1 + B) * (1 + Real.log (1 + s)) ^ q ≤ s := by
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := q)).bound (show 0 < 1 / (48 * (1 + B)) by positivity)
    obtain ⟨X, hX⟩ := eventually_atTop.mp h1
    refine ⟨|X| + 1, fun s hs => ?_⟩
    have hs1 : 1 ≤ s := by linarith [abs_nonneg X]
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 := hX (Real.exp 1 * (1 + s)) (by nlinarith [le_abs_self X])
    have h3 : Real.log (Real.exp 1 * (1 + s)) = 1 + Real.log (1 + s) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    have h4 := Real.log_nonneg (show 1 ≤ 1 + s by linarith)
    rw [h3, Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity)] at h2
    nlinarith
  refine ⟨B, s₀ + s₁ + |s₂| + Real.log (1 + 8 * ‖p‖) + 1, hB0, ?_, fun t ht => ?_, fun t ht w hw hgood => ?_⟩
  · have := Real.log_nonneg (show 1 ≤ 1 + 8 * ‖p‖ by linarith)
    positivity
  all_goals
    have hlp := Real.log_nonneg (show 1 ≤ 1 + 8 * ‖p‖ by linarith)
    have habs := abs_nonneg s₂
    have hpt : 8 * ‖p‖ ≤ Real.exp t := by
      have : 1 + 8 * ‖p‖ ≤ Real.exp t := (Real.log_le_iff_le_exp (by linarith)).mp (by linarith)
      linarith
  · exact maxMod_le_Psi F (by linarith)
  have het : Real.exp t * 2 ≤ Real.exp (t + 1) := by
    rw [Real.exp_add]; nlinarith [Real.exp_pos t, Real.exp_one_gt_d9]
  -- the orbit stays far out
  have hfar : ∀ n, Real.exp (t + 1) ≤ ‖g^[n] w‖ := fun n => by
    induction n with
    | zero => exact hw
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hbig q _ ((Real.exp_le_exp.mpr (by linarith)).trans ih) (hgood n)).2.1
  have hhalf : ∀ n, ‖g^[n] w‖ / 2 ≤ ‖f^[n] (w + p)‖ := fun n => by
    rw [iterate_translate]
    change _ ≤ ‖g^[n] w + p‖
    have h1 := norm_sub_le (g^[n] w + p) p
    rw [add_sub_cancel_right] at h1
    linarith [hfar n]
  have hpos : ∀ n, 0 < ‖g^[n] w‖ := fun n => (Real.exp_pos _).trans_le (hfar n)
  have hl2 : ∀ n, Real.log ‖g^[n] w‖ - 1 ≤ Real.log ‖f^[n] (w + p)‖ := fun n => by
    have h1 := Real.log_le_log (by linarith [hpos n]) (hhalf n)
    rw [Real.log_div (hpos n).ne' two_ne_zero] at h1
    linarith [Real.log_two_lt_d9]
  have htl : ∀ n, t + 1 ≤ Real.log ‖g^[n] w‖ := fun n => (Real.le_log_iff_exp_le (hpos n)).mpr (hfar n)
  refine ⟨fun n => (⌊Real.log ‖g^[n] w‖⌋₊ : ℝ), fun n => ⟨by linarith [hhalf n, hpos n], by linarith [hl2 n, htl n], ?_,
    Nat.cast_nonneg _, ?_⟩⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      have h1 := (hbig q _ ((Real.exp_le_exp.mpr (by linarith)).trans (hfar n)) (hgood n)).1
      rw [← Function.iterate_succ_apply' g] at h1
      have h2 : 3 * (⌊Real.log ‖g^[n] w‖⌋₊ + 1) ≤ ⌊Real.log ‖g^[n + 1] w‖⌋₊ := Nat.le_floor (by push_cast at h1 ⊢; exact h1)
      have h3 : (3:ℝ) * (⌊Real.log ‖g^[n] w‖⌋₊ + 1) ≤ ⌊Real.log ‖g^[n + 1] w‖⌋₊ := by exact_mod_cast h2
      rw [pow_succ]
      linarith
  · set u := g^[n] w with hu
    have hs := Nat.lt_floor_add_one (Real.log ‖u‖)
    have hgn : u ∉ pits g a ⌊Real.log ‖u‖⌋₊ (th q ⌊Real.log ‖u‖⌋₊) := hgood n
    simp only [pits, mem_ofPred_eq, not_or, not_lt] at hgn
    have hge := htl n
    rw [← hu] at hge
    set s : ℝ := (⌊Real.log ‖u‖⌋₊ : ℝ) with hsd
    have hs0' : 0 ≤ s := Nat.cast_nonneg _
    have hst : t ≤ s := by linarith
    have hgu : g^[n + 1] w = g u := Function.iterate_succ_apply' g n w
    have hgp : 0 < ‖g u‖ := (Real.exp_pos _).trans_le hgn.1
    have h1 := (Real.le_log_iff_exp_le hgp).mpr hgn.1
    have h2 := hl2 (n + 1)
    rw [hgu] at h2
    have h3 : Real.log ‖f^[n] (w + p)‖ + 1 ≤ s + 3 := by
      have h4 : ‖f^[n] (w + p)‖ ≤ Real.exp (s + 2) := by
        rw [iterate_translate]
        have h5 : ‖u‖ < Real.exp (s + 1) := (Real.log_lt_iff_lt_exp (hpos n)).mp hs
        have h6 : Real.exp t ≤ Real.exp (s + 1) := Real.exp_le_exp.mpr (by linarith)
        have h7 : Real.exp (s + 2) = Real.exp (s + 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
        have h8 := norm_add_le u p
        change ‖u + p‖ ≤ _
        rw [h7]
        nlinarith [Real.exp_one_gt_d9, Real.exp_pos (s + 1)]
      have := (Real.log_le_iff_le_exp (by linarith [hhalf n, hpos n])).mpr h4
      linarith
    have h4 : Psi a B (Real.log ‖f^[n] (w + p)‖) ≤ Ph a (s + 3) + B := add_le_add (Ph_mono F.summ h3) le_rfl
    have h5 := hs2 s (by linarith [le_abs_self s₂])
    have h6 := hPh (s + 3) (by linarith)
    have hL := Real.log_nonneg (show 1 ≤ 1 + s by linarith)
    have hLq : 0 < (1 + Real.log (1 + s)) ^ q := by positivity
    have h7 : 1 + B ≤ th q s * Ph a (s + 3) := by
      unfold th
      rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      push_cast at h6
      linarith
    have h8 := th_le q hs0'
    have h9 := th_pos q hs0'
    calc (1 - 2 * th q s) * Psi a B (Real.log ‖f^[n] (w + p)‖) ≤ (1 - 2 * th q s) * (Ph a (s + 3) + B) := by
          gcongr; linarith
      _ ≤ (1 - th q s) * Ph a (s + 3) - 1 := by nlinarith
      _ ≤ _ := by linarith

variable (hf : Differentiable ℂ f) (hp : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z)
include hf hp

/-- Good orbits for the exponent `0` lie in the quite fast escaping set. -/
theorem good_quite (F : Factored (conj f p) a) : ∃ t : ℝ, ∀ w, Real.exp t ≤ ‖w‖ →
    (∀ j, (conj f p)^[j] w ∉ pit (conj f p) a 0) → w + p ∈ level f (3 / 4) := by
  obtain ⟨B, t₀, hB, ht0, hM, horb⟩ := orbit F 0
  obtain ⟨R, hR1, hR⟩ := maxMod_superpoly hf hp 2
  have hlR := Real.log_nonneg hR1
  refine ⟨t₀ + Real.log R + 1, fun w hw hgood => ⟨R, by linarith, fun r hr => ?_, 0, fun n => ?_⟩⟩
  · have hr1 : 1 ≤ r := hR1.trans hr
    calc r = r ^ (1:ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ (2 * (3 / 4) : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
      _ = (r ^ 2) ^ (3 / 4 : ℝ) := by rw [Real.rpow_mul (by linarith)]; norm_num
      _ < _ := Real.rpow_lt_rpow (by positivity) (hR r hr) (by norm_num)
  · obtain ⟨s, hs⟩ := horb (t₀ + Real.log R) (by linarith) w hw hgood
    rw [add_zero]
    induction n with
    | zero =>
      obtain ⟨h1, h2, -⟩ := hs 0
      have h3 : R ≤ ‖f^[0] (w + p)‖ := (Real.log_le_log_iff (by linarith) h1).mp (by linarith)
      exact h3
    | succ n ih =>
      obtain ⟨h1, h2, -, -, h3⟩ := hs n
      rw [Function.iterate_succ_apply']
      have h0 : 0 ≤ (fun r => maxMod f r ^ (3 / 4 : ℝ))^[n] R := by
        cases n with
        | zero => exact (show (0:ℝ) ≤ R by linarith)
        | succ n => rw [Function.iterate_succ_apply']; exact Real.rpow_nonneg (maxMod_nonneg _ _) _
      have h4 := (maxMod_mono hf.continuous h0 ih).trans
        (le_of_eq_of_le (by rw [Real.exp_log h1]) (hM _ (by linarith)))
      refine (Real.rpow_le_rpow (maxMod_nonneg _ _) h4 (by norm_num)).trans ?_
      rw [← Real.exp_mul, ← Real.le_log_iff_exp_le (hs (n + 1)).1]
      refine le_of_eq_of_le ?_ h3
      simp only [th, pow_zero]
      ring

/-- Good orbits for the exponent `2` lie in the fast escaping set. -/
theorem good_fast (F : Factored (conj f p) a) : ∃ t : ℝ, ∀ w, Real.exp t ≤ ‖w‖ →
    (∀ j, (conj f p)^[j] w ∉ pit (conj f p) a 2) → w + p ∈ level f 1 := by
  have := F.inf
  obtain ⟨B, t₀, hB, ht0, hM, horb⟩ := orbit F 2
  obtain ⟨R, hR1, hR⟩ := maxMod_superpoly hf hp 1
  obtain ⟨s₁, hs1, hPh⟩ := Ph_superlinear F.ne F.summ 4
  have hlR := Real.log_nonneg hR1
  have hP1 := Ph_nonneg (a := a) 1
  set t := t₀ + Real.log R + s₁ + 4 * (Ph a 1 + B) + 1 with ht
  refine ⟨t + 1, fun w hw hgood => ⟨R, by linarith, fun r hr => by simpa using hR r hr, 1, fun n => ?_⟩⟩
  obtain ⟨s, hs⟩ := horb t (by linarith) w hw hgood
  have hmono : Monotone (Psi a B) := fun x y hxy => add_le_add (Ph_mono F.summ (by linarith)) le_rfl
  have hx0 := (hs 0).2.1
  have hbig : ∀ y, Real.log ‖f^[0] (w + p)‖ ≤ y → 4 * y ≤ Psi a B y := fun y hy => by
    have := hPh (y + 1) (by linarith)
    push_cast at this
    unfold Psi; linarith
  have hcmp := compare (Ψ := Psi a B) (B := Ph a 1 + B) (x := fun n => Real.log ‖f^[n] (w + p)‖)
    (d := fun n => 2 * th 2 (s n)) (by linarith) hmono
    (fun l y hl _ => by
      have := Ph_scale (a := a) F.summ (t := y) hl
      unfold Psi
      rw [show Ph a (y + 1) + B - (Ph a 1 + B) = Ph a (y + 1) - Ph a 1 by ring]
      linarith)
    (fun n => by
      obtain ⟨-, -, h3, h4, -⟩ := hs n
      have h5 : (n:ℝ) + 1 ≤ 1 + Real.log (1 + s n) := by
        have h6 : (n:ℝ) * Real.log 3 ≤ Real.log (1 + s n) := by
          rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by linarith)
        have h7 : 1 ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h8 : ((n:ℝ) + 1) ^ 2 ≤ (1 + Real.log (1 + s n)) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
      calc 2 * th 2 (s n) = 1 / 4 / (1 + Real.log (1 + s n)) ^ 2 := by unfold th; ring
        _ ≤ 1 / 2 / ((n:ℝ) + 1) ^ 2 := by gcongr; norm_num)
    (fun n => (hs n).2.2.2.2) (by linarith) (by linarith) hbig n
  have hy : ∀ n, t ≤ (Psi a B)^[n] (Real.log ‖f^[0] (w + p)‖) ∧
      Real.log ‖f^[0] (w + p)‖ ≤ (Psi a B)^[n] (Real.log ‖f^[0] (w + p)‖) := fun n => by
    induction n with
    | zero => exact ⟨hx0, le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := hbig _ ih.2
      constructor <;> linarith [ih.1, ih.2]
  have hup : ∀ n, 0 ≤ (maxMod f)^[n] R ∧
      (maxMod f)^[n] R ≤ Real.exp ((Psi a B)^[n] (Real.log ‖f^[0] (w + p)‖)) := fun n => by
    induction n with
    | zero =>
      refine ⟨(show (0:ℝ) ≤ R by linarith), ?_⟩
      have h3 : R ≤ Real.exp (Real.log ‖f^[0] (w + p)‖) := (Real.log_le_iff_le_exp (by linarith)).mp (by linarith)
      exact h3
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨maxMod_nonneg _ _, (maxMod_mono hf.continuous ih.1 ih.2).trans (hM _ (by linarith [(hy n).1]))⟩
  simp only [Real.rpow_one]
  refine (hup n).2.trans ((Real.le_log_iff_exp_le (hs (n + 1)).1).mp (le_trans ?_ hcmp))
  have h1 := (hy n).1
  refine le_mul_of_one_le_left (by linarith) ?_
  have : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
  linarith

end SlowGrowth
