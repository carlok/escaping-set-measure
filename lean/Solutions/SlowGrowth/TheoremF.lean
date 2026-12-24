import Solutions.SlowGrowth.Fast

/-! The full theorem: the quite fast and the fast escaping set of a slowly growing entire function are large. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace SlowGrowth

variable {f : ℂ → ℂ}

/-- For an entire function that is not a polynomial, `A(f) ⊆ Q(f)`. -/
theorem fast_subset_quite (hf : Differentiable ℂ f) (hp : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) :
    fastEscapingSet f ⊆ quiteFastEscapingSet f := by
  rintro z ⟨R, hR, hgt, l, hl⟩
  simp only [Real.rpow_one] at hgt hl
  obtain ⟨R₁, h1, hbig⟩ := maxMod_superpoly hf hp 2
  -- the iterates of `M` tend to infinity, so some iterate of `R` exceeds `R₁`
  have hz := level_escaping hf.continuous one_pos (show z ∈ level f 1 from ⟨R, hR, by simpa using hgt, l, by simpa using hl⟩)
  have h2 : ∀ n, R ≤ (maxMod f)^[n] R := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hgt _ ih).le
  have hstep : ∀ r, 1 ≤ r → maxMod f r ^ (1 / 2 : ℝ) ≤ maxMod f r ∨ maxMod f r < 1 := fun r _ => by
    by_cases h : 1 ≤ maxMod f r
    · left
      calc maxMod f r ^ (1 / 2 : ℝ) ≤ maxMod f r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
        _ = _ := Real.rpow_one _
    · exact Or.inr (not_le.mp h)
  obtain ⟨m, hm⟩ : ∃ m, R₁ ≤ (maxMod f)^[m] R := by
    by_contra hc
    push Not at hc
    have h3 : Monotone fun n => (maxMod f)^[n] R := monotone_nat_of_le_succ fun n => by
      rw [Function.iterate_succ_apply']; exact (hgt _ (h2 n)).le
    rcases tendsto_atTop_of_monotone h3 with h | ⟨L, hL⟩
    · obtain ⟨n, hn⟩ := (h.eventually_ge_atTop R₁).exists
      exact absurd hn (not_le.mpr (hc n))
    · have hRL : R ≤ L := ge_of_tendsto' hL h2
      have h4 := ((maxMod_continuousOn hf.continuous).continuousAt (Ici_mem_nhds (by linarith))).tendsto.comp hL
      have h5 : Tendsto (fun n => (maxMod f)^[n + 1] R) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
      exact absurd (tendsto_nhds_unique (h5.congr fun n => Function.iterate_succ_apply' _ n R) h4) (hgt L hRL).ne
  have hlt : ∀ r, R₁ ≤ r → r < maxMod f r ^ (1 / 2 : ℝ) := fun r hr => by
    have h3 : 0 ≤ r := by linarith
    calc r = (r ^ 2) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq h3]
      _ < _ := Real.rpow_lt_rpow (by positivity) (hbig r hr) (by norm_num)
  refine ⟨1 / 2, by norm_num, by norm_num, R₁, by linarith, hlt, m + l, fun n => ?_⟩
  have h6 : ∀ n, R₁ ≤ (fun r => maxMod f r ^ (1 / 2 : ℝ))^[n] R₁ ∧
      (fun r => maxMod f r ^ (1 / 2 : ℝ))^[n] R₁ ≤ (maxMod f)^[n + m] R := fun n => by
    induction n with
    | zero => exact ⟨le_rfl, by simpa using hm⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', show n + 1 + m = n + m + 1 by ring, Function.iterate_succ_apply' (maxMod f)]
      refine ⟨ih.1.trans (hlt _ ih.1).le, ?_⟩
      have h7 := hbig _ ih.1
      have h8 : 1 ≤ ((fun r => maxMod f r ^ (1 / 2 : ℝ))^[n] R₁) ^ 2 := one_le_pow₀ (h1.trans ih.1)
      refine ((hstep _ (h1.trans ih.1)).resolve_right (by linarith)).trans ?_
      exact maxMod_mono hf.continuous (by linarith [ih.1]) ih.2
  have := hl (n + m)
  rw [show n + m + l = n + (m + l) by ring] at this
  exact (h6 n).2.trans this

theorem quite_subset_escaping (hf : Differentiable ℂ f) :
    quiteFastEscapingSet f ⊆ {z | Tendsto (fun n => ‖f^[n] z‖) atTop atTop} := by
  rintro z ⟨ε, h0, -, hz⟩
  exact level_escaping hf.continuous h0 hz

variable (hf : Differentiable ℂ f) (hp : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) {b R₀ : ℝ}
  (hg : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖f z‖ ≤ Real.exp (Real.log ‖z‖ ^ b))
include hf hp hg

/-- The points of `1 < |z| < e^S` outside `Q(f)` have logarithmic area `O(log S)`. -/
theorem not_quite_la_le : ∃ C : ℝ, ∀ S : ℝ, 2 ≤ S →
    la {z | 1 < ‖z‖ ∧ ‖z‖ < Real.exp S ∧ z ∉ quiteFastEscapingSet f} ≤ ENNReal.ofReal (C * Real.log S) := by
  obtain ⟨p, F, h⟩ := outside_la_le hf hp hg
  obtain ⟨t, ht⟩ := good_quite hf hp F
  obtain ⟨C, hC⟩ := h 0 (quiteFastEscapingSet f) ⟨t, fun w hw hgood => ⟨3 / 4, by norm_num, by norm_num, ht w hw hgood⟩⟩
  exact ⟨C, fun S hS => by simpa using hC S hS⟩

/-- The points of `1 < |z| < e^S` outside `A(f)` have logarithmic area `O((log S)^3)`. -/
theorem not_fast_la_le : ∃ C : ℝ, ∀ S : ℝ, 2 ≤ S →
    la {z | 1 < ‖z‖ ∧ ‖z‖ < Real.exp S ∧ z ∉ fastEscapingSet f} ≤ ENNReal.ofReal (C * Real.log S ^ 3) := by
  obtain ⟨p, F, h⟩ := outside_la_le hf hp hg
  exact h 2 (fastEscapingSet f) (good_fast hf hp F)

omit hf hp hg

/-- **The full theorem.** -/
theorem theorem_F {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) {b R₀ : ℝ}
    (hg : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖f z‖ ≤ Real.exp (Real.log ‖z‖ ^ b)) :
    (∃ C : ℝ, ∀ S : ℝ, 2 ≤ S →
      (volume.withDensity fun z : ℂ => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹))
        {z | 1 < ‖z‖ ∧ ‖z‖ < Real.exp S ∧ z ∉ SlowGrowth.quiteFastEscapingSet f} ≤ ENNReal.ofReal (C * Real.log S)) ∧
    (∃ C : ℝ, ∀ S : ℝ, 2 ≤ S →
      (volume.withDensity fun z : ℂ => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹))
        {z | 1 < ‖z‖ ∧ ‖z‖ < Real.exp S ∧ z ∉ SlowGrowth.fastEscapingSet f} ≤ ENNReal.ofReal (C * Real.log S ^ 3)) ∧
    (volume.withDensity fun z : ℂ => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)) (SlowGrowth.fastEscapingSet f) = ⊤ ∧
    0 < volume (SlowGrowth.fastEscapingSet f) ∧ dimH (SlowGrowth.fastEscapingSet f) = 2 ∧
    SlowGrowth.fastEscapingSet f ⊆ SlowGrowth.quiteFastEscapingSet f ∧
    SlowGrowth.quiteFastEscapingSet f ⊆ {z | Tendsto (fun n => ‖f^[n] z‖) atTop atTop} := by
  obtain ⟨C, hC⟩ := not_fast_la_le hf hp hg
  have h1 := la_eq_top hC
  have h2 := volume_ne_zero h1
  exact ⟨not_quite_la_le hf hp hg, ⟨C, hC⟩, h1, pos_iff_ne_zero.mpr h2, dimH_eq_two h2, fast_subset_quite hf hp,
    quite_subset_escaping hf⟩

end SlowGrowth
