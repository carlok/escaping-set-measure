import Mathlib
import Definitions.Def_ExpSum
import Solutions.ExpSum.CriticalSector
import Solutions.ExpSum.TwoTerms

/-! The hypothesis of `critical_sector` is met.

* `tendsto_of_dir`: if `Re (b_j e^{iθ₀}) < 0` for all `j`, then `f` tends to `0` in a sector around
  the direction `θ₀`.
* `critical_sector_dir`: `critical_sector` with this direction in place of the sector.
* `TwoTerms.crit_val`: when `Re (b₁ / (b₂ - b₁))` is an integer, the critical values of
  `a₁ e^{b₁ z} + a₂ e^{b₂ z}` are positive multiples of each other.
* `TwoTerms.hyp_two_terms`: the hypotheses of `two_terms` imply the one of `critical_sector`, with
  `κ = |1 - b₁/b₂| / (1 + |b₁/b₂|)`; `two_terms_via_sector` derives `two_terms` again this way,
  and `critical_sector_example` checks the hypothesis for the example of `CriticalExample.lean`. -/

open Complex Set Metric MeasureTheory Filter Bornology
open scoped ENNReal Topology

namespace ExpSum

/-- A sum of exponentials whose terms all decay in the direction `θ₀` tends to `0` in a sector
around `θ₀`. -/
lemma tendsto_of_dir {q : ℕ} (a b : Fin q → ℂ) {θ₀ : ℝ} (hre : ∀ j, (b j * cexp (θ₀ * I)).re < 0) :
    ∃ ε > 0, Tendsto (expSum a b) (cobounded ℂ ⊓ 𝓟 (sector (θ₀ - ε) (θ₀ + ε))) (𝓝 0) := by
  have hσ : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ j, σ < -(b j * cexp (θ₀ * I)).re :=
    eventually_all.mpr fun j => (gt_mem_nhds (neg_pos.mpr (hre j))).filter_mono nhdsWithin_le_nhds
  obtain ⟨σ, hσ, hσ0⟩ := (hσ.and self_mem_nhdsWithin).exists
  have hσ0' : 0 < σ := hσ0
  have hθ : ∀ᶠ θ : ℝ in 𝓝 θ₀, ∀ j, (b j * cexp (θ * I)).re < -σ := eventually_all.mpr fun j => by
    have hc : Continuous fun θ : ℝ => (b j * cexp (θ * I)).re := by fun_prop
    have h' : (b j * cexp (θ₀ * I)).re < -σ := by linarith [hσ j]
    exact (hc.continuousAt.eventually (gt_mem_nhds h')).mono fun θ h => h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hθ
  refine ⟨ε, hε, ?_⟩
  set C : ℝ := ∑ j, ‖a j‖ with hC
  have h1 : ∀ z ∈ sector (θ₀ - ε) (θ₀ + ε), ‖expSum a b z‖ ≤ C * Real.exp (-(σ * ‖z‖)) := by
    rintro z ⟨r, θ, hr, h1, h2, rfl⟩
    have hd : dist θ θ₀ < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hj := hball hd
    have hn : ‖(r : ℂ) * cexp (θ * I)‖ = r := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [hn, expSum, hC, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_exp]
    gcongr
    have h3 : (b j * ((r : ℂ) * cexp (θ * I))).re = r * (b j * cexp (θ * I)).re := by
      rw [show b j * ((r : ℂ) * cexp (θ * I)) = (r : ℂ) * (b j * cexp (θ * I)) by ring,
        re_ofReal_mul]
    rw [h3]
    nlinarith [hj j]
  have h2 : Tendsto (fun z : ℂ => C * Real.exp (-(σ * ‖z‖))) (cobounded ℂ) (𝓝 0) := by
    have h3 : Tendsto (fun z : ℂ => σ * ‖z‖) (cobounded ℂ) atTop :=
      tendsto_norm_cobounded_atTop.const_mul_atTop hσ0'
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).const_mul C
  refine squeeze_zero_norm' ?_ (h2.mono_left inf_le_left)
  exact eventually_inf_principal.mpr (Eventually.of_forall h1)

/-- `critical_sector` with a direction of decay in place of the sector. -/
theorem critical_sector_dir {q : ℕ} (a b : Fin q → ℂ) (ha : ∀ j, a j ≠ 0) (hb : Function.Injective b)
    {θ₀ : ℝ} (hre : ∀ j, (b j * cexp (θ₀ * I)).re < 0)
    (hS : ∃ δ κ L : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ c : ℂ, deriv (expSum a b) c = 0 →
      L ≤ ‖fun j => a j * Complex.exp (b j * c)‖ →
      κ * ‖fun j => a j * Complex.exp (b j * c)‖ ≤ ‖expSum a b c‖ ∧
      ∀ j, (b j * expSum a b c).re ≤ -(δ * ‖expSum a b c‖)) :
    volume {z : ℂ | Tendsto (fun n : ℕ => ‖(expSum a b)^[n] z‖) atTop atTop} = 0 := by
  obtain ⟨ε, hε, h0⟩ := tendsto_of_dir a b hre
  exact critical_sector a b ha hb (by linarith) h0 hS

namespace TwoTerms

/-- When `Re (b₁ / (b₂ - b₁))` is an integer, any two critical values are positive multiples of
each other. -/
lemma crit_val {a₁ a₂ b₁ b₂ c w : ℂ} {p : ℤ} (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) (hb : b₁ ≠ b₂)
    (hc : b₁ * (a₁ * cexp (b₁ * c)) + b₂ * (a₂ * cexp (b₂ * c)) = 0)
    (hw : b₁ * (a₁ * cexp (b₁ * w)) + b₂ * (a₂ * cexp (b₂ * w)) = 0)
    (hp : (b₁ / (b₂ - b₁)).re = p) :
    ∃ t : ℝ, 0 < t ∧ a₁ * cexp (b₁ * w) + a₂ * cexp (b₂ * w) =
      t * (a₁ * cexp (b₁ * c) + a₂ * cexp (b₂ * c)) := by
  have hd0 : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr hb.symm
  set X₀ := a₁ * cexp (b₁ * c) with hX₀
  set Y₀ := a₂ * cexp (b₂ * c) with hY₀
  set E₁ := cexp (b₁ * (w - c)) with hE₁
  set E₂ := cexp (b₂ * (w - c)) with hE₂
  have hX : a₁ * cexp (b₁ * w) = X₀ * E₁ := by
    rw [hX₀, hE₁, mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hY : a₂ * cexp (b₂ * w) = Y₀ * E₂ := by
    rw [hY₀, hE₂, mul_assoc, ← Complex.exp_add]; congr 2; ring
  rw [hX, hY] at hw ⊢
  have hY₀0 : Y₀ ≠ 0 := mul_ne_zero ha₂ (exp_ne_zero _)
  have hE : E₂ = E₁ := by
    have h1 : b₂ * Y₀ * (E₂ - E₁) = 0 := by linear_combination hw - E₁ * hc
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (mul_ne_zero hb₂ hY₀0)
    · exact sub_eq_zero.mp h
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (b₂ - b₁) * (w - c) = n * (2 * Real.pi * I) := by
    rw [← Complex.exp_eq_one_iff, show (b₂ - b₁) * (w - c) = b₂ * (w - c) - b₁ * (w - c) by ring,
      Complex.exp_sub, ← hE₁, ← hE₂, hE, div_self (exp_ne_zero _)]
  set β := b₁ / (b₂ - b₁) with hβ
  have hb₁wc : b₁ * (w - c) = β * (n * (2 * Real.pi * I)) := by
    have h5 : b₁ = β * (b₂ - b₁) := by rw [hβ, div_mul_cancel₀ _ hd0]
    rw [← hn]; conv_lhs => rw [h5]
    ring
  obtain ⟨s, hs⟩ : ∃ s : ℝ, β = (p : ℂ) + s * I := ⟨β.im, by
    conv_lhs => rw [← Complex.re_add_im β]
    rw [hp, Complex.ofReal_intCast]⟩
  set T : ℝ := Real.exp (-(2 * Real.pi * n * s)) with hT
  have hexpT : E₁ = (T : ℂ) := by
    have h4 : β * (n * (2 * Real.pi * I)) = ((n * p : ℤ) : ℂ) * (2 * Real.pi * I) +
        ((-(2 * Real.pi * n * s) : ℝ) : ℂ) := by
      rw [hs]; push_cast; linear_combination (2 * Real.pi * n * s : ℂ) * I_sq
    rw [hE₁, hb₁wc, h4, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, hT,
      Complex.ofReal_exp]
  refine ⟨T, Real.exp_pos _, ?_⟩
  rw [hE, hexpT]; ring

/-- The hypotheses of `two_terms` imply the hypothesis of `critical_sector`. -/
theorem hyp_two_terms {a₁ a₂ b₁ b₂ c : ℂ} (ha₂ : a₂ ≠ 0) (hb : b₁ ≠ b₂)
    (hc : deriv (expSum ![a₁, a₂] ![b₁, b₂]) c = 0)
    (hv₁ : (b₁ * expSum ![a₁, a₂] ![b₁, b₂] c).re < 0)
    (hv₂ : (b₂ * expSum ![a₁, a₂] ![b₁, b₂] c).re < 0)
    (hp : ∃ p : ℤ, (b₁ / (b₂ - b₁)).re = p) :
    ∃ δ κ L : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ w : ℂ, deriv (expSum ![a₁, a₂] ![b₁, b₂]) w = 0 →
      L ≤ ‖fun j => ![a₁, a₂] j * Complex.exp (![b₁, b₂] j * w)‖ →
      κ * ‖fun j => ![a₁, a₂] j * Complex.exp (![b₁, b₂] j * w)‖ ≤ ‖expSum ![a₁, a₂] ![b₁, b₂] w‖ ∧
      ∀ j, (![b₁, b₂] j * expSum ![a₁, a₂] ![b₁, b₂] w).re ≤
        -(δ * ‖expSum ![a₁, a₂] ![b₁, b₂] w‖) := by
  obtain ⟨p, hp⟩ := hp
  set a : Fin 2 → ℂ := ![a₁, a₂] with hadef
  set b : Fin 2 → ℂ := ![b₁, b₂] with hbdef
  have hf : ∀ z, expSum a b z = a₁ * cexp (b₁ * z) + a₂ * cexp (b₂ * z) := fun z => by
    simp [expSum, hadef, hbdef, Fin.sum_univ_two]
  have hf' : ∀ z, deriv (expSum a b) z = b₁ * (a₁ * cexp (b₁ * z)) + b₂ * (a₂ * cexp (b₂ * z)) :=
    fun z => by rw [expSum_eq, deriv_es]; simp [es, hadef, hbdef, Fin.sum_univ_two, mul_assoc]
  rw [hf'] at hc
  rw [hf] at hv₁ hv₂
  set v := a₁ * cexp (b₁ * c) + a₂ * cexp (b₂ * c) with hv
  have hb₂ : b₂ ≠ 0 := fun h => by rw [h, zero_mul, zero_re] at hv₂; exact lt_irrefl _ hv₂
  have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero, zero_re] at hv₁; exact lt_irrefl _ hv₁
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set u₀ : ℂ := -(b₁ / b₂) with hu₀
  have h1u : 1 + u₀ ≠ 0 := by
    rw [hu₀, ← sub_eq_add_neg, sub_ne_zero, ne_eq, eq_div_iff hb₂, one_mul]; exact fun h => hb h.symm
  set δ : ℝ := min (-(b₁ * v).re) (-(b₂ * v).re) / ‖v‖ with hδ
  refine ⟨δ, ‖1 + u₀‖ / (1 + ‖u₀‖), 0, div_pos (lt_min (neg_pos.mpr hv₁) (neg_pos.mpr hv₂)) hvn,
    div_pos (norm_pos_iff.mpr h1u) (by positivity), fun w hw _ => ?_⟩
  rw [hf'] at hw
  rw [hf]
  set X := a₁ * cexp (b₁ * w) with hX
  set Y := a₂ * cexp (b₂ * w) with hY
  have hYX : Y = u₀ * X := by rw [hu₀]; field_simp; linear_combination hw
  constructor
  · have htr : ‖fun j => a j * cexp (b j * w)‖ ≤ ‖X‖ + ‖Y‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr (Fin.forall_fin_two.mpr
        ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩)
    have h1 : ‖X + Y‖ = ‖1 + u₀‖ * ‖X‖ := by
      rw [hYX, show X + u₀ * X = (1 + u₀) * X by ring, norm_mul (1 + u₀) X]
    have h2 : ‖X‖ + ‖Y‖ = (1 + ‖u₀‖) * ‖X‖ := by rw [hYX, norm_mul u₀ X]; ring
    rw [h1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [h2] at htr
    calc ‖1 + u₀‖ * ‖fun j => a j * cexp (b j * w)‖ ≤ ‖1 + u₀‖ * ((1 + ‖u₀‖) * ‖X‖) :=
          mul_le_mul_of_nonneg_left htr (norm_nonneg _)
      _ = _ := by ring
  · obtain ⟨t, ht, hft⟩ := crit_val ha₂ hb₂ hb hc hw hp
    rw [← hX, ← hY] at hft
    rw [hft]
    have hnorm : ‖(t : ℂ) * v‖ = t * ‖v‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have key : ∀ bj : ℂ, min (-(b₁ * v).re) (-(b₂ * v).re) ≤ -(bj * v).re →
        (bj * ((t : ℂ) * v)).re ≤ -(δ * ‖(t : ℂ) * v‖) := by
      intro bj hbj
      have h1 : δ * (t * ‖v‖) = t * min (-(b₁ * v).re) (-(b₂ * v).re) := by
        rw [hδ]; field_simp
      rw [hnorm, show bj * ((t : ℂ) * v) = (t : ℂ) * (bj * v) by ring, re_ofReal_mul, h1]
      nlinarith
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact key b₁ (min_le_left _ _)
    · exact key b₂ (min_le_right _ _)

/-- `two_terms` again, as a case of `critical_sector`. -/
theorem two_terms_via_sector {a₁ a₂ b₁ b₂ c : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb : b₁ ≠ b₂)
    (hc : deriv (expSum ![a₁, a₂] ![b₁, b₂]) c = 0)
    (hv₁ : (b₁ * expSum ![a₁, a₂] ![b₁, b₂] c).re < 0)
    (hv₂ : (b₂ * expSum ![a₁, a₂] ![b₁, b₂] c).re < 0)
    (hp : ∃ p : ℤ, (b₁ / (b₂ - b₁)).re = p) :
    volume {z : ℂ | Tendsto (fun n : ℕ => ‖(expSum ![a₁, a₂] ![b₁, b₂])^[n] z‖) atTop atTop} = 0 := by
  set v := expSum ![a₁, a₂] ![b₁, b₂] c with hv
  have hdir : ∀ bj : ℂ, (bj * v).re < 0 → (bj * cexp (arg v * I)).re < 0 := fun bj h => by
    have h1 : bj * v = (‖v‖ : ℂ) * (bj * cexp (arg v * I)) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I v]
      ring
    rw [h1, re_ofReal_mul] at h
    nlinarith [norm_nonneg v]
  have ha' : ∀ j, ![a₁, a₂] j ≠ 0 := Fin.forall_fin_two.mpr ⟨ha₁, ha₂⟩
  have hb' : Function.Injective ![b₁, b₂] := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h hb
    · exact absurd h.symm hb
    · rfl
  exact critical_sector_dir _ _ ha' hb' (θ₀ := arg v)
    (Fin.forall_fin_two.mpr ⟨hdir b₁ hv₁, hdir b₂ hv₂⟩) (hyp_two_terms ha₂ hb hc hv₁ hv₂ hp)

/-- The hypothesis of `critical_sector` holds for `λ (e^z + e^{(1 + 2πi) z})`, whose critical
values are unbounded. -/
theorem critical_sector_example :
    ∃ δ κ L : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ w : ℂ, deriv (expSum ![CritEx.lam, CritEx.lam] ![1, CritEx.βe]) w = 0 →
      L ≤ ‖fun j => ![CritEx.lam, CritEx.lam] j * Complex.exp (![1, CritEx.βe] j * w)‖ →
      κ * ‖fun j => ![CritEx.lam, CritEx.lam] j * Complex.exp (![1, CritEx.βe] j * w)‖ ≤
        ‖expSum ![CritEx.lam, CritEx.lam] ![1, CritEx.βe] w‖ ∧
      ∀ j, (![1, CritEx.βe] j * expSum ![CritEx.lam, CritEx.lam] ![1, CritEx.βe] w).re ≤
        -(δ * ‖expSum ![CritEx.lam, CritEx.lam] ![1, CritEx.βe] w‖) := by
  have hcrit := CritEx.critical 0
  simp only [Nat.cast_zero, add_zero] at hcrit
  have hv : expSum ![CritEx.lam, CritEx.lam] ![1, CritEx.βe] CritEx.c₁ =
      -((Real.exp CritEx.c₁.re : ℝ) : ℂ) := hcrit.2
  refine hyp_two_terms CritEx.lam_ne CritEx.one_ne_βe (c := CritEx.c₁) hcrit.1 ?_ ?_ ⟨0, ?_⟩
  · rw [hv, one_mul, neg_re, ofReal_re, neg_neg_iff_pos]; exact Real.exp_pos _
  · rw [hv, mul_neg, neg_re, re_mul_ofReal, CritEx.βe_re, one_mul, neg_neg_iff_pos]; exact Real.exp_pos _
  · simp [CritEx.βe]

end TwoTerms

end ExpSum
