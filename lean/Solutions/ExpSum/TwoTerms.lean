import Mathlib
import Definitions.Def_ExpSum
import Solutions.ExpSum.TheoremD
import Solutions.ExpSum.CriticalExample

/-! Two terms. Let `f = a₁ e^{b₁ z} + a₂ e^{b₂ z}` with a critical value `v` such that
`Re (b₁ v) < 0` and `Re (b₂ v) < 0`, and suppose that `Re (b₁ / (b₂ - b₁))` is an integer. Then all
critical values are positive multiples of `v`, and the escaping set of `f` is a null set. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace ExpSum.TwoTerms

/-- Near a point where `|f'|` is small compared with `|a₁ e^{b₁ w}| + |a₂ e^{b₂ w}|`, the value
`f(w)` is a positive multiple of `v ζ`, with `ζ` close to `1`. -/
lemma near {a₁ a₂ b₁ b₂ c w : ℂ} {m : ℝ} {p : ℤ} (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hb : b₁ ≠ b₂) (hc : b₁ * (a₁ * cexp (b₁ * c)) + b₂ * (a₂ * cexp (b₂ * c)) = 0)
    (hp : (b₁ / (b₂ - b₁)).re = p) (hm0 : 0 < m)
    (h1 : m * ‖b₁ / b₂‖ ≤ ‖b₁‖ / 2)
    (h2 : 2 * (1 + ‖b₁ / b₂‖) / ‖b₁‖ * m ≤ 1 / 2)
    (h3 : ‖b₁ / (b₂ - b₁)‖ * (2 * (1 + ‖b₁ / b₂‖) / ‖b₁‖ * m) ≤ 1 / 2)
    (hw : ‖b₁ * (a₁ * cexp (b₁ * w)) + b₂ * (a₂ * cexp (b₂ * w))‖ <
      m * (‖a₁ * cexp (b₁ * w)‖ + ‖a₂ * cexp (b₂ * w)‖)) :
    ∃ t : ℝ, 0 < t ∧ ∃ ζ : ℂ, a₁ * cexp (b₁ * w) + a₂ * cexp (b₂ * w) =
      t * ((a₁ * cexp (b₁ * c) + a₂ * cexp (b₂ * c)) * ζ) ∧
      ‖ζ - 1‖ ≤ 6 * ‖b₁ / (b₂ - b₁)‖ * (2 * (1 + ‖b₁ / b₂‖) / ‖b₁‖ * m) := by
  obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = a₁ * cexp (b₁ * c) := ⟨_, rfl⟩
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀, Y₀ = a₂ * cexp (b₂ * c) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = a₁ * cexp (b₁ * w) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = a₂ * cexp (b₂ * w) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = b₁ / (b₂ - b₁) := ⟨_, rfl⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = -(b₁ / b₂) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (1 + ‖b₁ / b₂‖) / ‖b₁‖ := ⟨_, rfl⟩
  rw [← hX₀, ← hY₀] at hc
  rw [← hX, ← hY] at hw ⊢
  rw [← hX₀, ← hY₀, ← hβ, ← hK]
  rw [← hK] at h2 h3
  rw [← hβ] at h3 hp
  have hd0 : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr hb.symm
  have hX0 : X ≠ 0 := by rw [hX]; exact mul_ne_zero ha₁ (exp_ne_zero _)
  have hXn : 0 < ‖X‖ := norm_pos_iff.mpr hX0
  have hu₀n : ‖u₀‖ = ‖b₁ / b₂‖ := by rw [hu₀, norm_neg]
  have hY₀u : Y₀ = u₀ * X₀ := by
    rw [hu₀]; field_simp; linear_combination hc
  have hβu : β * (1 + u₀) = -u₀ := by
    rw [hβ, hu₀]; field_simp; ring
  -- `u = Y / X` and `η = 1 - u / u₀`
  have hXw : X = X₀ * cexp (b₁ * (w - c)) := by
    rw [hX, hX₀, mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hexp : cexp ((b₂ - b₁) * (w - c)) * cexp (b₁ * (w - c)) = cexp (b₂ * (w - c)) := by
    rw [← Complex.exp_add]; congr 1; ring
  obtain ⟨η, hη⟩ : ∃ η, η = 1 - cexp ((b₂ - b₁) * (w - c)) := ⟨_, rfl⟩
  have hYX : Y = u₀ * (1 - η) * X := by
    have hYw : Y = Y₀ * cexp (b₂ * (w - c)) := by
      rw [hY, hY₀, mul_assoc, ← Complex.exp_add]; congr 2; ring
    rw [hYw, hY₀u, hXw, hη, sub_sub_cancel, ← hexp]; ring
  have hlin : b₁ * X + b₂ * Y = b₁ * η * X := by
    rw [hYX, hu₀]; field_simp; ring
  -- `|η| ≤ K m`
  have hYn : ‖Y‖ ≤ ‖b₁ / b₂‖ * (1 + ‖η‖) * ‖X‖ := by
    rw [hYX, norm_mul, norm_mul, hu₀n]
    gcongr
    simpa using norm_sub_le (1 : ℂ) η
  have hη1 : ‖b₁‖ * ‖η‖ < m * (1 + ‖b₁ / b₂‖ * (1 + ‖η‖)) := by
    rw [hlin, norm_mul, norm_mul] at hw
    have h4 := mul_le_mul_of_nonneg_left hYn hm0.le
    have h5 : ‖b₁‖ * ‖η‖ * ‖X‖ < m * (1 + ‖b₁ / b₂‖ * (1 + ‖η‖)) * ‖X‖ := by nlinarith
    exact lt_of_mul_lt_mul_right h5 hXn.le
  have hb₁n : 0 < ‖b₁‖ := norm_pos_iff.mpr hb₁
  have hηK : ‖η‖ ≤ K * m := by
    rw [hK, div_mul_eq_mul_div, le_div_iff₀ hb₁n]
    have h4 := mul_le_mul_of_nonneg_right h1 (norm_nonneg η)
    nlinarith
  have hη2 : ‖η‖ ≤ 1 / 2 := hηK.trans h2
  have hβη : ‖β‖ * ‖η‖ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hηK (norm_nonneg β)).trans h3
  -- the logarithm of `1 - η`
  have h1η : (1 : ℂ) - η ≠ 0 := by rw [hη, sub_sub_cancel]; exact exp_ne_zero _
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = log (1 - η) := ⟨_, rfl⟩
  have hℓn : ‖ℓ‖ ≤ 3 / 2 * ‖η‖ := by
    have := norm_log_one_add_half_le_self (z := -η) (by rw [norm_neg]; exact hη2)
    rwa [← sub_eq_add_neg, norm_neg, ← hℓ] at this
  have hℓe : cexp ℓ = 1 - η := by rw [hℓ]; exact exp_log h1η
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (b₂ - b₁) * (w - c) - ℓ = n * (2 * Real.pi * I) := by
    rw [← Complex.exp_eq_one_iff, Complex.exp_sub, hℓe, hη, sub_sub_cancel, div_self (exp_ne_zero _)]
  -- `b₁ (w - c) = β ℓ + β · 2πin`, and the second exponential is a positive real
  have hb₁wc : b₁ * (w - c) = β * ℓ + β * (n * (2 * Real.pi * I)) := by
    have h4 : (b₂ - b₁) * (w - c) = ℓ + n * (2 * Real.pi * I) := by rw [← hn]; ring
    have h5 : b₁ = β * (b₂ - b₁) := by rw [hβ, div_mul_cancel₀ _ hd0]
    rw [h5, mul_assoc, h4]; ring
  obtain ⟨s, hs⟩ : ∃ s : ℝ, β = (p : ℂ) + s * I := ⟨β.im, by
    conv_lhs => rw [← Complex.re_add_im β]
    rw [hp, Complex.ofReal_intCast]⟩
  set T : ℝ := Real.exp (-(2 * Real.pi * n * s)) with hT
  have hexpT : cexp (β * (n * (2 * Real.pi * I))) = (T : ℂ) := by
    have h4 : β * (n * (2 * Real.pi * I)) = ((n * p : ℤ) : ℂ) * (2 * Real.pi * I) +
        ((-(2 * Real.pi * n * s) : ℝ) : ℂ) := by
      rw [hs]; push_cast; linear_combination (2 * Real.pi * n * s : ℂ) * I_sq
    rw [h4, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, hT, Complex.ofReal_exp]
  -- the factor `ζ`
  refine ⟨T, Real.exp_pos _, cexp (β * ℓ) * (1 + β * η), ?_, ?_⟩
  · have h4 : X = X₀ * cexp (β * ℓ) * T := by
      rw [hXw, hb₁wc, Complex.exp_add, hexpT]; ring
    rw [hYX, h4, hY₀u]
    linear_combination (-(X₀ * cexp (β * ℓ) * T * η)) * hβu
  · have hβℓ : ‖β * ℓ‖ ≤ 1 := by
      rw [norm_mul]
      have := mul_le_mul_of_nonneg_left hℓn (norm_nonneg β)
      nlinarith
    have h4 : ‖cexp (β * ℓ) - 1‖ ≤ 3 * (‖β‖ * ‖η‖) := by
      refine (norm_exp_sub_one_le hβℓ).trans ?_
      rw [norm_mul]
      have := mul_le_mul_of_nonneg_left hℓn (norm_nonneg β)
      nlinarith
    have h5 : ‖1 + β * η‖ ≤ 3 / 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul]; linarith
    have h6 : cexp (β * ℓ) * (1 + β * η) - 1 = (cexp (β * ℓ) - 1) * (1 + β * η) + β * η := by ring
    rw [h6]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h7 := mul_le_mul h4 h5 (norm_nonneg _) (by positivity)
    have h8 := mul_le_mul_of_nonneg_left hηK (norm_nonneg β)
    nlinarith [norm_nonneg β, norm_nonneg η]

lemma ev_small {C d : ℝ} (hd : 0 < d) : ∀ᶠ m in 𝓝[>] (0 : ℝ), m * C ≤ d := by
  have h : Tendsto (fun m : ℝ => m * C) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun m : ℝ => m * C) (𝓝 0) (𝓝 (0 * C)) := (continuous_mul_const C).tendsto 0
    rw [zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact (h.eventually (Iio_mem_nhds hd)).mono fun m hm => le_of_lt hm

/-- **Two terms.** Let `f(z) = a₁ e^{b₁ z} + a₂ e^{b₂ z}` with `a₁, a₂ ≠ 0` and `b₁ ≠ b₂`. Suppose that
`f` has a critical point `c` whose value `v = f(c)` satisfies `Re (b₁ v) < 0` and `Re (b₂ v) < 0`, so
that `f` tends to `0` in a sector around the direction of `v`, and that `Re (b₁ / (b₂ - b₁))` is an
integer. Then the escaping set of `f` is a null set. -/
theorem two_terms {a₁ a₂ b₁ b₂ c : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb : b₁ ≠ b₂)
    (hc : deriv (expSum ![a₁, a₂] ![b₁, b₂]) c = 0)
    (hv₁ : (b₁ * expSum ![a₁, a₂] ![b₁, b₂] c).re < 0)
    (hv₂ : (b₂ * expSum ![a₁, a₂] ![b₁, b₂] c).re < 0)
    (hp : ∃ p : ℤ, (b₁ / (b₂ - b₁)).re = p) :
    volume {z : ℂ | Tendsto (fun n : ℕ => ‖(expSum ![a₁, a₂] ![b₁, b₂])^[n] z‖) atTop atTop} = 0 := by
  obtain ⟨p, hp⟩ := hp
  set a : Fin 2 → ℂ := ![a₁, a₂] with hadef
  set b : Fin 2 → ℂ := ![b₁, b₂] with hbdef
  have hf : ∀ z, es b a z = a₁ * cexp (b₁ * z) + a₂ * cexp (b₂ * z) := fun z => by
    simp [es, hadef, hbdef, Fin.sum_univ_two]
  have hf' : ∀ z, deriv (es b a) z = b₁ * (a₁ * cexp (b₁ * z)) + b₂ * (a₂ * cexp (b₂ * z)) :=
    fun z => by rw [deriv_es]; simp [es, hadef, hbdef, Fin.sum_univ_two, mul_assoc]
  rw [expSum_eq] at hc hv₁ hv₂ ⊢
  rw [hf'] at hc
  rw [hf] at hv₁ hv₂
  set v := a₁ * cexp (b₁ * c) + a₂ * cexp (b₂ * c) with hv
  have hb₁ : b₁ ≠ 0 := fun h => by rw [h, zero_mul, zero_re] at hv₁; exact lt_irrefl _ hv₁
  have hb₂ : b₂ ≠ 0 := fun h => by rw [h, zero_mul, zero_re] at hv₂; exact lt_irrefl _ hv₂
  have hv0 : v ≠ 0 := fun h => by rw [h, mul_zero, zero_re] at hv₁; exact lt_irrefl _ hv₁
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  -- the direction of `v`
  have hdir : ∀ bj : ℂ, (bj * v).re < 0 → (bj * cexp (arg v * I)).re < 0 := fun bj h => by
    have h1 : bj * v = (‖v‖ : ℂ) * (bj * cexp (arg v * I)) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I v]
      ring
    rw [h1, re_ofReal_mul] at h
    nlinarith
  have hre : ∀ j, (b j * cexp (arg v * I)).re < 0 := Fin.forall_fin_two.mpr ⟨hdir b₁ hv₁, hdir b₂ hv₂⟩
  have ha' : ∀ j, a j ≠ 0 := Fin.forall_fin_two.mpr ⟨ha₁, ha₂⟩
  have hb' : Function.Injective b := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h hb
    · exact absurd h.symm hb
    · rfl
  -- the constants
  set K : ℝ := 2 * (1 + ‖b₁ / b₂‖) / ‖b₁‖ with hK
  set β' : ℝ := ‖b₁ / (b₂ - b₁)‖ with hβ'
  have hb₁n : 0 < ‖b₁‖ := norm_pos_iff.mpr hb₁
  obtain ⟨m, hm0, C1, C2, C3, C4, C5⟩ := (eventually_mem_nhdsWithin.and ((ev_small (C := ‖b₁ / b₂‖)
    (half_pos hb₁n)).and ((ev_small (C := K) (by norm_num : (0:ℝ) < 1 / 2)).and
    ((ev_small (C := β' * K) (by norm_num : (0:ℝ) < 1 / 2)).and
    ((ev_small (C := 6 * β' * K * ‖b₁ * v‖) (neg_pos.mpr hv₁)).and
    (ev_small (C := 6 * β' * K * ‖b₂ * v‖) (neg_pos.mpr hv₂))))))).exists
  have hm0' : 0 < m := hm0
  have C2' : K * m ≤ 1 / 2 := by linarith [mul_comm m K]
  have C3' : β' * (K * m) ≤ 1 / 2 := by linarith [show β' * (K * m) = m * (β' * K) by ring]
  have key : ∀ {t : ℝ} {ζ bj : ℂ}, 0 < t → ‖ζ - 1‖ ≤ 6 * β' * (K * m) →
      m * (6 * β' * K * ‖bj * v‖) ≤ -(bj * v).re → (bj * ((t : ℂ) * (v * ζ))).re ≤ 0 := by
    intro t ζ bj ht hζ hbj
    have h1 : bj * ((t : ℂ) * (v * ζ)) = (t : ℂ) * (bj * v + bj * v * (ζ - 1)) := by ring
    rw [h1, re_ofReal_mul, add_re]
    have h2 := (le_abs_self _).trans (Complex.abs_re_le_norm (bj * v * (ζ - 1)))
    rw [norm_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left hζ (norm_nonneg (bj * v))
    have h4 : (bj * v).re + (bj * v * (ζ - 1)).re ≤ 0 := by nlinarith
    nlinarith
  refine escaping_null_of_dir ha' hb' (by norm_num) hre ⟨m, ‖a₁‖ + ‖a₂‖, 0, hm0', fun w _ hw => ?_⟩
  have htr : ‖tr b a w‖ ≤ ‖a₁ * cexp (b₁ * w)‖ + ‖a₂ * cexp (b₂ * w)‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (Fin.forall_fin_two.mpr
      ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩)
  have hw' : ‖b₁ * (a₁ * cexp (b₁ * w)) + b₂ * (a₂ * cexp (b₂ * w))‖ <
      m * (‖a₁ * cexp (b₁ * w)‖ + ‖a₂ * cexp (b₂ * w)‖) := by
    rw [hf'] at hw; exact hw.trans_le (mul_le_mul_of_nonneg_left htr hm0'.le)
  obtain ⟨t, ht, ζ, hfw, hζ⟩ := near ha₁ hb₁ hb₂ hb hc hp hm0' C1 C2' C3' hw'
  have hfw' : es b a w = (t : ℂ) * (v * ζ) := by rw [hf, hfw]
  rw [hfw']
  have hbound : ∀ {aj bj : ℂ}, (bj * ((t : ℂ) * (v * ζ))).re ≤ 0 → ‖aj‖ ≤ ‖a₁‖ + ‖a₂‖ →
      ‖aj * cexp (bj * ((t : ℂ) * (v * ζ)))‖ ≤ ‖a₁‖ + ‖a₂‖ := by
    intro aj bj h1 h2
    rw [norm_mul, Complex.norm_exp]
    calc ‖aj‖ * Real.exp (bj * ((t : ℂ) * (v * ζ))).re ≤ ‖aj‖ * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr h1) (norm_nonneg _)
      _ ≤ ‖a₁‖ + ‖a₂‖ := by rw [mul_one]; exact h2
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (Fin.forall_fin_two.mpr
    ⟨hbound (key ht hζ C4) (le_add_of_nonneg_right (norm_nonneg _)),
     hbound (key ht hζ C5) (le_add_of_nonneg_left (norm_nonneg _))⟩)

/-- The hypotheses of `two_terms` can be met: they hold for the example of `CriticalExample.lean`,
`λ₀ (e^z + e^{(1+2πi)z})`, whose critical values `-e^{Re c + k}` are unbounded. -/
theorem two_terms_example :
    volume {z : ℂ | Tendsto (fun n : ℕ => ‖(expSum ![CritEx.lam, CritEx.lam] ![1, CritEx.βe])^[n] z‖)
      atTop atTop} = 0 := by
  have hcrit := CritEx.critical 0
  simp only [Nat.cast_zero, add_zero] at hcrit
  have hv : expSum ![CritEx.lam, CritEx.lam] ![1, CritEx.βe] CritEx.c₁ =
      -((Real.exp CritEx.c₁.re : ℝ) : ℂ) := hcrit.2
  refine two_terms CritEx.lam_ne CritEx.lam_ne CritEx.one_ne_βe (c := CritEx.c₁) hcrit.1 ?_ ?_ ⟨0, ?_⟩
  · rw [hv, one_mul, neg_re, ofReal_re, neg_neg_iff_pos]; exact Real.exp_pos _
  · rw [hv, mul_neg, neg_re, re_mul_ofReal, CritEx.βe_re, one_mul, neg_neg_iff_pos]; exact Real.exp_pos _
  · simp [CritEx.βe]

end ExpSum.TwoTerms
