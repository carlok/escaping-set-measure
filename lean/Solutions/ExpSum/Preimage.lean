import Mathlib
import Solutions.ExpSum.Divided
import Solutions.ExpSum.Area

/-! Preimages of small sets under exponential sums on small discs. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace ExpSum

variable {q : ℕ}

lemma deriv_es (b c : Fin q → ℂ) : deriv (es b c) = es b (fun j => b j * c j) := by
  ext ζ
  have h1 : HasDerivAt (es b c) (∑ j, c j * (cexp (b j * ζ) * b j)) ζ := by
    unfold es
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact (((hasDerivAt_id ζ).const_mul (b j)).cexp.const_mul (c j)).congr_deriv (by simp)
  rw [h1.deriv]; unfold es
  exact Finset.sum_congr rfl fun j _ => by ring

lemma norm_wt_le {k : ℕ} {s : Fin (k + 1) → ℂ} {d : ℝ} (hd : 0 < d) (hs : ∀ i j, i ≠ j → d ≤ ‖s i - s j‖)
    (i : Fin (k + 1)) : ‖wt s i‖ ≤ (d ^ k)⁻¹ := by
  unfold wt
  rw [norm_prod]
  calc _ ≤ ∏ _j ∈ Finset.univ.erase i, d⁻¹ := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
        rw [norm_inv]
        exact inv_anti₀ hd (hs i j (Finset.ne_of_mem_erase hj).symm)
    _ = _ := by simp

/-- Sublevel sets of an exponential sum on a small disc, and a lower bound for its maximum there. -/
theorem sublevel {b : Fin q → ℂ} (hb : Function.Injective b) (hq : 0 < q) :
    ∃ t₀ C κ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 1 ≤ C ∧ 0 < κ ∧ ∀ c : Fin q → ℂ, ∀ r : ℝ, 0 < r → r ≤ t₀ →
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ ζ₀ : ℂ, ‖ζ₀‖ ≤ r →
        volume {ζ | ‖ζ‖ ≤ r ∧ ‖es b c ζ‖ < δ ^ (q - 1) * ‖es b c ζ₀‖ / C} ≤ ENNReal.ofReal (C * δ ^ 2 * r ^ 2)) ∧
      ∃ ζ : ℂ, ‖ζ‖ ≤ r ∧ κ * ‖c‖ * r ^ (q - 1) ≤ ‖es b c ζ‖ := by
  obtain ⟨t₀, C, κ, ht0, ht1, hC, hκ, H0⟩ := exists_scale hb hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  have hC1 : q * C ≤ q * C * Real.pi := le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three])
  refine ⟨t₀, q * C * Real.pi, κ / (2 * q * q ^ q), ht0, ht1, le_trans (by nlinarith) hC1, by positivity,
    fun c r hr hrt => ?_⟩
  obtain ⟨k, hkq, H, hlow, hup, hdiv⟩ := H0 c r hr hrt
  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hkq
  -- an upper bound for the divided differences
  have hdu : ∀ s : Fin (k + 1) → ℂ, ∀ d > 0, (∀ i j, i ≠ j → d ≤ ‖s i - s j‖) → (∀ i, ‖s i‖ ≤ r) →
      H ≤ ∑ i, ‖es b c (s i)‖ * (d ^ k)⁻¹ := fun s d hd hs hsr => by
    have hinj : Function.Injective s := fun i j hij => by
      by_contra hne
      have := hs i j hne
      rw [hij, sub_self, norm_zero] at this; linarith
    refine (hdiv s hinj hsr).trans (norm_sum_le_of_le _ fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_wt_le hd hs i) (norm_nonneg _)
  refine ⟨fun δ hδ hδ1 ζ₀ hζ₀ => ?_, ?_⟩
  · set S := {ζ | ‖ζ‖ ≤ r ∧ ‖es b c ζ‖ < δ ^ (q - 1) * ‖es b c ζ₀‖ / (q * C * Real.pi)} with hS
    rcases exists_separated S (d := δ * r) (by positivity) k with h | ⟨s, hsS, hsd⟩
    · refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : (k:ℝ) ≤ q := by exact_mod_cast hkq.le
      calc (k:ℝ) * (Real.pi * (δ * r) ^ 2) ≤ q * (Real.pi * (δ * r) ^ 2) := by gcongr
        _ ≤ (q * C) * (Real.pi * (δ * r) ^ 2) := by gcongr; nlinarith
        _ = _ := by ring
    · exfalso
      have h1 := hdu s (δ * r) (by positivity) (fun i j hij => (hsd i j hij).le) fun i => (hsS i).1
      have h2 : ∀ i, ‖es b c (s i)‖ < δ ^ k * (H * r ^ k) / q := fun i => by
        refine lt_of_lt_of_le (hsS i).2 ?_
        have h3 : δ ^ (q - 1) ≤ δ ^ k := pow_le_pow_of_le_one hδ.le hδ1 (by omega)
        have hHr : 0 ≤ C * (H * r ^ k) := (norm_nonneg _).trans (hup ζ₀ hζ₀)
        calc _ ≤ δ ^ (q - 1) * ‖es b c ζ₀‖ / (q * C) := by gcongr
          _ ≤ δ ^ k * (C * (H * r ^ k)) / (q * C) := by gcongr; exact hup ζ₀ hζ₀
          _ = _ := by field_simp
      have h4 : ∑ i, ‖es b c (s i)‖ * ((δ * r) ^ k)⁻¹ < ∑ _i : Fin (k + 1), H / q := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
        calc _ < δ ^ k * (H * r ^ k) / q * ((δ * r) ^ k)⁻¹ := by
              exact mul_lt_mul_of_pos_right (h2 i) (by positivity)
          _ = _ := by rw [mul_pow]; field_simp
      have h5 : 0 ≤ H := by
        have h6 : 0 ≤ H * r ^ k := le_trans (by positivity) hlow
        exact nonneg_of_mul_nonneg_left h6 (by positivity)
      have h7 : ∑ _i : Fin (k + 1), H / q ≤ H := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
          div_le_iff₀ (by linarith), mul_comm]
        exact mul_le_mul_of_nonneg_left hk1 h5
      linarith
  · by_cases hc : ‖c‖ = 0
    · exact ⟨0, by simpa using hr.le, by rw [hc]; simp⟩
    have hc0 : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc)
    by_contra hcon
    push Not at hcon
    set X : ℝ := κ * ‖c‖ * r ^ (q - 1) with hX
    have hX0 : 0 < X := by positivity
    have h1 : ∀ ζ : ℂ, ‖ζ‖ ≤ r → ‖es b c ζ‖ ≤ X / (2 * q * q ^ q) := fun ζ hζ =>
      (hcon ζ hζ).le.trans (le_of_eq (by rw [hX]; ring))
    set s : Fin (k + 1) → ℂ := fun i => ((r * i / q : ℝ) : ℂ) with hs
    have hs1 : ∀ i j, i ≠ j → r / q ≤ ‖s i - s j‖ := fun i j hij => by
      have h2 : s i - s j = ((r / q * ((i:ℝ) - j) : ℝ) : ℂ) := by simp only [hs]; push_cast; ring
      rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < r / q)]
      refine le_mul_of_one_le_right (by positivity) ?_
      have h3 : ((i:ℕ):ℤ) - (j:ℕ) ≠ 0 := by
        intro h; exact hij (Fin.ext (by omega))
      have h4 := Int.one_le_abs h3
      exact_mod_cast h4
    have hs2 : ∀ i, ‖s i‖ ≤ r := fun i => by
      simp only [hs, Complex.norm_real, Real.norm_eq_abs]
      have hi : ((i:ℕ):ℝ) ≤ q := by exact_mod_cast (by omega : (i:ℕ) ≤ q)
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
      gcongr
    have h5 := hdu s (r / q) (by positivity) hs1 hs2
    have h6 : H * r ^ k ≤ X / 2 := by
      calc H * r ^ k ≤ (∑ i, ‖es b c (s i)‖ * ((r / q) ^ k)⁻¹) * r ^ k := by gcongr
        _ ≤ (∑ _i : Fin (k + 1), X / (2 * q * q ^ q) * ((r / q) ^ k)⁻¹) * r ^ k := by
            gcongr with i; exact h1 _ (hs2 i)
        _ = (k + 1 : ℕ) * (X / (2 * q * q ^ q)) * q ^ k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]; field_simp
        _ ≤ q * (X / (2 * q * q ^ q)) * q ^ q := by
            gcongr
        _ = X / 2 := by field_simp
    linarith

/-- On a small disc an exponential sum with `q` nonzero frequencies takes every value at most `q` times. -/
theorem valence {b : Fin q → ℂ} (hb : Function.Injective b) (hb0 : ∀ j, b j ≠ 0) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 ∧ ∀ c : Fin q → ℂ, c ≠ 0 → ∀ w : ℂ, ∀ T : Finset ℂ,
      (∀ ζ ∈ T, ‖ζ‖ ≤ t₁ ∧ es b c ζ = w) → T.card ≤ q := by
  have hb' : Function.Injective (Fin.cons 0 b : Fin (q + 1) → ℂ) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨j, hj⟩ => hb0 j hj, hb⟩
  obtain ⟨t₁, C, κ, ht0, ht1, hC, hκ, H0⟩ := exists_scale hb' (Nat.succ_pos q)
  refine ⟨t₁, ht0, ht1, fun c hc w T hT => ?_⟩
  by_contra hcard
  push Not at hcard
  set c' : Fin (q + 1) → ℂ := Fin.cons (-w) c with hc'
  have hc'0 : c' ≠ 0 := fun h => hc (by ext j; have := congrFun h j.succ; simpa [hc'] using this)
  have hes : ∀ ζ, es (Fin.cons 0 b : Fin (q + 1) → ℂ) c' ζ = es b c ζ - w := fun ζ => by
    unfold es; rw [Fin.sum_univ_succ]; simp [hc']; ring
  obtain ⟨k, hkq, H, hlow, -, hdiv⟩ := H0 c' t₁ ht0 le_rfl
  have hH : 0 < H := by
    have h1 : 0 < H * t₁ ^ k := lt_of_lt_of_le (by have := norm_pos_iff.mpr hc'0; positivity) hlow
    exact pos_of_mul_pos_left h1 (by positivity)
  let e : Fin (k + 1) → ℂ := fun i => (T.equivFin.symm (Fin.castLE (by omega) i) : ℂ)
  have he : Function.Injective e := fun i j hij => by
    have h1 := T.equivFin.symm.injective (Subtype.ext hij)
    exact Fin.castLE_injective _ h1
  have heT : ∀ i, e i ∈ T := fun i => (T.equivFin.symm (Fin.castLE (by omega) i)).2
  have h1 := hdiv e he fun i => (hT _ (heT i)).1
  have h2 : ∑ i, es (Fin.cons 0 b : Fin (q + 1) → ℂ) c' (e i) * wt e i = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hes, (hT _ (heT i)).2, sub_self, zero_mul]
  rw [h2, norm_zero] at h1
  linarith

/-- The size of the preimage of a set `X` on a small disc. -/
theorem preimage_le {b : Fin q → ℂ} (hb : Function.Injective b) (hb0 : ∀ j, b j ≠ 0) (hq : 0 < q) :
    ∃ t₀ C κ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 1 ≤ C ∧ 0 < κ ∧ ∀ c : Fin q → ℂ, c ≠ 0 → ∀ r : ℝ, 0 < r → r ≤ t₀ →
      (∃ ζ : ℂ, ‖ζ‖ ≤ r ∧ κ * ‖c‖ * r ^ (q - 1) ≤ ‖deriv (es b c) ζ‖) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ ζ₀ : ℂ, ‖ζ₀‖ ≤ r →
        volume {ζ | ‖ζ‖ ≤ r ∧ ‖deriv (es b c) ζ‖ < δ ^ (q - 1) * ‖deriv (es b c) ζ₀‖ / C}
          ≤ ENNReal.ofReal (C * δ ^ 2 * r ^ 2)) ∧
      ∀ X : Set ℂ, MeasurableSet X → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ ζ₀ : ℂ, ‖ζ₀‖ ≤ r → deriv (es b c) ζ₀ ≠ 0 →
        volume {ζ | ‖ζ‖ ≤ r ∧ es b c ζ ∈ X} ≤ ENNReal.ofReal (C * δ ^ 2 * r ^ 2)
          + ENNReal.ofReal (C / ((δ ^ (q - 1)) ^ 2 * ‖deriv (es b c) ζ₀‖ ^ 2)) * volume X := by
  obtain ⟨t₀, C, κ, ht0, ht1, hC, hκ, H1⟩ := sublevel hb hq
  obtain ⟨t₁, ht10, ht11, H2⟩ := valence hb hb0
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min (fun j => ‖b j‖)
  set β := ‖b j₀‖ with hβ
  have hβ0 : 0 < β := norm_pos_iff.mpr (hb0 j₀)
  have hbc : ∀ c : Fin q → ℂ, β * ‖c‖ ≤ ‖fun j => b j * c j‖ := fun c => by
    rw [mul_comm, ← le_div_iff₀ hβ0]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [le_div_iff₀ hβ0]
    calc ‖c j‖ * β ≤ ‖c j‖ * ‖b j‖ := by gcongr; exact hj₀ j
      _ = ‖b j * c j‖ := by rw [norm_mul, mul_comm]
      _ ≤ _ := norm_le_pi_norm (fun j => b j * c j) j
  have hCC : C ≤ q * C ^ 2 := by nlinarith
  have hC0 : 0 < C := by linarith
  refine ⟨min t₀ t₁, q * C ^ 2, κ * β, lt_min ht0 ht10, (min_le_left _ _).trans ht1, hC.trans hCC, by positivity,
    fun c hc r hr hrt => ?_⟩
  obtain ⟨h1, ζ₁, hζ₁, hζ₁2⟩ := H1 (fun j => b j * c j) r hr (hrt.trans (min_le_left _ _))
  rw [← deriv_es] at h1 hζ₁2
  have hS : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ ζ₀ : ℂ, ‖ζ₀‖ ≤ r →
      volume {ζ | ‖ζ‖ ≤ r ∧ ‖deriv (es b c) ζ‖ < δ ^ (q - 1) * ‖deriv (es b c) ζ₀‖ / C}
          ≤ ENNReal.ofReal (q * C ^ 2 * δ ^ 2 * r ^ 2) := fun δ hδ hδ1 ζ₀ hζ₀ =>
    (h1 δ hδ hδ1 ζ₀ hζ₀).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  refine ⟨⟨ζ₁, hζ₁, le_trans ?_ hζ₁2⟩, fun δ hδ hδ1 ζ₀ hζ₀ => ?_, fun X hX δ hδ hδ1 ζ₀ hζ₀ hd0 => ?_⟩
  · calc _ = κ * (β * ‖c‖) * r ^ (q - 1) := by ring
      _ ≤ _ := by gcongr; exact hbc c
  · refine (measure_mono ?_).trans (hS δ hδ hδ1 ζ₀ hζ₀)
    rintro ζ ⟨h3, h4⟩
    exact ⟨h3, lt_of_lt_of_le h4 (by gcongr)⟩
  · have hM : 0 < ‖deriv (es b c) ζ₀‖ := norm_pos_iff.mpr hd0
    set m : ℝ := δ ^ (q - 1) * ‖deriv (es b c) ζ₀‖ / C with hm
    have hm0 : 0 < m := by positivity
    have hcd := continuous_deriv_of_entire (differentiable_es b c)
    set A : Set ℂ := {ζ | (‖ζ‖ ≤ r ∧ es b c ζ ∈ X) ∧ m ≤ ‖deriv (es b c) ζ‖} with hA
    have hAm : MeasurableSet A :=
      ((measurableSet_le measurable_norm measurable_const).inter ((continuous_es b c).measurable hX)).inter
        (measurableSet_le measurable_const hcd.norm.measurable)
    have h2 := lint_le_card_mul (differentiable_es b c) hAm hX
      (fun ζ hζ h0 => by have := hζ.2; rw [h0, norm_zero] at this; linarith) (fun ζ hζ => hζ.1.2) (q := q)
      (fun w T hT => H2 c hc w T fun ζ hζ => ⟨(hT ζ hζ).1.1.1.trans (hrt.trans (min_le_right _ _)), (hT ζ hζ).2⟩)
    have h3 : ENNReal.ofReal (m ^ 2) * volume A ≤ q * volume X := by
      refine le_trans ?_ h2
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hAm fun ζ hζ => ENNReal.ofReal_le_ofReal ?_
      have := hζ.2; gcongr
    have h4 : volume A ≤ ENNReal.ofReal (q * C ^ 2 / ((δ ^ (q - 1)) ^ 2 * ‖deriv (es b c) ζ₀‖ ^ 2)) * volume X := by
      have h5 : ENNReal.ofReal (m ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have h6 : q * C ^ 2 / ((δ ^ (q - 1)) ^ 2 * ‖deriv (es b c) ζ₀‖ ^ 2) = (m ^ 2)⁻¹ * q := by
        rw [hm]; field_simp
      rw [h6, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
        mul_assoc]
      exact (ENNReal.mul_le_iff_le_inv h5 ENNReal.ofReal_ne_top).mp h3
    refine le_trans ?_ (add_le_add (hS δ hδ hδ1 ζ₀ hζ₀) h4)
    refine le_trans (measure_mono fun ζ hζ => ?_) (measure_union_le _ _)
    by_cases h5 : m ≤ ‖deriv (es b c) ζ‖
    · exact Or.inr ⟨hζ, h5⟩
    · exact Or.inl ⟨hζ.1, not_le.mp h5⟩

/-- The size of the preimage of a set `X` of area at most `D s ^ 2`, with the exact exponent `1 / q`. -/
theorem preimage_pow {b : Fin q → ℂ} (hb : Function.Injective b) (hb0 : ∀ j, b j ≠ 0) (hq : 0 < q) :
    ∃ t₀ C κ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 1 ≤ C ∧ 0 < κ ∧ ∀ c : Fin q → ℂ, c ≠ 0 → ∀ r : ℝ, 0 < r → r ≤ t₀ →
      (∃ ζ : ℂ, ‖ζ‖ ≤ r ∧ κ * ‖c‖ * r ^ (q - 1) ≤ ‖deriv (es b c) ζ‖) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ ζ₀ : ℂ, ‖ζ₀‖ ≤ r →
        volume {ζ | ‖ζ‖ ≤ r ∧ ‖deriv (es b c) ζ‖ < δ ^ (q - 1) * ‖deriv (es b c) ζ₀‖ / C}
          ≤ ENNReal.ofReal (C * δ ^ 2 * r ^ 2)) ∧
      ∀ X : Set ℂ, MeasurableSet X → ∀ D s : ℝ, 0 ≤ D → D ≤ 1 → 0 < s → volume X ≤ ENNReal.ofReal (D * s ^ 2) →
        ∀ ζ₀ : ℂ, ‖ζ₀‖ ≤ r → s ≤ r * ‖deriv (es b c) ζ₀‖ →
        volume {ζ | ‖ζ‖ ≤ r ∧ es b c ζ ∈ X} ≤ ENNReal.ofReal (C * r ^ 2 * D ^ (1 / (q:ℝ))) := by
  obtain ⟨t₀, C, κ, ht0, ht1, hC, hκ, H⟩ := preimage_le hb hb0 hq
  have hC0 : 0 < C := by linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  refine ⟨t₀, 2 * C, κ, ht0, ht1, by linarith, hκ, fun c hc r hr hrt => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H c hc r hr hrt
  refine ⟨h1, fun δ hδ hδ1 ζ₀ hζ₀ => ?_, fun X hX D s hD0 hD1 hs hXD ζ₀ hζ₀ hsr => ?_⟩
  · have h4 : ENNReal.ofReal (C * δ ^ 2 * r ^ 2) ≤ ENNReal.ofReal (2 * C * δ ^ 2 * r ^ 2) :=
      ENNReal.ofReal_le_ofReal (by gcongr; linarith)
    refine (measure_mono ?_).trans ((h2 δ hδ hδ1 ζ₀ hζ₀).trans h4)
    rintro ζ ⟨h5, h6⟩
    exact ⟨h5, lt_of_lt_of_le h6 (by gcongr; linarith)⟩
  -- the case of positive `D`
  have hpos : ∀ D : ℝ, 0 < D → D ≤ 1 → volume X ≤ ENNReal.ofReal (D * s ^ 2) →
      volume {ζ | ‖ζ‖ ≤ r ∧ es b c ζ ∈ X} ≤ ENNReal.ofReal (2 * C * r ^ 2 * D ^ (1 / (q:ℝ))) := fun D hD hD1 hXD => by
    set M := ‖deriv (es b c) ζ₀‖ with hM
    have hM0 : 0 < M := by
      by_contra h; push Not at h
      have : r * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le h
      linarith
    set δ : ℝ := D ^ (1 / (2 * q : ℝ)) with hδ
    have hδ0 : 0 < δ := Real.rpow_pos_of_pos hD _
    have hδ1 : δ ≤ 1 := Real.rpow_le_one hD.le hD1 (by positivity)
    have hδ2 : δ ^ 2 = D ^ (1 / (q:ℝ)) := by
      rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul hD.le]; congr 1; push_cast; field_simp
    have hδq : (δ ^ 2) ^ q = D := by
      rw [hδ2, ← Real.rpow_natCast, ← Real.rpow_mul hD.le, one_div, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
    have hδD : (δ ^ (q - 1)) ^ 2 * δ ^ 2 = D := by
      rw [← mul_pow, ← pow_succ, Nat.sub_add_cancel hq, ← hδq]; ring
    refine (h3 X hX δ hδ0 hδ1 ζ₀ hζ₀ (norm_pos_iff.mp hM0)).trans ?_
    have h4 : ENNReal.ofReal (C / ((δ ^ (q - 1)) ^ 2 * M ^ 2)) * volume X ≤ ENNReal.ofReal (C * δ ^ 2 * r ^ 2) := by
      calc _ ≤ ENNReal.ofReal (C / ((δ ^ (q - 1)) ^ 2 * M ^ 2)) * ENNReal.ofReal (D * s ^ 2) := by gcongr
        _ = ENNReal.ofReal (C / ((δ ^ (q - 1)) ^ 2 * M ^ 2) * (D * s ^ 2)) := (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h5 : s ^ 2 ≤ (r * M) ^ 2 := by gcongr
          calc C / ((δ ^ (q - 1)) ^ 2 * M ^ 2) * (D * s ^ 2)
              ≤ C / ((δ ^ (q - 1)) ^ 2 * M ^ 2) * (D * (r * M) ^ 2) := by gcongr
            _ = _ := by rw [← hδD]; field_simp
    calc _ ≤ ENNReal.ofReal (C * δ ^ 2 * r ^ 2) + ENNReal.ofReal (C * δ ^ 2 * r ^ 2) := by gcongr
      _ = ENNReal.ofReal (2 * C * r ^ 2 * D ^ (1 / (q:ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← hδ2]; congr 1; ring
  rcases hD0.lt_or_eq with hD | hD
  · exact hpos D hD hD1 hXD
  · subst hD
    have h0 : volume X = 0 := by simpa using hXD
    have h4 : Tendsto (fun D : ℝ => ENNReal.ofReal (2 * C * r ^ 2 * D ^ (1 / (q:ℝ)))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (2 * C * r ^ 2 * (0:ℝ) ^ (1 / (q:ℝ))))) := by
      refine ENNReal.tendsto_ofReal (Tendsto.const_mul _ ?_)
      exact ((Real.continuousAt_rpow_const 0 _ (Or.inr (by positivity))).tendsto).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h4 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with D hD
    exact hpos D hD.1 hD.2.le (by rw [h0]; exact zero_le)

end ExpSum
