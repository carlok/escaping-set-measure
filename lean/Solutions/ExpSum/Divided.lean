import Mathlib

/-! Exponential sums `h(ζ) = ∑ c_j exp(b_j ζ)` with fixed frequencies. At every small scale `r` one of the first `p`
Taylor coefficients dominates, and it is seen by the divided differences of `h` at points of the disc of radius `r`. -/

open Complex Finset Metric
open scoped Real

namespace ExpSum

variable {p : ℕ}

/-- The exponential sum with frequencies `b` and coefficients `c`. -/
noncomputable def es (b c : Fin p → ℂ) (ζ : ℂ) : ℂ := ∑ j, c j * cexp (b j * ζ)

/-- The Taylor coefficients of `es b c` at `0`. -/
noncomputable def tc (b c : Fin p → ℂ) (m : ℕ) : ℂ := ∑ j, c j * (b j ^ m / (m.factorial : ℂ))

lemma differentiable_es (b c : Fin p → ℂ) : Differentiable ℂ (es b c) := by unfold es; fun_prop

lemma continuous_es (b c : Fin p → ℂ) : Continuous (es b c) := (differentiable_es b c).continuous

/-- The weights of the divided difference at the points `s i`. -/
noncomputable def wt {k : ℕ} (s : Fin k → ℂ) (i : Fin k) : ℂ := ∏ j ∈ univ.erase i, (s i - s j)⁻¹

lemma prod_inv_eq_sum {k : ℕ} (hk : 0 < k) {s : Fin k → ℂ} (hs : Function.Injective s) {ξ : ℂ} (hξ : ∀ i, ξ ≠ s i) :
    ∏ i, (ξ - s i)⁻¹ = ∑ i, wt s i * (ξ - s i)⁻¹ := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  have h1 := Lagrange.eval_interpolate_not_at_node (s := univ) (v := s) (x := ξ) 1 (fun i _ => hξ i)
  rw [Lagrange.interpolate_one hs.injOn hne, Polynomial.eval_one, Lagrange.eval_nodal] at h1
  have h2 : ∏ i, (ξ - s i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hξ i)
  rw [prod_inv_distrib, eq_comm, ← mul_right_inj' h2, mul_inv_cancel₀ h2, h1]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.one_apply, mul_one, wt, Lagrange.nodalWeight]

/-- Cauchy's formula for divided differences. -/
lemma divided_eq_integral {k : ℕ} (hk : 0 < k) {s : Fin k → ℂ} (hs : Function.Injective s) {R : ℝ} (hR : 0 < R)
    (hsR : ∀ i, ‖s i‖ < R) {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    ∑ i, h (s i) * wt s i = (2 * π * I : ℂ)⁻¹ • ∮ ξ in C(0, R), h ξ * ∏ i, (ξ - s i)⁻¹ := by
  have hne : ∀ ξ ∈ sphere (0:ℂ) R, ∀ i, ξ ≠ s i := fun ξ hξ i he => by
    have h1 := hsR i; rw [← he, mem_sphere_zero_iff_norm.mp hξ] at h1; exact lt_irrefl _ h1
  have h1 : (∮ ξ in C(0, R), h ξ * ∏ i, (ξ - s i)⁻¹) = ∮ ξ in C(0, R), ∑ i, wt s i * ((ξ - s i)⁻¹ • h ξ) := by
    refine circleIntegral.integral_congr hR.le fun ξ hξ => ?_
    rw [prod_inv_eq_sum hk hs (hne ξ hξ), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]; ring
  rw [h1, circleIntegral.integral_fun_sum, smul_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [circleIntegral.integral_const_mul,
      hh.differentiableOn.circleIntegral_sub_inv_smul (mem_ball_zero_iff.mpr (hsR i)), smul_eq_mul, smul_eq_mul]
    field_simp
  · intro i _
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine continuousOn_const.mul (ContinuousOn.fun_smul ?_ hh.continuous.continuousOn)
    exact (continuousOn_id.sub continuousOn_const).inv₀ fun ξ hξ => sub_ne_zero.mpr (hne ξ hξ i)

/-- The coefficient of `ξ ^ k` of a polynomial as an integral. -/
lemma coeff_eq_integral (a : ℕ → ℂ) {k : ℕ} (hk : k < p) {R : ℝ} (hR : 0 < R) :
    (2 * π * I : ℂ)⁻¹ • ∮ ξ in C(0, R), (∑ m ∈ range p, a m * ξ ^ m) * (ξ ^ (k + 1))⁻¹ = a k := by
  have hne : ∀ ξ ∈ sphere (0:ℂ) R, ξ ≠ 0 := fun ξ hξ h0 => by
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hξ; exact hR.ne hξ
  have h1 : (∮ ξ in C(0, R), (∑ m ∈ range p, a m * ξ ^ m) * (ξ ^ (k + 1))⁻¹)
      = ∮ ξ in C(0, R), ∑ m ∈ range p, a m * (ξ - 0) ^ ((m : ℤ) - (k + 1)) := by
    refine circleIntegral.integral_congr hR.le fun ξ hξ => ?_
    simp only [sub_zero, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [zpow_sub₀ (hne ξ hξ), mul_assoc, div_eq_mul_inv]; norm_cast
  rw [h1, circleIntegral.integral_fun_sum]
  · rw [sum_eq_single k]
    · rw [circleIntegral.integral_const_mul]
      have h2 : ((k : ℤ) - (k + 1)) = -1 := by ring
      simp only [h2, zpow_neg_one]
      rw [circleIntegral.integral_sub_center_inv 0 hR.ne', smul_eq_mul]
      field_simp
    · intro m _ hm
      rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_zpow_of_ne (by omega), mul_zero]
    · intro h; exact absurd (mem_range.mpr hk) h
  · intro m _
    refine ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul ?_)
    exact (continuousOn_id.sub continuousOn_const).zpow₀ _ fun ξ hξ => Or.inl (by simpa using hne ξ hξ)

/-- The kernels for points close to `0` and for the point `0` are close. -/
lemma kernel_close {k : ℕ} (hk : k < p) {s : Fin (k + 1) → ℂ} {R N : ℝ} (hR : 0 < R) (hN : 4 * p ≤ N)
    (hs : ∀ i, ‖s i‖ ≤ R / N) {ξ : ℂ} (hξ : ‖ξ‖ = R) :
    ‖∏ i, (ξ - s i)⁻¹ - (ξ ^ (k + 1))⁻¹‖ ≤ 4 * p / N * (R ^ (k + 1))⁻¹ := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hN0 : 0 < N := by linarith
  have hξ0 : ξ ≠ 0 := by rw [← norm_pos_iff, hξ]; exact hR
  set u : Fin (k + 1) → ℂ := fun i => ξ * (ξ - s i)⁻¹ - 1 with hu
  have hsm : ∀ i, ‖u i‖ ≤ 2 / N := fun i => by
    have h1 : R / 2 ≤ ‖ξ - s i‖ := by
      have h2 := norm_sub_norm_le ξ (s i)
      have h3 : R / N ≤ R / 2 := by gcongr; linarith
      rw [hξ] at h2; linarith [hs i]
    have h0 : ξ - s i ≠ 0 := by rw [← norm_pos_iff]; linarith
    have h4 : u i = s i * (ξ - s i)⁻¹ := by simp only [hu]; field_simp; ring
    rw [h4, norm_mul, norm_inv]
    calc _ ≤ R / N * (R / 2)⁻¹ := by gcongr; exact hs i
      _ = 2 / N := by field_simp
  have h1 : ∏ i, (ξ - s i)⁻¹ - (ξ ^ (k + 1))⁻¹ = (ξ ^ (k + 1))⁻¹ * (∏ i, (1 + u i) - 1) := by
    have h2 : ∏ i, (1 + u i) = ξ ^ (k + 1) * ∏ i, (ξ - s i)⁻¹ := by
      simp only [hu, add_sub_cancel, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [h2]; field_simp
  have h3 : ∑ i, ‖u i‖ ≤ 2 * p / N := by
    calc _ ≤ ∑ _i : Fin (k + 1), 2 / N := sum_le_sum fun i _ => hsm i
      _ = (k + 1 : ℕ) * (2 / N) := by simp
      _ ≤ p * (2 / N) := by gcongr; omega
      _ = _ := by ring
  have h4 : ‖∏ i, (1 + u i) - 1‖ ≤ 4 * p / N := by
    refine (norm_prod_one_add_sub_one_le _ _).trans ?_
    have h5 : 0 ≤ ∑ i, ‖u i‖ := sum_nonneg fun i _ => norm_nonneg _
    have h6 : 2 * p / N ≤ 1 := by rw [div_le_one hN0]; linarith
    have h7 := Real.abs_exp_sub_one_le (x := ∑ i, ‖u i‖) (by rw [abs_of_nonneg h5]; linarith)
    rw [abs_of_nonneg h5] at h7
    calc _ ≤ _ := le_abs_self _
      _ ≤ _ := h7
      _ ≤ 2 * (2 * p / N) := by gcongr
      _ = _ := by ring
  rw [h1, norm_mul, norm_inv, norm_pow, hξ, mul_comm]
  gcongr

/-- The first `p` Taylor coefficients control the coefficients of the sum. -/
lemma exists_tc_lower {b : Fin p → ℂ} (hb : Function.Injective b) (hp : 0 < p) :
    ∃ κ > 0, ∀ c : Fin p → ℂ, ∃ m < p, κ * ‖c‖ ≤ ‖tc b c m‖ := by
  let L : (Fin p → ℂ) →ₗ[ℂ] (Fin p → ℂ) :=
    { toFun := fun c m => tc b c m
      map_add' := fun x y => by ext m; simp [tc, add_mul, sum_add_distrib]
      map_smul' := fun a x => by ext m; simp [tc, mul_sum, mul_assoc] }
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hb fun m => ?_
    have h1 : tc b c m = 0 := congrFun hc m
    have h2 : ((m : ℕ).factorial : ℂ) ≠ 0 := by exact_mod_cast (m : ℕ).factorial_ne_zero
    have h3 : tc b c m = (∑ j, c j * b j ^ (m : ℕ)) / ((m : ℕ).factorial : ℂ) := by
      unfold tc; rw [sum_div]; exact sum_congr rfl fun j _ => by rw [mul_div_assoc]
    rw [h3, div_eq_zero_iff] at h1
    exact h1.resolve_right h2
  obtain ⟨K, hK0, hK⟩ := L.exists_antilipschitzWith hL
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  refine ⟨(K:ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hK0), fun c => ?_⟩
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun m => ‖L c m‖) univ_nonempty
  refine ⟨m, m.2, ?_⟩
  have h1 : ‖c‖ ≤ K * ‖L c‖ := by
    have := hK.le_mul_dist c 0; simpa [dist_zero_right] using this
  have h2 : ‖L c‖ ≤ ‖L c m‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => hm i (mem_univ i)
  have hK' : (0:ℝ) < K := by exact_mod_cast hK0
  rw [inv_mul_le_iff₀ hK']
  exact h1.trans (by gcongr; exact h2)

/-- The error of the Taylor polynomial. -/
lemma taylor_error (b : Fin p → ℂ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ c : Fin p → ℂ, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
      ‖es b c ζ - ∑ m ∈ range p, tc b c m * ζ ^ m‖ ≤ D * ‖c‖ * ‖ζ‖ ^ p := by
  refine ⟨∑ j, ‖b j‖ ^ p * Real.exp ‖b j‖, by positivity, fun c ζ hζ => ?_⟩
  have h1 : es b c ζ - ∑ m ∈ range p, tc b c m * ζ ^ m
      = ∑ j, c j * (cexp (b j * ζ) - ∑ m ∈ range p, (b j * ζ) ^ m / (m.factorial : ℂ)) := by
    simp only [es, tc, sum_mul, mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun j _ => sum_congr rfl fun m _ => ?_
    rw [mul_pow]; ring
  rw [h1, sum_mul, sum_mul]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_mul]
  have h2 := norm_exp_sub_sum_le_norm_mul_exp (b j * ζ) p
  rw [norm_mul, mul_pow] at h2
  have h3 : ‖b j‖ * ‖ζ‖ ≤ ‖b j‖ := mul_le_of_le_one_right (norm_nonneg _) hζ
  calc _ ≤ ‖c‖ * (‖b j‖ ^ p * ‖ζ‖ ^ p * Real.exp ‖b j‖) := by
        refine mul_le_mul (norm_le_pi_norm c j) (h2.trans ?_) (norm_nonneg _) (norm_nonneg _)
        gcongr
    _ = _ := by ring

/-- **Main lemma on exponential sums.** At the scale `r` the sum behaves like the monomial `H ζ ^ k` for some `k < p`:
its size is at most `C H r ^ k`, and all divided differences of order `k` are at least `H`. -/
theorem exists_scale {b : Fin p → ℂ} (hb : Function.Injective b) (hp : 0 < p) :
    ∃ t₀ C κ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 1 ≤ C ∧ 0 < κ ∧ ∀ c : Fin p → ℂ, ∀ r : ℝ, 0 < r → r ≤ t₀ →
      ∃ k < p, ∃ H : ℝ, κ * ‖c‖ * r ^ (p - 1) ≤ H * r ^ k ∧ (∀ ζ : ℂ, ‖ζ‖ ≤ r → ‖es b c ζ‖ ≤ C * (H * r ^ k)) ∧
        ∀ s : Fin (k + 1) → ℂ, Function.Injective s → (∀ i, ‖s i‖ ≤ r) → H ≤ ‖∑ i, es b c (s i) * wt s i‖ := by
  obtain ⟨κ, hκ, hκc⟩ := exists_tc_lower hb hp
  obtain ⟨D, hD0, hD⟩ := taylor_error b
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  set N : ℝ := 16 * p * (p + 1) with hN
  have hN1 : 1 ≤ N := by nlinarith
  have hN0 : 0 < N := by linarith
  have hN4 : 4 * p ≤ N := by nlinarith
  set R₀ : ℝ := min 1 (κ / (4 * (D + 1))) with hR₀
  have hR₀0 : 0 < R₀ := lt_min one_pos (by positivity)
  refine ⟨R₀ / N, 2 * (p + 1) * N ^ p, κ / 2, by positivity,
    (div_le_self hR₀0.le hN1).trans (min_le_left _ _), ?_, by positivity, fun c r hr hrt => ?_⟩
  · have := one_le_pow₀ (n := p) hN1; nlinarith
  set R : ℝ := N * r with hR
  have hR0 : 0 < R := by positivity
  have hRR : R ≤ R₀ := by rw [hR, mul_comm]; exact (le_div_iff₀ hN0).mp hrt
  have hR1 : R ≤ 1 := hRR.trans (min_le_left _ _)
  have hRD : D * R ≤ κ / 4 := by
    have h1 : R ≤ κ / (4 * (D + 1)) := hRR.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hrR : R / N = r := by rw [hR]; field_simp
  obtain ⟨k, hkp, hk⟩ := exists_max_image (range p) (fun m => ‖tc b c m‖ * R ^ m) ⟨0, mem_range.mpr hp⟩
  rw [mem_range] at hkp
  set A : ℝ := ‖tc b c k‖ * R ^ k with hA
  have hA0 : 0 ≤ A := by positivity
  have hAlow : κ * ‖c‖ * R ^ (p - 1) ≤ A := by
    obtain ⟨m, hm, hm2⟩ := hκc c
    refine le_trans ?_ (hk m (mem_range.mpr hm))
    exact mul_le_mul hm2 (pow_le_pow_of_le_one hR0.le hR1 (by omega)) (by positivity) (norm_nonneg _)
  -- the Taylor polynomial is a good approximation on the disc of radius `R`
  have herr : ∀ ξ : ℂ, ‖ξ‖ ≤ R → ‖es b c ξ - ∑ m ∈ range p, tc b c m * ξ ^ m‖ ≤ A / 4 := fun ξ hξ => by
    refine (hD c ξ (hξ.trans hR1)).trans ?_
    have h1 : R ^ p = R ^ (p - 1) * R := by rw [← pow_succ]; congr 1; omega
    calc D * ‖c‖ * ‖ξ‖ ^ p ≤ D * ‖c‖ * R ^ p := by gcongr
      _ = (D * R) * (‖c‖ * R ^ (p - 1)) := by rw [h1]; ring
      _ ≤ κ / 4 * (‖c‖ * R ^ (p - 1)) := by gcongr
      _ = (κ * ‖c‖ * R ^ (p - 1)) / 4 := by ring
      _ ≤ A / 4 := by gcongr
  have hbig : ∀ ξ : ℂ, ‖ξ‖ ≤ R → ‖es b c ξ‖ ≤ (p + 1) * A := fun ξ hξ => by
    have h1 : ‖∑ m ∈ range p, tc b c m * ξ ^ m‖ ≤ p * A := by
      calc _ ≤ ∑ _m ∈ range p, A := norm_sum_le_of_le _ fun m hm => by
            rw [norm_mul, norm_pow]
            exact le_trans (by gcongr) (hk m hm)
        _ = p * A := by simp
    have h2 := norm_add_le (es b c ξ - ∑ m ∈ range p, tc b c m * ξ ^ m) (∑ m ∈ range p, tc b c m * ξ ^ m)
    rw [sub_add_cancel] at h2
    linarith [herr ξ hξ]
  have hRk : R ^ k = N ^ k * r ^ k := by rw [hR, mul_pow]
  have hNk1 : 1 ≤ N ^ k := one_le_pow₀ hN1
  refine ⟨k, hkp, ‖tc b c k‖ / 2, ?_, ?_, ?_⟩
  · -- lower bound for the size
    have h1 : R ^ (p - 1) = N ^ k * (N ^ (p - 1 - k) * r ^ (p - 1)) := by
      rw [← mul_assoc, ← pow_add, hR, mul_pow]; congr 2; omega
    have h2 : 1 ≤ N ^ (p - 1 - k) := one_le_pow₀ hN1
    rw [hA, h1, hRk] at hAlow
    have h3 : N ^ k * (κ * ‖c‖ * (N ^ (p - 1 - k) * r ^ (p - 1))) ≤ N ^ k * (‖tc b c k‖ * r ^ k) := by
      calc _ = _ := by ring
        _ ≤ _ := hAlow
        _ = _ := by ring
    have h4 := le_of_mul_le_mul_left h3 (by positivity)
    have h5 : κ * ‖c‖ * r ^ (p - 1) ≤ κ * ‖c‖ * (N ^ (p - 1 - k) * r ^ (p - 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_mul_of_one_le_left (by positivity) h2
    calc _ = (κ * ‖c‖ * r ^ (p - 1)) / 2 := by ring
      _ ≤ (‖tc b c k‖ * r ^ k) / 2 := div_le_div_of_nonneg_right (h5.trans h4) (by norm_num)
      _ = _ := by ring
  · intro ζ hζ
    refine (hbig ζ (hζ.trans (by rw [hR]; exact le_mul_of_one_le_left hr.le hN1))).trans ?_
    rw [hA, hRk]
    have h1 : N ^ k ≤ N ^ p := pow_le_pow_right₀ hN1 hkp.le
    calc _ = (p + 1) * (‖tc b c k‖ * r ^ k) * N ^ k := by ring
      _ ≤ (p + 1) * (‖tc b c k‖ * r ^ k) * N ^ p := by gcongr
      _ = _ := by ring
  · intro s hs hsr
    have hsR : ∀ i, ‖s i‖ ≤ R / N := fun i => by rw [hrR]; exact hsr i
    have hsR' : ∀ i, ‖s i‖ < R := fun i => by
      refine lt_of_le_of_lt (hsR i) ((div_lt_self hR0 ?_)); nlinarith
    have hne : ∀ ξ ∈ sphere (0:ℂ) R, ξ ≠ 0 := fun ξ hξ h0 => by
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hξ; exact hR0.ne hξ
    have hne' : ∀ ξ ∈ sphere (0:ℂ) R, ∀ i, ξ - s i ≠ 0 := fun ξ hξ i he => by
      have h1 := hsR' i; rw [← sub_eq_zero.mp he, mem_sphere_zero_iff_norm.mp hξ] at h1; exact lt_irrefl _ h1
    have hd : ‖∑ i, es b c (s i) * wt s i - tc b c k‖ ≤ ‖tc b c k‖ / 2 := by
      rw [divided_eq_integral (Nat.succ_pos k) hs hR0 hsR' (differentiable_es b c)]
      nth_rewrite 1 [← coeff_eq_integral (tc b c) hkp hR0]
      rw [← smul_sub, ← circleIntegral.integral_sub]
      · refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR0.le
          (C := ‖tc b c k‖ / (2 * R)) fun ξ hξ => ?_).trans (le_of_eq (by field_simp))
        have hξR : ‖ξ‖ = R := mem_sphere_zero_iff_norm.mp hξ
        have h1 : es b c ξ * ∏ i, (ξ - s i)⁻¹ - (∑ m ∈ range p, tc b c m * ξ ^ m) * (ξ ^ (k + 1))⁻¹
            = es b c ξ * (∏ i, (ξ - s i)⁻¹ - (ξ ^ (k + 1))⁻¹)
              + (es b c ξ - ∑ m ∈ range p, tc b c m * ξ ^ m) * (ξ ^ (k + 1))⁻¹ := by ring
        rw [h1]
        have h2 : ‖(ξ ^ (k + 1))⁻¹‖ = (R ^ (k + 1))⁻¹ := by rw [norm_inv, norm_pow, hξR]
        have h3 : A * (R ^ (k + 1))⁻¹ = ‖tc b c k‖ / R := by rw [hA, pow_succ]; field_simp
        calc _ ≤ (p + 1) * A * (4 * p / N * (R ^ (k + 1))⁻¹) + A / 4 * (R ^ (k + 1))⁻¹ := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_mul]
                exact mul_le_mul (hbig ξ hξR.le) (kernel_close hkp hR0 hN4 hsR hξR) (norm_nonneg _) (by positivity)
              · rw [norm_mul, h2]
                exact mul_le_mul_of_nonneg_right (herr ξ hξR.le) (by positivity)
          _ = (A * (R ^ (k + 1))⁻¹) / 2 := by rw [hN]; field_simp; ring
          _ = _ := by rw [h3]; field_simp
      · refine ContinuousOn.circleIntegrable hR0.le ((continuous_es b c).continuousOn.mul ?_)
        exact continuousOn_finsetProd _ fun i _ => (continuousOn_id.sub continuousOn_const).inv₀ fun ξ hξ => hne' ξ hξ i
      · refine ContinuousOn.circleIntegrable hR0.le (ContinuousOn.mul
          (continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_pow m)).continuousOn ?_)
        exact (continuousOn_id.pow _).inv₀ fun ξ hξ => pow_ne_zero _ (hne ξ hξ)
    have h6 := norm_sub_norm_le (tc b c k) (tc b c k - ∑ i, es b c (s i) * wt s i)
    rw [sub_sub_cancel, norm_sub_rev (tc b c k) _] at h6
    linarith

end ExpSum
