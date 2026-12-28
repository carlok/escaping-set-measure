import Solutions.SlowGrowth.Divide
import Solutions.SlowGrowth.Growth

/-! The product formula for entire functions of slow growth. -/

open Complex Set Metric Filter
open scoped Topology

namespace SlowGrowth

lemma exists_log_ball {g : ℂ → ℂ} (hg : Differentiable ℂ g) {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ w ∈ ball (0:ℂ) ρ, g w ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 ρ) ∧ L 0 = 0 ∧ ∀ w ∈ ball (0:ℂ) ρ, g w = g 0 * exp (L w) := by
  have hdg : Differentiable ℂ (deriv g) := (hg.contDiff (n := 2)).differentiable_deriv_two
  have h1 : DifferentiableOn ℂ (fun w => deriv g w / g w) (ball 0 ρ) := fun w hw =>
    ((hdg w).div (hg w) (h w hw)).differentiableWithinAt
  obtain ⟨P, hP⟩ := h1.isExactOn_ball
  have h00 : (0:ℂ) ∈ ball (0:ℂ) ρ := mem_ball_self hρ
  refine ⟨fun w => P w - P 0, fun w hw => ((hP w hw).differentiableAt.sub_const _).differentiableWithinAt, by simp,
    fun w hw => ?_⟩
  have h2 : ∀ x ∈ ball (0:ℂ) ρ, HasDerivAt (fun w => g w * exp (-(P w - P 0))) 0 x := fun x hx => by
    refine ((hg x).hasDerivAt.mul (((hP x hx).sub_const (P 0)).neg.cexp)).congr_deriv ?_
    field_simp [h x hx]; ring
  have h3 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) ρ).isPreconnected
    (fun x hx => (h2 x hx).differentiableAt.differentiableWithinAt) (fun x hx => (h2 x hx).deriv) hw h00
  simp only [sub_self, neg_zero, Complex.exp_zero, mul_one] at h3
  rw [← h3, mul_assoc, ← Complex.exp_add]; simp

lemma quot_log {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (F : Finset {z : ℂ // f z = 0}) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ z, z ∈ F ↔ ‖(z:ℂ)‖ ≤ ρ) {A : ℝ} (hA : ∀ z, ‖z‖ ≤ 4 * ρ → ‖f z‖ ≤ Real.exp A) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 ρ) ∧
      (∀ w ∈ ball (0:ℂ) ρ, f w = f 0 * (∏ z ∈ F, (1 - w / z) ^ analyticOrderNatAt f z) * exp (L w)) ∧
      ∀ w ∈ ball (0:ℂ) ρ, ‖L w‖ ≤ 2 * (A - Real.log ‖f 0‖ + 1) * ‖w‖ / (ρ - ‖w‖) := by
  obtain ⟨g, hg, he, hne⟩ := exists_div_finset hf h0 F
  have hzne : ∀ z : {z : ℂ // f z = 0}, 0 < ‖(z:ℂ)‖ := fun z => norm_pos_iff.mpr fun h => h0 (by
    have := z.2; rwa [h] at this)
  have hg0 : g 0 = f 0 := by rw [he 0]; simp
  have hgn : ∀ w ∈ ball (0:ℂ) ρ, g w ≠ 0 := fun w hw h => by
    have h1 : f w = 0 := by rw [he w, h, mul_zero]
    exact hne ⟨w, h1⟩ ((hF _).mpr (by simpa using (mem_ball_zero_iff.mp hw).le)) h
  have hgb : ∀ w ∈ closure (ball (0:ℂ) (4 * ρ)), ‖g w‖ ≤ Real.exp A := fun w hw => by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg.diffContOnCl (fun z hz => ?_) hw
    rw [frontier_ball _ (by positivity)] at hz
    have hz' : ‖z‖ = 4 * ρ := by simpa using hz
    have h1 : 1 ≤ ‖∏ y ∈ F, (1 - z / (y:ℂ)) ^ analyticOrderNatAt f y‖ := by
      rw [norm_prod]
      refine (Finset.prod_const_one (s := F)).symm.le.trans (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun y hy => ?_)
      rw [norm_pow]
      refine one_le_pow₀ ?_
      have h2 : 4 ≤ ‖z / (y:ℂ)‖ := by
        rw [norm_div, le_div_iff₀ (hzne y), hz']; linarith [(hF y).mp hy]
      have := norm_sub_norm_le (z / (y:ℂ)) 1
      rw [norm_one, norm_sub_rev] at this
      linarith
    calc ‖g z‖ ≤ ‖∏ y ∈ F, (1 - z / (y:ℂ)) ^ analyticOrderNatAt f y‖ * ‖g z‖ := le_mul_of_one_le_left (norm_nonneg _) h1
      _ = ‖f z‖ := by rw [he z, norm_mul]
      _ ≤ _ := hA z hz'.le
  obtain ⟨L, hL, hL0, hLe⟩ := exists_log_ball hg hρ hgn
  have hfp := norm_pos_iff.mpr h0
  refine ⟨L, hL, fun w hw => ?_, fun w hw => ?_⟩
  · rw [he w, hLe w hw, hg0]; ring
  · have hA0 : 0 < A - Real.log ‖f 0‖ + 1 := by
      have := Real.log_le_log hfp (hA 0 (by simp; positivity))
      rw [Real.log_exp] at this; linarith
    refine borelCaratheodory_zero hA0 hL (fun x hx => ?_) hρ hw hL0
    have h1 := hgb x (subset_closure (ball_subset_ball (by linarith) hx))
    rw [hLe x hx, hg0, norm_mul, Complex.norm_exp] at h1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hfp.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h2
    show (L x).re ≤ _
    linarith

/-- `|f z| ≤ exp (C (1 + s)^b)` for `|z| ≤ e^s`. -/
def Slow (f : ℂ → ℂ) (C : ℝ) (b : ℕ) : Prop := ∀ s : ℝ, 0 ≤ s → ∀ z : ℂ, ‖z‖ ≤ Real.exp s → ‖f z‖ ≤ Real.exp (C * (1 + s) ^ b)

variable {f : ℂ → ℂ} {C : ℝ} {b : ℕ}

lemma few_of_slow (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (hC : 1 ≤ C) (H : Slow f C b) :
    ∃ D : ℝ, 1 ≤ D ∧ Few (root (f := f)) D b := by
  refine ⟨C * 2 ^ b + |Real.log ‖f 0‖|, ?_, fun s hs J hJ => ?_⟩
  · nlinarith [one_le_pow₀ (M₀ := ℝ) (one_le_two) (n := b), abs_nonneg (Real.log ‖f 0‖)]
  have h1 := card_le hf h0 (Real.exp_pos s) (M := Real.exp (C * (1 + (s + 1)) ^ b)) (Real.one_le_exp (by positivity))
    (fun z hz => H (s + 1) (by linarith) z (by rwa [← Real.exp_add, add_comm] at hz)) J hJ
  rw [Real.log_div (Real.exp_pos _).ne' (norm_pos_iff.mpr h0).ne', Real.log_exp] at h1
  have h2 : (1 + (s + 1)) ^ b ≤ 2 ^ b * (1 + s) ^ b := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) b
  have h3 : 1 ≤ (1 + s) ^ b := one_le_pow₀ (by linarith)
  have h4 := neg_abs_le (Real.log ‖f 0‖)
  have h5 : |Real.log ‖f 0‖| ≤ |Real.log ‖f 0‖| * (1 + s) ^ b := le_mul_of_one_le_right (abs_nonneg _) h3
  nlinarith

lemma root_away (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ i : Zer f, δ ≤ ‖root i‖ := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.mp (hf.continuous.continuousAt.eventually_ne h0)
  refine ⟨ε, hε, fun i => ?_⟩
  by_contra hc
  push Not at hc
  exact h (root i) (by simpa using hc) i.1.2

/-- The error bound tends to zero. -/
lemma err_tendsto (C D x : ℝ) (b : ℕ) :
    Tendsto (fun n : ℕ => 2 * (C * (1 + ((n:ℝ) + 2)) ^ b - D + 1) * x / (Real.exp n - x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n:ℝ) + 3) ^ b * Real.exp (-(n:ℝ))) atTop (𝓝 0) := by
    have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero b).comp
      (tendsto_atTop_add_const_right atTop (3:ℝ) tendsto_natCast_atTop_atTop)).mul_const (Real.exp 3)
    rw [zero_mul] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp]
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  have h2 : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => 2 * (C * (((n:ℝ) + 3) ^ b * Real.exp (-(n:ℝ))) + (-D + 1) * Real.exp (-(n:ℝ))) * x /
      (1 - x * Real.exp (-(n:ℝ)))) atTop (𝓝 (2 * (C * 0 + (-D + 1) * 0) * x / (1 - x * 0))) :=
    ((((h1.const_mul C).add (h2.const_mul _)).const_mul 2).mul_const x).div ((h2.const_mul x).const_sub 1) (by simp)
  simp only [mul_zero, add_zero, zero_mul, sub_zero, div_one] at h3
  refine h3.congr fun n => ?_
  have h4 := Real.exp_pos (n:ℝ)
  rw [Real.exp_neg]
  have h5 : Real.exp n - x = Real.exp n * (1 - x * (Real.exp n)⁻¹) := by field_simp
  rw [h5]
  by_cases h6 : 1 - x * (Real.exp n)⁻¹ = 0
  · rw [h6]; simp
  · field_simp; ring

/-- Finite sets of zeros exhausting all of them. -/
noncomputable def lev (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (n : ℕ) : Finset {z : ℂ // f z = 0} :=
  (zeros_finite hf h0 (Real.exp n)).toFinset

lemma mem_lev (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (n : ℕ) (z) : z ∈ lev hf h0 n ↔ ‖(z:ℂ)‖ ≤ Real.exp n := by
  simp [lev]

noncomputable def levJ (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (n : ℕ) : Finset (Zer f) :=
  (lev hf h0 n).sigma fun _ => Finset.univ

lemma levJ_tendsto (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) : Tendsto (levJ hf h0) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun m n hmn => ?_) fun i => ?_
  · refine Finset.sigma_mono (fun z hz => ?_) fun _ => le_rfl
    rw [mem_lev] at hz ⊢
    exact hz.trans (Real.exp_le_exp.mpr (by exact_mod_cast hmn))
  · obtain ⟨n, hn⟩ := exists_nat_ge ‖root i‖
    refine ⟨n, Finset.mem_sigma.mpr ⟨(mem_lev hf h0 n _).mpr ?_, Finset.mem_univ _⟩⟩
    exact hn.trans (by linarith [Real.add_one_le_exp (n:ℝ)])

lemma prod_levJ (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (n : ℕ) (w : ℂ) :
    ∏ z ∈ lev hf h0 n, (1 - w / z) ^ analyticOrderNatAt f z = ∏ i ∈ levJ hf h0 n, (1 - w / root i) := by
  refine Eq.trans ?_ (Finset.prod_sigma (lev hf h0 n) (fun _ => Finset.univ)
    (fun i : (Σ z : {z : ℂ // f z = 0}, Fin (analyticOrderNatAt f z)) => 1 - w / (i.1:ℂ))).symm
  exact Finset.prod_congr rfl fun z _ => by simp

/-- Partial products converge to `f`, with a logarithm of the quotient. -/
lemma partial_log (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (hC : 1 ≤ C) (H : Slow f C b) (n : ℕ) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 (Real.exp n)) ∧
      (∀ w ∈ ball (0:ℂ) (Real.exp n), f w = f 0 * (∏ i ∈ levJ hf h0 n, (1 - w / root i)) * exp (L w)) ∧
      ∀ w ∈ ball (0:ℂ) (Real.exp n),
        ‖L w‖ ≤ 2 * (C * (1 + ((n:ℝ) + 2)) ^ b - Real.log ‖f 0‖ + 1) * ‖w‖ / (Real.exp n - ‖w‖) := by
  obtain ⟨L, h1, h2, h3⟩ := quot_log hf h0 (lev hf h0 n) (Real.exp_pos n) (mem_lev hf h0 n)
    (A := C * (1 + ((n:ℝ) + 2)) ^ b) fun z hz => H (n + 2) (by positivity) z (hz.trans (by
      rw [Real.exp_add, mul_comm]
      gcongr
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_one_gt_d9]))
  exact ⟨L, h1, fun w hw => by rw [h2 w hw, prod_levJ], h3⟩

/-- With finitely many zeros the function is a polynomial. -/
lemma poly_of_finite (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (hC : 1 ≤ C) (H : Slow f C b) (hfin : Finite (Zer f)) :
    ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z := by
  have := Fintype.ofFinite (Zer f)
  refine ⟨Polynomial.C (f 0) * ∏ i : Zer f, (1 - Polynomial.C (root i)⁻¹ * Polynomial.X), fun w => ?_⟩
  have h1 : ∀ᶠ n in atTop, levJ hf h0 n = Finset.univ := by
    filter_upwards [(levJ_tendsto hf h0).eventually_ge_atTop Finset.univ] with n hn using le_antisymm (Finset.subset_univ _) hn
  choose L hL hLe hLb using partial_log hf h0 hC H
  have h2 : ∀ᶠ n : ℕ in atTop, w ∈ ball (0:ℂ) (Real.exp n) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖w‖] with n hn
    simpa using hn.trans (by linarith [Real.add_one_le_exp (n:ℝ)])
  have h3 : Tendsto (fun n => L n w) atTop (𝓝 0) :=
    squeeze_zero_norm' (by filter_upwards [h2] with n hn using hLb n w hn) (err_tendsto C (Real.log ‖f 0‖) ‖w‖ b)
  have h4 : Tendsto (fun n => f 0 * (∏ i : Zer f, (1 - w / root i)) * exp (L n w)) atTop
      (𝓝 (f 0 * (∏ i : Zer f, (1 - w / root i)) * exp 0)) := ((Complex.continuous_exp.tendsto 0).comp h3).const_mul _
  have h5 : Tendsto (fun _ : ℕ => f w) atTop (𝓝 (f 0 * (∏ i : Zer f, (1 - w / root i)) * exp 0)) :=
    h4.congr' (by filter_upwards [h1, h2] with n hn hn2; rw [hLe n w hn2, hn])
  rw [tendsto_nhds_unique tendsto_const_nhds h5]
  simp [Polynomial.eval_prod, div_eq_inv_mul]

lemma summable_log {ι : Type} {a : ι → ℂ} (h : Summable fun i => ‖a i‖⁻¹) (z : ℂ) :
    Summable fun i => Real.log ‖1 - z / a i‖ := by
  have h1 : Summable fun i => -(z / a i) :=
    .of_norm (by simpa [div_eq_mul_inv] using h.mul_left ‖z‖)
  have h2 := Complex.hasSum_re (Complex.summable_log_one_add_of_summable h1).hasSum
  simpa [sub_eq_add_neg, Complex.log_re] using h2.summable

lemma summable_inv_sub {ι : Type} {a : ι → ℂ} (ha : ∀ i, a i ≠ 0) (h : Summable fun i => ‖a i‖⁻¹) (z : ℂ) :
    Summable fun i => (z - a i)⁻¹ := by
  have h1 : ∀ᶠ i in cofinite, ‖a i‖⁻¹ < (2 * ‖z‖ + 1)⁻¹ := h.tendsto_cofinite_zero.eventually_lt_const (by positivity)
  refine Summable.of_norm_bounded_eventually (h.mul_left 2) ?_
  filter_upwards [h1] with i hi
  have hai' := norm_pos_iff.mpr (ha i)
  have h2 : 2 * ‖z‖ + 1 < ‖a i‖ := (inv_lt_inv₀ hai' (by positivity)).mp hi
  have h3 := norm_sub_norm_le (a i) z
  rw [norm_sub_rev] at h3
  rw [norm_inv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith [norm_nonneg z]) hai']
  linarith

theorem factored (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (hC : 1 ≤ C) (H : Slow f C b)
    (hp : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) : Factored f (root (f := f)) := by
  obtain ⟨D, hD, hFew⟩ := few_of_slow hf h0 hC H
  obtain ⟨δ, hδ, hd⟩ := root_away hf h0
  have hs := summable_of_few hD hFew hδ hd
  choose L hL hLe hLb using partial_log hf h0 hC H
  have hball : ∀ x : ℝ, ∀ᶠ n : ℕ in atTop, x < Real.exp n := fun x => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop x] with n hn
    exact hn.trans (by linarith [Real.add_one_le_exp (n:ℝ)])
  have hfp := norm_pos_iff.mpr h0
  have hne1 : ∀ z, f z ≠ 0 → ∀ i : Zer f, 1 - z / root i ≠ 0 := fun z hz i h => hz (by
    rw [sub_eq_zero, eq_div_iff (root_ne h0 i), one_mul] at h
    rw [← h]; exact i.1.2)
  refine ⟨hf, h0, root_ne h0, fun i => i.1.2, not_finite_iff_infinite.mp fun h => hp (poly_of_finite hf h0 hC H h), hs,
    fun z hz => ?_, fun z hz => ?_, ⟨D, b, hD, hFew⟩⟩
  · have h1 : Tendsto (fun n => L n z) atTop (𝓝 0) :=
      squeeze_zero_norm' (by filter_upwards [hball ‖z‖] with n hn using hLb n z (by simpa using hn))
        (err_tendsto C (Real.log ‖f 0‖) ‖z‖ b)
    have h2 : Tendsto (fun n => Real.log ‖f z‖ - Real.log ‖f 0‖ - (L n z).re) atTop
        (𝓝 (Real.log ‖f z‖ - Real.log ‖f 0‖ - 0)) :=
      ((Complex.continuous_re.tendsto 0).comp h1).const_sub _
    rw [sub_zero] at h2
    have h3 := (summable_log hs z).hasSum.comp (levJ_tendsto hf h0)
    have h4 := tendsto_nhds_unique h3 (h2.congr' (by
      filter_upwards [hball ‖z‖] with n hn
      have h5 := hLe n z (by simpa using hn)
      have h6 : ∏ i ∈ levJ hf h0 n, (1 - z / root i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hne1 z hz i
      simp only [Function.comp]
      rw [← Real.log_prod fun i _ => norm_ne_zero_iff.mpr (hne1 z hz i), ← norm_prod, h5, norm_mul, norm_mul,
        Real.log_mul (mul_ne_zero hfp.ne' (norm_ne_zero_iff.mpr h6)) (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)),
        Real.log_mul hfp.ne' (norm_ne_zero_iff.mpr h6), Complex.norm_exp, Real.log_exp]
      ring))
    rw [← h4]; exact (summable_log hs z).hasSum
  · have h1 : Tendsto (fun n => deriv (L n) z) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (err_tendsto C (Real.log ‖f 0‖) (‖z‖ + 1) b)
      filter_upwards [hball (‖z‖ + 1)] with n hn
      have hsub : closedBall z 1 ⊆ ball 0 (Real.exp n) := fun w hw => by
        have h2 := norm_sub_norm_le w z
        have h3 : ‖w - z‖ ≤ 1 := by simpa [dist_eq_norm] using hw
        simpa using (by linarith : ‖w‖ < Real.exp n)
      have h4 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1) (F := ℂ) (f := L n)
        (C := 2 * (C * (1 + ((n:ℝ) + 2)) ^ b - Real.log ‖f 0‖ + 1) * (‖z‖ + 1) / (Real.exp n - (‖z‖ + 1))) one_pos
        ((hL n).mono (by rw [closure_ball z one_ne_zero]; exact hsub)).diffContOnCl fun w hw => by
          have h2 := norm_sub_norm_le w z
          have h3 : ‖w - z‖ = 1 := by simpa [dist_eq_norm] using hw
          have h5 : 0 ≤ C * (1 + ((n:ℝ) + 2)) ^ b - Real.log ‖f 0‖ + 1 := by
            have h6 := Real.log_le_log hfp (H (n + 2) (by positivity) 0 (by simp; positivity))
            rw [Real.log_exp] at h6; linarith
          refine (hLb n w (hsub (sphere_subset_closedBall hw))).trans ?_
          gcongr <;> linarith
      simpa using h4
    have h2 := ((h1.const_sub (deriv f z / f z)))
    rw [sub_zero] at h2
    have h3 := (summable_inv_sub (root_ne h0) hs z).hasSum.comp (levJ_tendsto hf h0)
    have h4 := tendsto_nhds_unique h3 (h2.congr' (by
      filter_upwards [hball ‖z‖] with n hn
      have hz1 : z ∈ ball (0:ℂ) (Real.exp n) := by simpa using hn
      have h6 : ∏ i ∈ levJ hf h0 n, (1 - z / root i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hne1 z hz i
      have h7 : f =ᶠ[𝓝 z] fun w => f 0 * (∏ i ∈ levJ hf h0 n, (1 - w / root i)) * exp (L n w) := by
        filter_upwards [isOpen_ball.mem_nhds hz1] with w hw using hLe n w hw
      have hLd : DifferentiableAt ℂ (L n) z := (hL n).differentiableAt (isOpen_ball.mem_nhds hz1)
      have h8 : logDeriv f z = ∑ i ∈ levJ hf h0 n, (z - root i)⁻¹ + deriv (L n) z := by
        rw [logDeriv_apply, h7.deriv_eq, h7.eq_of_nhds, ← logDeriv_apply,
          logDeriv_fun_mul (f := fun w => f 0 * (∏ i ∈ levJ hf h0 n, (1 - w / root i))) (g := fun w => exp (L n w)) z
            (mul_ne_zero h0 h6) (Complex.exp_ne_zero _) (by fun_prop) hLd.cexp,
          logDeriv_const_mul _ _ h0, logDeriv_fun_prod (fun i _ => hne1 z hz i) (fun i _ => by fun_prop)]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have h9 : deriv (fun w => 1 - w / root i) z = -(root i)⁻¹ := by
            rw [deriv_const_sub, deriv_div_const]; simp [div_eq_mul_inv]
          have h10 := root_ne h0 i
          have h11 := hne1 z hz i
          have h12 : z - root i ≠ 0 := fun h => h11 (by rw [sub_eq_zero.mp h, div_self h10, sub_self])
          rw [logDeriv_apply, h9]
          rw [show 1 - z / root i = -(z - root i) / root i by field_simp; ring]
          field_simp
        · rw [logDeriv_apply, deriv_cexp hLd]; field_simp
      rw [← logDeriv_apply, h8]; simp [Function.comp]))
    rw [← h4]; exact (summable_inv_sub (root_ne h0) hs z).hasSum

end SlowGrowth
