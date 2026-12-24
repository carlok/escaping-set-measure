import Mathlib
import Solutions.ExpSum.Pullback

/-! Escaping sets of exponential sums with small derivative only near the null sector.

Let `f = Σ c_j e^{b_j z}` with `Re b_j ≥ β > 0` and `Λ(w) = max_j |c_j e^{b_j w}|`. If at every point `w`
where `Λ(w)` is large and `|f'(w)| < m Λ(w)` the image `f(w)` has bounded `Λ`, then the escaping set
of `f` is a null set (`escaping_null_of_small_deriv`). This is the version of Theorem D of the notes
that needs no Koebe theorem: along an orbit that stays where `|f| ≥ R`, the derivative is at least
`m Λ ≥ 8`, so `f` is injective with bounded distortion on discs of a fixed radius, and the pulled-back
discs `W n` (`chain`) have area comparable to their enclosing discs. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace ExpSum

variable {q : ℕ}

/-- Near `w` the derivative of an exponential sum moves by at most `2 bs² Λ(w) |u - w|`. -/
lemma deriv_es_sub_le (b c : Fin q → ℂ) {w u : ℂ} (hu : bs b * ‖u - w‖ ≤ 1) :
    ‖deriv (es b c) u - deriv (es b c) w‖ ≤ 2 * bs b ^ 2 * ‖tr b c w‖ * ‖u - w‖ := by
  rw [deriv_es]
  have h1 : es b (fun j => b j * c j) u - es b (fun j => b j * c j) w =
      ∑ j, b j * tr b c w j * (cexp (b j * (u - w)) - 1) := by
    unfold es tr
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : cexp (b j * u) = cexp (b j * w) * cexp (b j * (u - w)) := by
      rw [← Complex.exp_add]; ring_nf
    rw [e]; ring
  rw [h1]
  calc ‖∑ j, b j * tr b c w j * (cexp (b j * (u - w)) - 1)‖
      ≤ ∑ j, ‖b j‖ * ‖tr b c w‖ * (2 * (bs b * ‖u - w‖)) := by
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_mul, norm_mul]
        have h2 : ‖b j * (u - w)‖ ≤ bs b * ‖u - w‖ := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_le_bs b j) (norm_nonneg _)
        gcongr
        · exact norm_le_pi_norm (tr b c w) j
        · exact (norm_exp_sub_one_le (h2.trans hu)).trans (by linarith)
    _ = 2 * bs b ^ 2 * ‖tr b c w‖ * ‖u - w‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ j, ‖b j‖) = bs b from rfl]; ring

/-- Linear approximation on a disc, from a bound for the change of the derivative. -/
lemma lin_approx {g : ℂ → ℂ} (hg : Differentiable ℂ g) {w : ℂ} {s C : ℝ}
    (h : ∀ u ∈ closedBall w s, ‖deriv g u - deriv g w‖ ≤ C) {u : ℂ} (hu : u ∈ closedBall w s) :
    ‖g u - g w - deriv g w * (u - w)‖ ≤ C * ‖u - w‖ := by
  have hw : w ∈ closedBall w s := mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hu))
  have h1 := (convex_closedBall w s).norm_image_sub_le_of_norm_deriv_le
    (f := fun ζ => g ζ - deriv g w * ζ) (C := C)
    (fun ζ _ => by fun_prop) (fun ζ hζ => by
      have : deriv (fun ζ => g ζ - deriv g w * ζ) ζ = deriv g ζ - deriv g w := by
        rw [deriv_fun_sub (hg ζ) (by fun_prop), deriv_const_mul _ differentiableAt_fun_id]; simp
      rw [this]; exact h ζ hζ) hw hu
  have e : g u - g w - deriv g w * (u - w) = (g u - deriv g w * u) - (g w - deriv g w * w) := by ring
  rw [e]; exact h1

/-- The local picture at a point where the derivative is large. -/
structure Good (g : ℂ → ℂ) (r : ℝ) (w : ℂ) : Prop where
  big : 8 ≤ ‖deriv g w‖
  dev : ∀ s, s ≤ r → ∀ u ∈ closedBall w s, ‖deriv g u - deriv g w‖ ≤ s / (2 * r) * ‖deriv g w‖
  inj : InjOn g (closedBall w r)
  surj : closedBall (g w) r ⊆ g '' closedBall w r

lemma Good.lower {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r : ℝ} {w : ℂ} (h : Good g r w) {s : ℝ} (hs : s ≤ r)
    {u : ℂ} (hu : u ∈ closedBall w s) :
    (1 - s / (2 * r)) * ‖deriv g w‖ * ‖u - w‖ ≤ ‖g u - g w‖ := by
  have h1 := lin_approx hg (h.dev s hs) hu
  have h2 : ‖deriv g w * (u - w)‖ ≤ ‖g u - g w‖ + ‖g u - g w - deriv g w * (u - w)‖ := by
    have := norm_sub_le (g u - g w) (g u - g w - deriv g w * (u - w))
    rwa [sub_sub_cancel] at this
  rw [norm_mul] at h2
  nlinarith

lemma Good.vol_image {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r : ℝ} (hr : 0 < r) {w : ℂ} (h : Good g r w)
    {s : ℝ} (hs : s ≤ r) {Y : Set ℂ} (hY : MeasurableSet Y) (hYs : Y ⊆ closedBall w s) :
    ENNReal.ofReal (((1 - s / (2 * r)) * ‖deriv g w‖) ^ 2) * volume Y ≤ volume (g '' Y) ∧
      volume (g '' Y) ≤ ENNReal.ofReal (((1 + s / (2 * r)) * ‖deriv g w‖) ^ 2) * volume Y := by
  have hYr : Y ⊆ closedBall w r := hYs.trans (closedBall_subset_closedBall hs)
  rw [← lint_eq_image hg hY (h.inj.mono hYr)]
  have hmeas : Measurable fun ζ => ENNReal.ofReal (‖deriv g ζ‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((continuous_deriv_of_entire hg).norm.pow 2).measurable
  have hε : s / (2 * r) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  constructor
  · rw [← setLIntegral_const]
    refine setLIntegral_mono hmeas fun u hu => ENNReal.ofReal_le_ofReal ?_
    have h1 := h.dev s hs u (hYs hu)
    have h2 : (1 - s / (2 * r)) * ‖deriv g w‖ ≤ ‖deriv g u‖ := by
      have := norm_sub_norm_le (deriv g w) (deriv g u)
      rw [norm_sub_rev] at h1
      nlinarith
    have h3 : 0 ≤ (1 - s / (2 * r)) * ‖deriv g w‖ := mul_nonneg (by linarith) (norm_nonneg _)
    exact pow_le_pow_left₀ h3 h2 2
  · rw [← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun u hu => ENNReal.ofReal_le_ofReal ?_
    have h1 := h.dev s hs u (hYs hu)
    have h2 : ‖deriv g u‖ ≤ (1 + s / (2 * r)) * ‖deriv g w‖ := by
      have := norm_sub_norm_le (deriv g u) (deriv g w)
      nlinarith
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2

/-- The points whose first `n` iterates stay within `r` of those of `z`. -/
def W (g : ℂ → ℂ) (r : ℝ) (z : ℂ) (n : ℕ) : Set ℂ := {u | ∀ i ≤ n, ‖g^[i] u - g^[i] z‖ ≤ r}

lemma W_zero (g : ℂ → ℂ) (r : ℝ) (z : ℂ) : W g r z 0 = closedBall z r := by
  ext u; simp [W, mem_closedBall, dist_eq_norm]

lemma W_succ (g : ℂ → ℂ) (r : ℝ) (z : ℂ) (n : ℕ) :
    W g r z (n + 1) = closedBall z r ∩ g ⁻¹' W g r (g z) n := by
  ext u
  simp only [W, mem_ofPred_eq, mem_inter_iff, mem_closedBall, dist_eq_norm, mem_preimage]
  constructor
  · intro h
    refine ⟨by simpa using h 0 (Nat.zero_le _), fun i hi => ?_⟩
    have := h (i + 1) (by omega)
    rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at this
  · rintro ⟨h0, h⟩ i hi
    rcases i with _ | i
    · simpa using h0
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact h i (by omega)

lemma isClosed_W {g : ℂ → ℂ} (hg : Continuous g) (r : ℝ) (z : ℂ) (n : ℕ) : IsClosed (W g r z n) := by
  have : W g r z n = ⋂ i ∈ Finset.range (n + 1), {u | ‖g^[i] u - g^[i] z‖ ≤ r} := by
    ext u; simp [W]
  rw [this]
  exact isClosed_biInter fun i _ => isClosed_le ((hg.iterate i).sub continuous_const).norm continuous_const

lemma image_W {g : ℂ → ℂ} {r : ℝ} {z : ℂ} (h : Good g r z) (n : ℕ) :
    g '' W g r z (n + 1) = W g r (g z) n := by
  rw [W_succ]
  refine Subset.antisymm (fun v ⟨u, hu, huv⟩ => huv ▸ hu.2) fun v hv => ?_
  have hv0 : v ∈ closedBall (g z) r := by
    have := hv 0 (Nat.zero_le _); simpa [mem_closedBall, dist_eq_norm] using this
  obtain ⟨u, hu, rfl⟩ := h.surj hv0
  exact ⟨u, ⟨hu, hv⟩, rfl⟩

/-- The exponent in the distortion bound after `n` steps. -/
noncomputable def S (n : ℕ) : ℝ := 4 / 3 * (1 - (1 / 4 : ℝ) ^ n)

lemma S_zero : S 0 = 0 := by simp [S]

lemma S_succ (n : ℕ) : S (n + 1) = S n + 8 * ((1 / 4 : ℝ) ^ (n + 1) / 2) := by
  unfold S; rw [pow_succ]; ring

lemma S_le (n : ℕ) : S n ≤ 4 / 3 := by
  unfold S; have : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
  linarith

lemma ratio_le_exp {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    (1 + ε) ^ 2 ≤ Real.exp (8 * ε) * (1 - ε) ^ 2 := by
  have h2 : 1 + ε ≤ (1 + 4 * ε) * (1 - ε) := by nlinarith
  have h3 : 1 + 4 * ε ≤ Real.exp (4 * ε) := by have := Real.add_one_le_exp (4 * ε); linarith
  have h4 : 1 + ε ≤ Real.exp (4 * ε) * (1 - ε) := h2.trans (mul_le_mul_of_nonneg_right h3 (by linarith))
  calc (1 + ε) ^ 2 ≤ (Real.exp (4 * ε) * (1 - ε)) ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
    _ = Real.exp (8 * ε) * (1 - ε) ^ 2 := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf

/-- Pulling back along an orbit of good points: the pulled-back sets are comparable to discs,
and they carry the density of `E` back with bounded distortion. -/
theorem chain {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r : ℝ} (hr : 0 < r) {E : Set ℂ} (hE : MeasurableSet E)
    (hgood : ∀ w ∈ E, g w ∈ E ∧ Good g r w) (n : ℕ) :
    ∀ z ∈ E, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ (1 / 4) ^ n * r ∧ W g r z n ⊆ closedBall z ρ ∧
      (volume (closedBall z ρ)).toReal ≤ Real.exp (S n) * (volume (W g r z n)).toReal ∧
      (volume (E ∩ W g r z n)).toReal * (volume (closedBall (g^[n] z) r)).toReal ≤
        Real.exp (S n) * (volume (W g r z n)).toReal * (volume (E ∩ closedBall (g^[n] z) r)).toReal := by
  induction n with
  | zero =>
    intro z _
    refine ⟨r, hr, by simp, (W_zero g r z).subset, ?_, ?_⟩
    · simp [W_zero, S_zero]
    · simp only [W_zero, S_zero, Real.exp_zero, one_mul, Function.iterate_zero_apply]
      exact (mul_comm _ _).le
  | succ n ih =>
    intro z hz
    obtain ⟨hgz, hG⟩ := hgood z hz
    obtain ⟨ρ', hρ'0, hρ'le, hWsub, hvol, hdens⟩ := ih (g z) hgz
    set s : ℝ := (1 / 4) ^ (n + 1) * r with hs
    set ε : ℝ := (1 / 4 : ℝ) ^ (n + 1) / 2 with hε
    have hsε : s / (2 * r) = ε := by
      rw [hs, hε, div_eq_div_iff (by positivity) (by norm_num)]; ring
    have hpow : (1 / 4 : ℝ) ^ (n + 1) ≤ 1 / 4 := by
      rw [pow_succ]; have : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hε0 : 0 ≤ ε := by positivity
    have hε1 : ε ≤ 1 / 8 := by rw [hε]; linarith
    have hsr : s ≤ r := by rw [hs]; nlinarith
    have hWm : MeasurableSet (W g r z (n + 1)) := (isClosed_W hg.continuous r z (n + 1)).measurableSet
    have himg := image_W hG n
    have hr2 : r / (2 * r) = 1 / 2 := by rw [div_eq_iff (by positivity)]; ring
    -- crude contraction
    have hcrude : ∀ u ∈ W g r z (n + 1), ‖u - z‖ ≤ ρ' / 4 := fun u hu => by
      rw [W_succ] at hu
      have h1 := hG.lower hg le_rfl hu.1
      have h2 : ‖g u - g z‖ ≤ ρ' := by
        have := hWsub hu.2; rwa [mem_closedBall, dist_eq_norm] at this
      rw [hr2] at h1
      nlinarith [norm_nonneg (u - z), hG.big]
    have hus : ∀ u ∈ W g r z (n + 1), u ∈ closedBall z s := fun u hu => by
      rw [mem_closedBall, dist_eq_norm]
      refine (hcrude u hu).trans ?_
      rw [hs, pow_succ]; nlinarith
    obtain ⟨_, hup⟩ := hG.vol_image hg hr hsr hWm hus
    obtain ⟨hlowE, _⟩ := hG.vol_image hg hr hsr (hE.inter hWm) (inter_subset_right.trans hus)
    rw [hsε, himg] at hup
    rw [hsε] at hlowE
    set A := ‖deriv g z‖ with hA
    have hA8 : 8 ≤ A := hG.big
    -- refined contraction
    have hden : 0 < (1 - ε) * A := by nlinarith
    set ρ : ℝ := ρ' / ((1 - ε) * A) with hρ
    have hρ0 : 0 < ρ := div_pos hρ'0 hden
    have hWρ : W g r z (n + 1) ⊆ closedBall z ρ := fun u hu => by
      have h1 := hG.lower hg hsr (hus u hu)
      rw [hsε, ← hA] at h1
      have h2 : ‖g u - g z‖ ≤ ρ' := by
        rw [W_succ] at hu
        have := hWsub hu.2; rwa [mem_closedBall, dist_eq_norm] at this
      rw [mem_closedBall, dist_eq_norm, hρ, le_div_iff₀ hden]
      linarith
    have hρle : ρ ≤ (1 / 4) ^ (n + 1) * r := by
      rw [hρ, div_le_iff₀ hden, pow_succ]
      have h4 : 4 ≤ (1 - ε) * A := by nlinarith
      have h5 : 0 ≤ (1 / 4 : ℝ) ^ n * r := by positivity
      nlinarith
    -- real-valued area bounds
    have hupR : (volume (W g r (g z) n)).toReal ≤ ((1 + ε) * A) ^ 2 * (volume (W g r z (n + 1))).toReal := by
      have hne : volume (W g r z (n + 1)) ≠ ∞ :=
        ((measure_mono fun u hu => hus u hu).trans_lt measure_closedBall_lt_top).ne
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) hup
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h
    have hlowER : ((1 - ε) * A) ^ 2 * (volume (E ∩ W g r z (n + 1))).toReal ≤
        (volume (g '' (E ∩ W g r z (n + 1)))).toReal := by
      have hne : volume (g '' (E ∩ W g r z (n + 1))) ≠ ∞ :=
        ((measure_mono ((image_mono inter_subset_right).trans (himg.subset.trans hWsub))).trans_lt
          measure_closedBall_lt_top).ne
      have h := ENNReal.toReal_mono hne hlowE
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h
    have hEimg : (volume (g '' (E ∩ W g r z (n + 1)))).toReal ≤ (volume (E ∩ W g r (g z) n)).toReal := by
      refine ENNReal.toReal_mono ?_ (measure_mono ?_)
      · exact ((measure_mono (inter_subset_right.trans hWsub)).trans_lt measure_closedBall_lt_top).ne
      · rintro _ ⟨u, hu, rfl⟩
        refine ⟨(hgood u hu.1).1, ?_⟩
        rw [← himg]; exact mem_image_of_mem g hu.2
    have hball : (volume (closedBall z ρ)).toReal * ((1 - ε) * A) ^ 2 =
        (volume (closedBall (g z) ρ')).toReal := by
      rw [vol_closedBall z hρ0.le, vol_closedBall (g z) hρ'0.le, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity), hρ]
      have : (1 - ε) ≠ 0 := by linarith
      field_simp
    have hfac := ratio_le_exp hε0 (by linarith : ε ≤ 1 / 2)
    have hexp : Real.exp (S (n + 1)) = Real.exp (S n) * Real.exp (8 * ε) := by
      rw [S_succ, Real.exp_add, hε]
    have hD2 : 0 < ((1 - ε) * A) ^ 2 := by positivity
    refine ⟨ρ, hρ0, hρle, hWρ, ?_, ?_⟩
    · refine le_of_mul_le_mul_right ?_ hD2
      rw [hball]
      calc (volume (closedBall (g z) ρ')).toReal ≤ Real.exp (S n) * (volume (W g r (g z) n)).toReal := hvol
        _ ≤ Real.exp (S n) * (((1 + ε) * A) ^ 2 * (volume (W g r z (n + 1))).toReal) := by gcongr
        _ = Real.exp (S n) * ((1 + ε) ^ 2 * A ^ 2 * (volume (W g r z (n + 1))).toReal) := by ring
        _ ≤ Real.exp (S n) * (Real.exp (8 * ε) * (1 - ε) ^ 2 * A ^ 2 * (volume (W g r z (n + 1))).toReal) := by
          gcongr
        _ = Real.exp (S (n + 1)) * (volume (W g r z (n + 1))).toReal * ((1 - ε) * A) ^ 2 := by
          rw [hexp]; ring
    · rw [Function.iterate_succ_apply]
      set K := (volume (closedBall (g^[n] (g z)) r)).toReal
      set L := (volume (E ∩ closedBall (g^[n] (g z)) r)).toReal
      have hK : 0 ≤ K := ENNReal.toReal_nonneg
      have hL : 0 ≤ L := ENNReal.toReal_nonneg
      refine le_of_mul_le_mul_right ?_ hD2
      calc (volume (E ∩ W g r z (n + 1))).toReal * K * ((1 - ε) * A) ^ 2
          = ((1 - ε) * A) ^ 2 * (volume (E ∩ W g r z (n + 1))).toReal * K := by ring
        _ ≤ (volume (E ∩ W g r (g z) n)).toReal * K := by gcongr; exact hlowER.trans hEimg
        _ ≤ Real.exp (S n) * (volume (W g r (g z) n)).toReal * L := hdens
        _ ≤ Real.exp (S n) * (((1 + ε) * A) ^ 2 * (volume (W g r z (n + 1))).toReal) * L := by gcongr
        _ = Real.exp (S n) * ((1 + ε) ^ 2 * A ^ 2 * (volume (W g r z (n + 1))).toReal * L) := by ring
        _ ≤ Real.exp (S n) * (Real.exp (8 * ε) * (1 - ε) ^ 2 * A ^ 2 * (volume (W g r z (n + 1))).toReal * L) := by
          gcongr
        _ = Real.exp (S (n + 1)) * (volume (W g r z (n + 1))).toReal * L * ((1 - ε) * A) ^ 2 := by
          rw [hexp]; ring

/-- A point of `E` all of whose orbit points are good, and near whose orbit `E` is thin infinitely often,
is not a Lebesgue density point of `E`. -/
theorem not_density_point {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r : ℝ} (hr : 0 < r) {E : Set ℂ}
    (hE : MeasurableSet E) (hgood : ∀ w ∈ E, g w ∈ E ∧ Good g r w) {w : ℂ} (hw : w ∈ E)
    (hsmall : ∀ N : ℕ, ∃ n ≥ N,
      (volume (E ∩ closedBall (g^[n] w) r)).toReal ≤ Real.pi * r ^ 2 / (2 * Real.exp (4 / 3))) :
    ¬ Tendsto (fun t => volume (E ∩ closedBall w t) / volume (closedBall w t)) (𝓝[>] 0) (𝓝 1) := by
  intro hdens
  set e : ℝ := Real.exp (4 / 3) with he
  have he1 : 1 ≤ e := Real.one_le_exp (by norm_num)
  set θ : ℝ := 1 - 1 / (2 * e) with hθ
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg, div_le_one (by positivity)]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; have : 0 < 1 / (2 * e) := by positivity
                         linarith
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), ENNReal.ofReal θ < volume (E ∩ closedBall w t) / volume (closedBall w t) :=
    hdens.eventually_const_lt (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hθ1)
  obtain ⟨r₀, hr₀, h3⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h2
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hr₀ hr) (by norm_num : (1 / 4 : ℝ) < 1)
  obtain ⟨n, hnN, hn⟩ := hsmall N
  obtain ⟨ρ, hρ0, hρle, hWρ, hvol, hdensn⟩ := chain hg hr hE hgood n w hw
  have hρr₀ : ρ ≤ r₀ := by
    have h4 : (1 / 4 : ℝ) ^ n ≤ (1 / 4) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hnN
    have h5 : (1 / 4 : ℝ) ^ N * r < r₀ := by rwa [lt_div_iff₀ hr] at hN
    nlinarith
  have h6 := h3 ⟨hρ0, hρr₀⟩
  simp only [mem_ofPred_eq] at h6
  -- the density at scale `ρ` is large
  have hcB : volume (closedBall w ρ) ≠ ∞ := measure_closedBall_lt_top.ne
  have fin : ∀ {A : Set ℂ}, A ⊆ closedBall w ρ → volume A ≠ ∞ := fun h =>
    ((measure_mono h).trans_lt measure_closedBall_lt_top).ne
  have hcB0 : volume (closedBall w ρ) ≠ 0 := (measure_closedBall_pos volume w hρ0).ne'
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hcB0) (Or.inl hcB)] at h6
  have h7 := ENNReal.toReal_strict_mono (fin inter_subset_right) h6
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ0] at h7
  -- but it is small
  set Vc := (volume (closedBall w ρ)).toReal
  set V := (volume (W g r w n)).toReal
  set X := (volume (E ∩ W g r w n)).toReal
  set Y := (volume (E ∩ closedBall w ρ)).toReal
  set K := (volume (closedBall (g^[n] w) r)).toReal
  set L := (volume (E ∩ closedBall (g^[n] w) r)).toReal
  have hWm : MeasurableSet (W g r w n) := (isClosed_W hg.continuous r w n).measurableSet
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hK : K = Real.pi * r ^ 2 := by
    rw [show K = (volume (closedBall (g^[n] w) r)).toReal from rfl, vol_closedBall _ hr.le, ENNReal.toReal_ofReal (by positivity)]
  have hK0 : 0 < K := by rw [hK]; positivity
  have hSe : Real.exp (S n) ≤ e := Real.exp_le_exp.mpr (S_le n)
  have hVc : Vc ≤ e * V := hvol.trans (mul_le_mul_of_nonneg_right hSe hV0)
  have hXV : X ≤ V / 2 := by
    have h8 : X * K ≤ e * V * L :=
      hdensn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSe hV0) hL0)
    have h9 : e * V * L ≤ e * V * (K / (2 * e)) := by
      rw [hK]; exact mul_le_mul_of_nonneg_left hn (by positivity)
    have h10 : e * V * (K / (2 * e)) = V / 2 * K := by field_simp
    have h11 : X * K ≤ V / 2 * K := by linarith
    exact le_of_mul_le_mul_right h11 hK0
  have hY : Y ≤ Vc - V + X := by
    have hsplit : volume (closedBall w ρ \ W g r w n) + volume (W g r w n) = volume (closedBall w ρ) := by
      have := measure_sdiff_add_inter (μ := volume) (closedBall w ρ) hWm
      rwa [inter_eq_right.mpr hWρ] at this
    have hdiff : (volume (closedBall w ρ \ W g r w n)).toReal = Vc - V := by
      have h12 := congrArg ENNReal.toReal hsplit
      rw [ENNReal.toReal_add (fin sdiff_subset) (fin hWρ)] at h12
      linarith
    have h13 : E ∩ closedBall w ρ ⊆ (closedBall w ρ \ W g r w n) ∪ (E ∩ W g r w n) := fun u ⟨huE, hu⟩ => by
      by_cases huW : u ∈ W g r w n
      · exact Or.inr ⟨huE, huW⟩
      · exact Or.inl ⟨hu, huW⟩
    have h14 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin sdiff_subset, fin (inter_subset_right.trans hWρ)⟩)
      ((measure_mono (μ := volume) h13).trans (measure_union_le (μ := volume) _ _))
    rw [ENNReal.toReal_add (fin sdiff_subset) (fin (inter_subset_right.trans hWρ)), hdiff] at h14
    exact h14
  have h15 : Y ≤ θ * Vc := by
    have h16 : Vc / (2 * e) ≤ V / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h17 : θ * Vc = Vc - Vc / (2 * e) := by rw [hθ]; ring
    linarith
  linarith

/-- At a point where the derivative is large compared with `Λ`, an exponential sum is good. -/
lemma good_es (b c : Fin q → ℂ) {m r : ℝ} (_hm : 0 < m) (hr : 0 < r) (hr1 : r ≤ 1 / (bs b + 1))
    (hr2 : r ≤ m / (2 * (2 * bs b ^ 2 + 1))) {w : ℂ} (hw : m * ‖tr b c w‖ ≤ ‖deriv (es b c) w‖)
    (h8 : 8 ≤ ‖deriv (es b c) w‖) : Good (es b c) r w := by
  have hfd : Differentiable ℂ (es b c) := differentiable_es b c
  have hbs := bs_nonneg b
  have hK₂0 : 0 < 2 * bs b ^ 2 + 1 := by positivity
  have hdev : ∀ s, s ≤ r → ∀ u ∈ closedBall w s,
      ‖deriv (es b c) u - deriv (es b c) w‖ ≤ s / (2 * r) * ‖deriv (es b c) w‖ := fun s hs u hu => by
    rw [mem_closedBall, dist_eq_norm] at hu
    have hs0 : 0 ≤ s := (norm_nonneg _).trans hu
    have h1 : bs b * ‖u - w‖ ≤ 1 := by
      have : ‖u - w‖ ≤ 1 / (bs b + 1) := hu.trans (hs.trans hr1)
      calc bs b * ‖u - w‖ ≤ bs b * (1 / (bs b + 1)) := by gcongr
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
    have h2 := deriv_es_sub_le b c h1
    have hΛ0 : 0 ≤ ‖tr b c w‖ := norm_nonneg _
    have h3 : 2 * bs b ^ 2 * ‖tr b c w‖ * ‖u - w‖ ≤ (2 * bs b ^ 2 + 1) * ‖tr b c w‖ * s := by
      gcongr; linarith
    have h5 : 2 * r * (2 * bs b ^ 2 + 1) ≤ m := by
      have := (le_div_iff₀ (by positivity : (0:ℝ) < 2 * (2 * bs b ^ 2 + 1))).mp hr2; linarith
    have h4 : (2 * bs b ^ 2 + 1) * ‖tr b c w‖ * s ≤ s / (2 * r) * ‖deriv (es b c) w‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc (2 * bs b ^ 2 + 1) * ‖tr b c w‖ * s * (2 * r)
          = (2 * r * (2 * bs b ^ 2 + 1)) * (‖tr b c w‖ * s) := by ring
        _ ≤ m * (‖tr b c w‖ * s) := by gcongr
        _ = s * (m * ‖tr b c w‖) := by ring
        _ ≤ s * ‖deriv (es b c) w‖ := by gcongr
    exact h2.trans (h3.trans h4)
  have ha0 : deriv (es b c) w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hhalf : r / (2 * r) * ‖deriv (es b c) w‖ = ‖deriv (es b c) w‖ / 2 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]; ring
  have hinj : InjOn (es b c) (closedBall w r) :=
    injOn_of_deriv_close hfd (convex_closedBall w r) ha0 fun ζ hζ => by
      have := hdev r le_rfl ζ hζ; rwa [hhalf] at this
  have hsphere : ∀ z ∈ sphere w r, ‖deriv (es b c) w‖ * r / 2 ≤ ‖es b c z - es b c w‖ := fun z hz => by
    have h1 := lin_approx hfd (hdev r le_rfl) (sphere_subset_closedBall hz)
    rw [mem_sphere, dist_eq_norm] at hz
    have h2 : ‖deriv (es b c) w * (z - w)‖ ≤
        ‖es b c z - es b c w‖ + ‖es b c z - es b c w - deriv (es b c) w * (z - w)‖ := by
      have := norm_sub_le (es b c z - es b c w) (es b c z - es b c w - deriv (es b c) w * (z - w))
      rwa [sub_sub_cancel] at this
    rw [norm_mul, hz] at h2
    rw [hz, hhalf] at h1
    linarith
  have hfreq : ∃ᶠ z in 𝓝 w, es b c z ≠ es b c w := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
    have ht0 : 0 < min (δ / 2) r := lt_min (by positivity) hr
    have ht : ‖((min (δ / 2) r : ℝ) : ℂ)‖ = min (δ / 2) r := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
    refine ⟨w + (min (δ / 2) r : ℝ), hδU ?_, fun h => ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ht]
      exact (min_le_left _ _).trans_lt (by linarith)
    · have hmem : w + ((min (δ / 2) r : ℝ) : ℂ) ∈ closedBall w r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, ht]; exact min_le_right _ _
      have := hinj hmem (mem_closedBall_self hr.le) h
      have h0 : ((min (δ / 2) r : ℝ) : ℂ) = 0 := by linear_combination this
      rw [h0, norm_zero] at ht
      linarith
  have hball := (hfd.diffContOnCl (s := ball w r)).ball_subset_image_closedBall hr hsphere hfreq
  refine ⟨h8, hdev, hinj, fun y hy => hball ?_⟩
  rw [mem_closedBall] at hy
  rw [mem_ball]
  have : r < ‖deriv (es b c) w‖ * r / 2 / 2 := by nlinarith
  linarith

/-- **Theorem D**, normalised and without Koebe's theorem. Let `f` be an exponential sum with
`Re b_j ≥ β > 0`. Suppose that at every point `w` with large `Λ(w)` where `|f'(w)|` is small compared
with `Λ(w)`, the image `f(w)` has bounded `Λ`. Then the escaping set of `f` is a null set. -/
theorem escaping_null_of_small_deriv {b : Fin q → ℂ} (hb : Function.Injective b) {β : ℝ} (hβ0 : 0 < β)
    (hβ : ∀ j, β ≤ (b j).re) (hq : 0 < q) {c₀ : Fin q → ℂ} (hc₀ : c₀ ≠ 0)
    (hH : ∃ m M L₁ : ℝ, 0 < m ∧ ∀ w, L₁ ≤ ‖tr b c₀ w‖ → ‖deriv (es b c₀) w‖ < m * ‖tr b c₀ w‖ →
      ‖tr b c₀ (es b c₀ w)‖ ≤ M) :
    volume {z | Tendsto (fun n => ‖(es b c₀)^[n] z‖) atTop atTop} = 0 := by
  obtain ⟨m, M, L₁, hm, H⟩ := hH
  have hb0 : ∀ j, b j ≠ 0 := fun j h => by
    have := hβ j; rw [h, Complex.zero_re] at this; linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨ρ, D, γ, hρ, hD, hγ, Hd⟩ := density hb hβ0 hβ hq hc₀
  have hfd : Differentiable ℂ (es b c₀) := differentiable_es b c₀
  set R : ℝ := max (max q (q * L₁)) (max (q * M + 1) (8 * q / m)) with hR
  have hRq : (q:ℝ) ≤ R := le_max_of_le_left (le_max_left _ _)
  have hRL : q * L₁ ≤ R := le_max_of_le_left (le_max_right _ _)
  have hRM : q * M + 1 ≤ R := le_max_of_le_right (le_max_left _ _)
  have hR8 : 8 * q / m ≤ R := le_max_of_le_right (le_max_right _ _)
  have hR1 : 1 ≤ R := hq1.trans hRq
  set E : Set ℂ := {z | ∀ k : ℕ, R ≤ ‖(es b c₀)^[k] z‖} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋂ k : ℕ, {z | R ≤ ‖(es b c₀)^[k] z‖} := by ext z; simp [hE]
    rw [this]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le measurable_const (hfd.continuous.iterate k).norm.measurable
  have hEinv : ∀ w ∈ E, es b c₀ w ∈ E := fun w hw k => by
    have := hw (k + 1); rwa [Function.iterate_succ_apply] at this
  have hEΛ : ∀ w ∈ E, R / q ≤ ‖tr b c₀ w‖ := fun w hw => by
    have h1 : R ≤ ‖es b c₀ w‖ := hw 1
    have h2 := norm_es_le b c₀ w
    rw [div_le_iff₀ hq0]; linarith
  have hderiv : ∀ w ∈ E, m * ‖tr b c₀ w‖ ≤ ‖deriv (es b c₀) w‖ := fun w hw => by
    by_contra hlt
    have hlt' : ‖deriv (es b c₀) w‖ < m * ‖tr b c₀ w‖ := lt_of_not_ge hlt
    have hL : L₁ ≤ ‖tr b c₀ w‖ := by
      refine le_trans ?_ (hEΛ w hw)
      rw [le_div_iff₀ hq0]; linarith
    have h1 := H w hL hlt'
    have h2 : R ≤ ‖es b c₀ (es b c₀ w)‖ := hEinv w hw 1
    have h3 := norm_es_le b c₀ (es b c₀ w)
    have h4 : (q:ℝ) * ‖tr b c₀ (es b c₀ w)‖ ≤ q * M := mul_le_mul_of_nonneg_left h1 hq0.le
    linarith
  have h8 : ∀ w ∈ E, 8 ≤ ‖deriv (es b c₀) w‖ := fun w hw => by
    have h1 : 8 ≤ m * (R / q) := by
      rw [mul_div_assoc', le_div_iff₀ hq0]
      have := (div_le_iff₀ hm).mp hR8; linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left (hEΛ w hw) hm.le).trans (hderiv w hw))
  set r₁ : ℝ := min (min (1 / (bs b + 1)) (m / (2 * (2 * bs b ^ 2 + 1)))) ρ with hr₁
  have hbs := bs_nonneg b
  have hr₁0 : 0 < r₁ := lt_min (lt_min (by positivity) (by positivity)) hρ
  have hgood : ∀ w ∈ E, es b c₀ w ∈ E ∧ Good (es b c₀) r₁ w := fun w hw =>
    ⟨hEinv w hw, good_es b c₀ hm hr₁0 ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) (hderiv w hw) (h8 w hw)⟩
  have hRq1 : 1 ≤ R / q := by rw [le_div_iff₀ hq0]; linarith
  have hd := Hd E hEm fun w hw => ⟨hRq1.trans (hEΛ w hw), hR1.trans (hw 1), hEinv w hw⟩
  -- escaping points of `E` are not density points
  have key : ∀ w ∈ E, Tendsto (fun n => ‖(es b c₀)^[n] w‖) atTop atTop →
      ¬ Tendsto (fun r => volume (E ∩ closedBall w r) / volume (closedBall w r)) (𝓝[>] 0) (𝓝 1) := by
    intro w hw hesc
    refine not_density_point hfd hr₁0 hEm hgood hw fun N => ?_
    have hΛ : Tendsto (fun n => ‖tr b c₀ ((es b c₀)^[n] w)‖) atTop atTop := by
      have h1 : Tendsto (fun n => ‖(es b c₀)^[n + 1] w‖ / q) atTop atTop :=
        ((tendsto_add_atTop_iff_nat 1).mpr hesc).atTop_div_const hq0
      refine tendsto_atTop_mono (fun n => ?_) h1
      rw [div_le_iff₀ hq0, Function.iterate_succ_apply']
      have := norm_es_le b c₀ ((es b c₀)^[n] w); linarith
    have h2 : Tendsto (fun n => D * ‖tr b c₀ ((es b c₀)^[n] w)‖ ^ (-γ)) atTop (𝓝 (D * 0)) :=
      ((tendsto_rpow_neg_atTop hγ).comp hΛ).const_mul D
    rw [mul_zero] at h2
    have hτ : 0 < Real.pi * r₁ ^ 2 / (2 * Real.exp (4 / 3)) := by positivity
    obtain ⟨n, hn1, hn2⟩ := ((tendsto_order.1 h2).2 _ hτ |>.and (eventually_ge_atTop N)).exists
    refine ⟨n, hn2, le_trans ?_ hn1.le⟩
    have h3 : volume (E ∩ closedBall ((es b c₀)^[n] w) r₁) ≤
        ENNReal.ofReal (D * ‖tr b c₀ ((es b c₀)^[n] w)‖ ^ (-γ)) :=
      (measure_mono (inter_subset_inter_right _ (closedBall_subset_closedBall (min_le_right _ _)))).trans
        (hd _)
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rwa [ENNReal.toReal_ofReal (by positivity)] at h4
  -- almost every point
  set Bad : Set ℂ := {w | w ∈ E ∧
    ¬ Tendsto (fun r => volume (E ∩ closedBall w r) / volume (closedBall w r)) (𝓝[>] 0) (𝓝 1)} with hBad
  have hBad0 : volume Bad = 0 := by
    have h1 := (ae_restrict_iff' hEm).mp (Besicovitch.ae_tendsto_measure_inter_div volume E)
    refine measure_mono_null (fun w hw => ?_) (ae_iff.mp h1)
    simp only [mem_ofPred_eq, Classical.not_imp]; exact hw
  have hBadk : ∀ k : ℕ, volume ((es b c₀)^[k] ⁻¹' Bad) = 0 := fun k => by
    induction k with
    | zero => simpa using hBad0
    | succ k ih =>
      rw [Function.iterate_succ, preimage_comp]
      exact null_preimage hb hb0 hq hc₀ ih
  refine measure_mono_null (fun z hz => ?_) (measure_iUnion_null hBadk)
  have hz' : Tendsto (fun n => ‖(es b c₀)^[n] z‖) atTop atTop := hz
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hz'.eventually_ge_atTop R)
  have hkE : (es b c₀)^[k] z ∈ E := fun j => by
    rw [← Function.iterate_add_apply]; exact hk _ (by omega)
  have hesc : Tendsto (fun n => ‖(es b c₀)^[n] ((es b c₀)^[k] z)‖) atTop atTop := by
    have := (tendsto_add_atTop_iff_nat k).mpr hz'
    simpa only [Function.iterate_add_apply] using this
  exact mem_iUnion.mpr ⟨k, hkE, key _ hkE hesc⟩

end ExpSum
