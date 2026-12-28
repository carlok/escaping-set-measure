import Mathlib
import Solutions.ExpSum.Family

/-! The set of points whose orbit stays large has small density near points where the exponential sum is large. -/

open Complex Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace ExpSum

variable {q : ℕ}

lemma le_of_ofReal_mul_le {k y : ℝ} {x : ℝ≥0∞} (hk : 0 < k) (h : ENNReal.ofReal k * x ≤ ENNReal.ofReal y) :
    x ≤ ENNReal.ofReal (y / k) := by
  have h1 := (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.mpr hk).ne' ENNReal.ofReal_ne_top).mp h
  rwa [← ENNReal.ofReal_inv_of_pos hk, ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div] at h1

/-- A disc average of densities. -/
lemma average {B : Set ℂ} (hB : MeasurableSet B) (w : ℂ) {T s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (Real.pi * s ^ 2) * volume (B ∩ closedBall w T)
      ≤ ∫⁻ ζ in closedBall w (T + s), volume (B ∩ closedBall ζ s) := by
  set Z : Set (ℂ × ℂ) := {x | x.1 ∈ closedBall w (T + s) ∧ x.2 ∈ B ∧ dist x.2 x.1 ≤ s} with hZ
  have hZm : MeasurableSet Z := by
    have h1 : MeasurableSet (Prod.fst ⁻¹' closedBall w (T + s) : Set (ℂ × ℂ)) := measurable_fst measurableSet_closedBall
    have h2 : MeasurableSet (Prod.snd ⁻¹' B : Set (ℂ × ℂ)) := measurable_snd hB
    have h3 : IsClosed {x : ℂ × ℂ | dist x.2 x.1 ≤ s} := isClosed_le (continuous_snd.dist continuous_fst) continuous_const
    exact h1.inter (h2.inter h3.measurableSet)
  have h1 : (volume.prod volume) Z = ∫⁻ ζ in closedBall w (T + s), volume (B ∩ closedBall ζ s) := by
    rw [Measure.prod_apply hZm, ← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun ζ => ?_
    by_cases hζ : ζ ∈ closedBall w (T + s)
    · rw [indicator_of_mem hζ]; congr 1; ext y; simp [hZ, mem_closedBall.mp hζ]
    · rw [indicator_of_notMem hζ]
      have : Prod.mk ζ ⁻¹' Z = ∅ := eq_empty_of_forall_notMem fun y hy => hζ hy.1
      rw [this, measure_empty]
  rw [← h1, Measure.prod_apply_symm hZm]
  calc _ = ∫⁻ _y in B ∩ closedBall w T, ENNReal.ofReal (Real.pi * s ^ 2) := by rw [setLIntegral_const]
    _ ≤ ∫⁻ y in B ∩ closedBall w T, volume ((fun x => (x, y)) ⁻¹' Z) := by
        refine setLIntegral_mono' (hB.inter measurableSet_closedBall) fun y hy => ?_
        rw [← vol_closedBall y hs]
        refine measure_mono fun ζ hζ => ⟨?_, hy.1, ?_⟩
        · rw [mem_closedBall] at *
          have := dist_triangle ζ y w; have h2 := mem_closedBall.mp hy.2; linarith
        · rw [dist_comm]; exact hζ
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- If `g` is almost affine on a small disc whose image is a large disc, then the density of `g⁻¹ E` in the small disc is
bounded by the densities of `E` in the large one. -/
lemma local_density {g : ℂ → ℂ} (hg : Differentiable ℂ g) {E : Set ℂ} (hE : MeasurableSet E) {ζ : ℂ} {s η ρ σ : ℝ}
    (hs : 0 < s) (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hρ : 0 < ρ) (hσ : 0 ≤ σ) (ha : deriv g ζ ≠ 0)
    (hd : ∀ ξ ∈ closedBall ζ s, ‖deriv g ξ - deriv g ζ‖ ≤ η * ‖deriv g ζ‖) (hρa : ρ ≤ η * (‖deriv g ζ‖ * s))
    (hσE : ∀ w ∈ closedBall (g ζ) ((1 + 2 * η) * (‖deriv g ζ‖ * s)),
      volume (E ∩ closedBall w ρ) ≤ ENNReal.ofReal (σ * (Real.pi * ρ ^ 2))) :
    volume (g ⁻¹' E ∩ closedBall ζ s) ≤ ENNReal.ofReal (Real.pi * s ^ 2 * (σ * (1 + 30 * η))) := by
  set a := deriv g ζ with hadef
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hpi := Real.pi_pos
  set A := g ⁻¹' E ∩ closedBall ζ s with hA
  have hAm : MeasurableSet A := (hg.continuous.measurable hE).inter measurableSet_closedBall
  have hinj : InjOn g (closedBall ζ s) := injOn_of_deriv_close hg (convex_closedBall ζ s) ha fun ξ hξ =>
    (hd ξ hξ).trans (by nlinarith)
  have hlow : ∀ ξ ∈ closedBall ζ s, (1 - η) * ‖a‖ ≤ ‖deriv g ξ‖ := fun ξ hξ => by
    have h1 := norm_sub_norm_le a (a - deriv g ξ)
    rw [sub_sub_cancel, norm_sub_rev] at h1
    linarith [hd ξ hξ]
  have hup : ∀ ξ ∈ closedBall ζ s, ‖deriv g ξ‖ ≤ (1 + η) * ‖a‖ := fun ξ hξ => by
    have h1 := norm_add_le (deriv g ξ - a) a
    rw [sub_add_cancel] at h1
    linarith [hd ξ hξ]
  set T := (1 + η) * (‖a‖ * s) with hT
  have hT0 : 0 ≤ T := by positivity
  have himg : g '' A ⊆ E ∩ closedBall (g ζ) T := by
    rintro _ ⟨ξ, ⟨hξE, hξ⟩, rfl⟩
    refine ⟨hξE, ?_⟩
    have h1 := (convex_closedBall ζ s).norm_image_sub_le_of_norm_deriv_le (fun ξ _ => hg ξ) hup
      (mem_closedBall_self hs.le) hξ
    rw [mem_closedBall, dist_eq_norm] at *
    refine h1.trans ?_
    rw [hT, ← mul_assoc]; gcongr
  have h1 : ENNReal.ofReal (((1 - η) * ‖a‖) ^ 2) * volume A ≤ volume (E ∩ closedBall (g ζ) T) := by
    refine le_trans ?_ (measure_mono himg)
    rw [← lint_eq_image hg hAm (hinj.mono inter_subset_right), ← setLIntegral_const]
    refine setLIntegral_mono' hAm fun ξ hξ => ENNReal.ofReal_le_ofReal ?_
    have h2 := hlow ξ hξ.2
    have h3 : 0 ≤ (1 - η) * ‖a‖ := mul_nonneg (by linarith) ha0.le
    gcongr
  have hTρ : T + ρ ≤ (1 + 2 * η) * (‖a‖ * s) := by rw [hT]; linarith
  have h2 : volume (E ∩ closedBall (g ζ) T) ≤ ENNReal.ofReal (Real.pi * ((1 + 2 * η) * (‖a‖ * s)) ^ 2 * σ) := by
    have h3 := average hE (g ζ) (T := T) hρ.le
    have h4 : ∫⁻ w in closedBall (g ζ) (T + ρ), volume (E ∩ closedBall w ρ)
        ≤ ENNReal.ofReal (Real.pi * ((1 + 2 * η) * (‖a‖ * s)) ^ 2 * σ * (Real.pi * ρ ^ 2)) := by
      calc _ ≤ ∫⁻ _w in closedBall (g ζ) (T + ρ), ENNReal.ofReal (σ * (Real.pi * ρ ^ 2)) :=
            setLIntegral_mono' measurableSet_closedBall fun w hw => hσE w (closedBall_subset_closedBall hTρ hw)
        _ = ENNReal.ofReal (σ * (Real.pi * ρ ^ 2) * (Real.pi * (T + ρ) ^ 2)) := by
            rw [setLIntegral_const, vol_closedBall _ (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ σ * (Real.pi * ρ ^ 2))]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc _ ≤ σ * (Real.pi * ρ ^ 2) * (Real.pi * ((1 + 2 * η) * (‖a‖ * s)) ^ 2) := by gcongr
              _ = _ := by ring
    have h5 := le_of_ofReal_mul_le (by positivity) (h3.trans h4)
    rwa [mul_div_assoc, div_self (by positivity), mul_one] at h5
  have h3 := le_of_ofReal_mul_le (by have : 0 < 1 - η := by linarith
                                     positivity) (h1.trans h2)
  refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hη1 : 0 < 1 - η := by linarith
  have h6 : (1 + 2 * η) ^ 2 ≤ (1 + 30 * η) * (1 - η) ^ 2 := by nlinarith [mul_pos hη hη, mul_pos hη hη1]
  rw [div_le_iff₀ (by positivity)]
  calc _ = Real.pi * s ^ 2 * σ * ‖a‖ ^ 2 * (1 + 2 * η) ^ 2 := by ring
    _ ≤ Real.pi * s ^ 2 * σ * ‖a‖ ^ 2 * ((1 + 30 * η) * (1 - η) ^ 2) := by gcongr
    _ = _ := by ring

/-- Bounds for an exponential sum, its derivative and its second derivative on a disc. -/
lemma family_bounds (b : Fin q → ℂ) (r : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ c : Fin q → ℂ, ∀ ζ : ℂ, ‖ζ‖ ≤ r →
    ‖es b c ζ‖ ≤ K * ‖c‖ ∧ ‖deriv (es b c) ζ‖ ≤ K * ‖c‖ ∧
      ∀ ξ : ℂ, ‖ξ‖ ≤ r → ‖deriv (es b c) ξ - deriv (es b c) ζ‖ ≤ K * ‖c‖ * ‖ξ - ζ‖ := by
  have hB := bs_nonneg b
  set e := Real.exp (bs b * r) with he
  have he0 : 0 < e := Real.exp_pos _
  have h0 : ∀ c : Fin q → ℂ, ∀ ζ : ℂ, ‖ζ‖ ≤ r → ‖es b c ζ‖ ≤ q * e * ‖c‖ := fun c ζ hζ => by
    calc ‖es b c ζ‖ ≤ q * (‖c‖ * Real.exp (bs b * ‖ζ‖)) := (norm_es_le b c ζ).trans (by gcongr; exact norm_tr_le b c ζ)
      _ ≤ q * (‖c‖ * e) := by rw [he]; gcongr
      _ = _ := by ring
  have h1 : ∀ c : Fin q → ℂ, ‖fun j => b j * c j‖ ≤ bs b * ‖c‖ := fun c => by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg _))).mpr fun j => ?_
    rw [norm_mul]
    exact mul_le_mul (norm_le_bs b j) (norm_le_pi_norm c j) (norm_nonneg _) hB
  have h2 : ∀ c : Fin q → ℂ, ∀ ζ : ℂ, ‖ζ‖ ≤ r → ‖deriv (es b c) ζ‖ ≤ q * e * bs b * ‖c‖ := fun c ζ hζ => by
    rw [deriv_es]
    calc _ ≤ q * e * (bs b * ‖c‖) := (h0 _ ζ hζ).trans (by gcongr; exact h1 c)
      _ = _ := by ring
  have hqe : 0 ≤ q * e := by positivity
  refine ⟨1 + q * e + q * e * bs b + q * e * bs b * bs b, by linarith [mul_nonneg hqe hB, mul_nonneg (mul_nonneg hqe hB) hB],
    fun c ζ hζ => ⟨(h0 c ζ hζ).trans ?_, (h2 c ζ hζ).trans ?_, fun ξ hξ => ?_⟩⟩
  · gcongr; linarith [mul_nonneg hqe hB, mul_nonneg (mul_nonneg hqe hB) hB]
  · gcongr; linarith [mul_nonneg hqe hB, mul_nonneg (mul_nonneg hqe hB) hB]
  · have h3 : ∀ x ∈ closedBall (0:ℂ) r, ‖deriv (deriv (es b c)) x‖ ≤ q * e * bs b * bs b * ‖c‖ := fun x hx => by
      rw [deriv_es]
      calc _ ≤ q * e * bs b * ‖fun j => b j * c j‖ := h2 _ x (mem_closedBall_zero_iff.mp hx)
        _ ≤ q * e * bs b * (bs b * ‖c‖) := by gcongr; exact h1 c
        _ = _ := by ring
    have h4 : Differentiable ℂ (deriv (es b c)) := by rw [deriv_es]; exact differentiable_es _ _
    refine ((convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le (fun x _ => h4 x) h3
      (mem_closedBall_zero_iff.mpr hζ) (mem_closedBall_zero_iff.mpr hξ)).trans ?_
    gcongr; linarith [mul_nonneg hqe hB]

/-- One step of the density estimate. -/
theorem density_step {b : Fin q → ℂ} (hb : Function.Injective b) {β : ℝ} (hβ0 : 0 < β) (hβ : ∀ j, β ≤ (b j).re)
    (hq : 0 < q) {c₀ : Fin q → ℂ} (hc₀ : c₀ ≠ 0) :
    ∃ ρ C θ N₁ : ℝ, 0 < ρ ∧ 0 < C ∧ 0 < θ ∧ θ < 1 ∧ 1 ≤ N₁ ∧ ∀ E : Set ℂ, MeasurableSet E →
      (∀ w ∈ E, 1 ≤ ‖tr b c₀ w‖ ∧ 1 ≤ ‖es b c₀ w‖ ∧ es b c₀ w ∈ E) → ∀ σ : ℝ, 0 ≤ σ → ∀ z : ℂ, ∀ N : ℝ, N₁ ≤ N →
      ‖tr b c₀ z‖ = N ^ 8 →
      (∀ w, N ^ 8 ≤ ‖tr b c₀ w‖ → volume (E ∩ closedBall w ρ) ≤ ENNReal.ofReal (σ * (Real.pi * ρ ^ 2))) →
      volume (E ∩ closedBall z ρ) ≤ ENNReal.ofReal ((C * (1 / N) ^ (1 / (q:ℝ)) + (1 - θ) * σ) * (Real.pi * ρ ^ 2)) := by
  have hb0 : ∀ j, b j ≠ 0 := fun j h => by
    have := hβ j; rw [h, Complex.zero_re] at this; linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  have hB := bs_nonneg b
  obtain ⟨α, x₁, hα, hx₁, hcone⟩ := small_on_cone hβ0 hβ c₀
  obtain ⟨ρ, θ₀, hρ1, hθ₀, hhit⟩ := cone_hit hb hb0 hq hα
  have hρ : 0 < ρ := by linarith
  obtain ⟨K, hK1, hK⟩ := family_bounds b (ρ + 2)
  have hK0 : 0 < K := by linarith
  obtain ⟨C₀, hC₀, hLD⟩ := large_disc hb hb0 hq (ρ + 1)
  set K₂ : ℝ := 2 * K * (1 + bs b * K) / β with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  set P : ℝ := Real.pi * ρ ^ 2 with hP
  have hP0 : 0 < P := by positivity
  set θ : ℝ := min (1 / 2) (θ₀ / (2 * P)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθP : θ * P ≤ θ₀ / 2 := by
    calc θ * P ≤ θ₀ / (2 * P) * P := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  set κ : ℝ := θ₀ / (1 + α) with hκ
  have hκ0 : 0 < κ := by positivity
  -- the conditions on `N`
  have hev : ∀ᶠ N : ℝ in atTop, (1 + 30 * ((K + ρ) * (1 / N))) * (Real.pi * (ρ + 1 / N) ^ 2 - θ₀) ≤ (1 - θ) * P := by
    have h1 : Tendsto (fun N : ℝ => 1 / N) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have h2 : Continuous fun x : ℝ => (1 + 30 * ((K + ρ) * x)) * (Real.pi * (ρ + x) ^ 2 - θ₀) := by fun_prop
    have h3 := (h2.tendsto 0).comp h1
    refine (h3.eventually_lt_const (u := (1 - θ) * P) ?_).mono fun N hN => hN.le
    simp only [mul_zero, add_zero, one_mul]; rw [← hP]; linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨ρ, C₀ * (1 + K₂ ^ (1 / (q:ℝ))) / P, θ,
    max 1 (max N₀ (max (2 * (K + ρ)) (max (2 * K * bs b + 8) (max (((1 + 2 * α) * K + 1) / (α * κ)) ((x₁ + K) / κ))))),
    hρ, by positivity, hθ0, hθ1, le_max_left _ _, fun E hEm hE σ hσ z N hN hΛ hσE => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN1, hN2, hN3, hN4, hN5, hN6⟩ := hN
  replace hN2 := hN₀ N hN2
  have hN0 : 0 < N := by linarith
  set c := tr b c₀ z with hc
  have hc0 : c ≠ 0 := tr_ne_zero hc₀ z
  set g := es b c with hg
  have hgd : Differentiable ℂ g := differentiable_es b c
  set s : ℝ := 1 / N ^ 6 with hs
  have hs0 : 0 < s := by positivity
  have hsN : s ≤ 1 / N := by
    rw [hs]; exact one_div_le_one_div_of_le hN0 (le_self_pow₀ hN1 (by norm_num))
  have hs1 : s ≤ 1 := hsN.trans (by rw [div_le_one hN0]; exact hN1)
  have hΛs : N ^ 8 * s = N ^ 2 := by rw [hs]; field_simp
  have hN23 : N * N ^ 2 ≤ N ^ 8 := by
    calc N * N ^ 2 = N ^ 3 := by ring
      _ ≤ N ^ 8 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN2pos : 1 ≤ N ^ 2 := one_le_pow₀ hN1
  -- images of the small discs
  have himg : ∀ ζ ∈ closedBall (0:ℂ) (ρ + s), ∀ ξ ∈ closedBall ζ s, ‖g ξ - g ζ‖ ≤ K * N ^ 2 := fun ζ hζ ξ hξ => by
    rw [mem_closedBall_zero_iff] at hζ
    have h1 : ∀ x ∈ closedBall ζ s, ‖deriv g x‖ ≤ K * N ^ 8 := fun x hx => by
      rw [← hΛ]
      refine (hK c x ?_).2.1
      rw [mem_closedBall, dist_eq_norm] at hx
      have := norm_add_le (x - ζ) ζ
      rw [sub_add_cancel] at this; linarith
    have h2 := (convex_closedBall ζ s).norm_image_sub_le_of_norm_deriv_le (fun x _ => hgd x) h1
      (mem_closedBall_self hs0.le) hξ
    rw [mem_closedBall, dist_eq_norm] at hξ
    calc _ ≤ K * N ^ 8 * s := h2.trans (by gcongr)
      _ = _ := by rw [mul_assoc, hΛs]
  set Q : ℝ≥0∞ := ENNReal.ofReal (Real.pi * s ^ 2) with hQ
  set B₀ : Set ℂ := {ζ | ‖ζ‖ ≤ ρ + 1 ∧ ‖deriv g ζ‖ < ‖c‖ / N} with hB₀
  set X : Set ℂ := {w | |w.im| ≤ K * N ^ 8 ∧ -(bs b * (K * N ^ 2)) ≤ Real.log ‖tr b c₀ w‖ ∧ Real.log ‖tr b c₀ w‖ ≤ N ^ 4} with hX
  set B₂ : Set ℂ := {ζ | ‖ζ‖ ≤ ρ + 1 ∧ g ζ ∈ X} with hB₂
  set G : Set ℂ := {ζ | ‖ζ‖ ≤ ρ ∧ g ζ ∈ Cone α ∧ θ₀ * ‖c‖ ≤ ‖g ζ‖} with hG
  have hlm : Measurable fun w => Real.log ‖tr b c₀ w‖ := Real.measurable_log.comp (continuous_tr b c₀).norm.measurable
  have hXm : MeasurableSet X := by
    have him : MeasurableSet {w : ℂ | |w.im| ≤ K * N ^ 8} := (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
    exact him.inter ((measurableSet_le measurable_const hlm).inter (measurableSet_le hlm measurable_const))
  have hB₀m : MeasurableSet B₀ := (measurableSet_le measurable_norm measurable_const).inter
    (measurableSet_lt (continuous_deriv_of_entire hgd).norm.measurable measurable_const)
  have hB₂m : MeasurableSet B₂ := (measurableSet_le measurable_norm measurable_const).inter (hgd.continuous.measurable hXm)
  have hGm : MeasurableSet G := (measurableSet_le measurable_norm measurable_const).inter
    ((hgd.continuous.measurable (isOpen_Cone α).measurableSet).inter
      (measurableSet_le measurable_const hgd.continuous.norm.measurable))
  set η : ℝ := (K + ρ) * (1 / N) with hη
  have hη0 : 0 < η := by positivity
  have hη2 : η ≤ 1 / 2 := by rw [hη, mul_one_div, div_le_iff₀ hN0]; linarith
  set J : ℝ≥0∞ := ENNReal.ofReal (σ * (1 + 30 * η)) with hJ
  -- the pointwise estimate
  have hpt : ∀ ζ ∈ closedBall (0:ℂ) (ρ + s), volume (g ⁻¹' E ∩ closedBall ζ s)
      ≤ B₀.indicator (fun _ => Q) ζ + B₂.indicator (fun _ => Q) ζ
        + (closedBall (0:ℂ) (ρ + s) \ G).indicator (fun _ => Q * J) ζ := by
    intro ζ hζ
    have hζ' := mem_closedBall_zero_iff.mp hζ
    have htriv : volume (g ⁻¹' E ∩ closedBall ζ s) ≤ Q := by
      rw [hQ, ← vol_closedBall ζ hs0.le]; exact measure_mono inter_subset_right
    have hzero : (∀ w ∈ E, K * N ^ 2 < ‖w - g ζ‖) → volume (g ⁻¹' E ∩ closedBall ζ s) = 0 := fun h => by
      have : g ⁻¹' E ∩ closedBall ζ s = ∅ := eq_empty_of_forall_notMem fun ξ hξ =>
        absurd (himg ζ hζ ξ hξ.2) (not_le.mpr (h _ hξ.1))
      rw [this, measure_empty]
    by_cases hζG : ζ ∈ G
    · rw [hzero fun w hw => ?_]
      · exact zero_le
      by_contra hcon
      push Not at hcon
      obtain ⟨-, h1, h2⟩ := hζG
      have h1' : |(g ζ).im| < -(α * (g ζ).re) := h1
      set y : ℝ := -(g ζ).re with hy
      have hy0 : 0 < y := by
        have h3 := (abs_nonneg _).trans_lt h1'
        have h4 : 0 < α * y := by rw [hy]; linarith
        exact pos_of_mul_pos_right h4 hα.le
      have h3 : κ * N ^ 8 ≤ y := by
        have h4 := Complex.norm_le_abs_re_add_abs_im (g ζ)
        have h5 : |(g ζ).re| = y := by rw [hy, abs_of_neg (by linarith)]
        rw [hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← hΛ]
        rw [h5] at h4
        calc _ ≤ y + -(α * (g ζ).re) := h2.trans (h4.trans (by linarith))
          _ = _ := by rw [hy]; ring
      have h6 : κ * (N * N ^ 2) ≤ y := le_trans (by gcongr) h3
      have h7 : (1 + 2 * α) * (K * N ^ 2) < α * y := by
        have h8 : (1 + 2 * α) * K + 1 ≤ N * (α * κ) := (div_le_iff₀ (by positivity)).mp hN5
        calc _ < ((1 + 2 * α) * K + 1) * N ^ 2 := by linarith
          _ ≤ N * (α * κ) * N ^ 2 := by gcongr
          _ = α * (κ * (N * N ^ 2)) := by ring
          _ ≤ _ := by gcongr
      have h9 : x₁ + K * N ^ 2 ≤ y := by
        have h8 : x₁ + K ≤ N * κ := (div_le_iff₀ hκ0).mp hN6
        calc _ ≤ x₁ * N ^ 2 + K * N ^ 2 := by gcongr; exact le_mul_of_one_le_right hx₁.le hN2pos
          _ = (x₁ + K) * N ^ 2 := by ring
          _ ≤ N * κ * N ^ 2 := by gcongr
          _ = κ * (N * N ^ 2) := by ring
          _ ≤ _ := h6
      have h10 := (Complex.abs_re_le_norm (w - g ζ)).trans hcon
      have h11 := (Complex.abs_im_le_norm (w - g ζ)).trans hcon
      rw [Complex.sub_re, abs_le] at h10
      rw [Complex.sub_im] at h11
      have h12 : |w.im| ≤ |(g ζ).im| + K * N ^ 2 := by
        have := abs_sub_abs_le_abs_sub w.im (g ζ).im; linarith
      have h13 : -w.re ≥ y - K * N ^ 2 := by rw [hy]; linarith [h10.2]
      refine absurd (hcone w ?_ (by linarith)) (not_lt.mpr (hE w hw).2.1)
      change |w.im| < -(2 * α * w.re)
      have h14 : 2 * α * (y - K * N ^ 2) ≤ 2 * α * -w.re := by gcongr
      have h15 : -(α * (g ζ).re) = α * y := by rw [hy]; ring
      linarith
    have hζd : ζ ∈ closedBall (0:ℂ) (ρ + s) \ G := ⟨hζ, hζG⟩
    rw [indicator_of_mem hζd]
    by_cases hζ0 : ζ ∈ B₀
    · rw [indicator_of_mem hζ0, add_assoc]; exact htriv.trans le_self_add
    by_cases hζ2 : ζ ∈ B₂
    · rw [indicator_of_mem hζ2, add_right_comm]; exact htriv.trans le_add_self
    rw [indicator_of_notMem hζ0, indicator_of_notMem hζ2, zero_add, zero_add]
    have h1 : N ^ 7 ≤ ‖deriv g ζ‖ := by
      by_contra h; push Not at h
      refine hζ0 ⟨by linarith, ?_⟩
      rw [hΛ]; refine h.trans_le (le_of_eq ?_); field_simp
    have h2 : ¬ g ζ ∈ X := fun h => hζ2 ⟨by linarith, h⟩
    have h3 : |(g ζ).im| ≤ K * N ^ 8 := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [← hΛ]; exact (hK c ζ (by linarith)).1
    by_cases h4 : -(bs b * (K * N ^ 2)) ≤ Real.log ‖tr b c₀ (g ζ)‖
    swap
    · rw [hzero fun w hw => ?_]
      · exact zero_le
      by_contra hcon
      push Not at hcon h4
      have h5 := norm_tr_le b (tr b c₀ (g ζ)) (w - g ζ)
      rw [tr_tr, add_sub_cancel] at h5
      have h6 : 0 < ‖tr b c₀ (g ζ)‖ := norm_pos_iff.mpr (tr_ne_zero hc₀ _)
      have h7 : ‖tr b c₀ (g ζ)‖ < Real.exp (-(bs b * (K * N ^ 2))) := (Real.log_lt_iff_lt_exp h6).mp h4
      have h8 : Real.exp (bs b * ‖w - g ζ‖) ≤ Real.exp (bs b * (K * N ^ 2)) := by gcongr
      have h9 : ‖tr b c₀ (g ζ)‖ * Real.exp (bs b * ‖w - g ζ‖) < 1 := by
        calc _ ≤ ‖tr b c₀ (g ζ)‖ * Real.exp (bs b * (K * N ^ 2)) := by gcongr
          _ < Real.exp (-(bs b * (K * N ^ 2))) * Real.exp (bs b * (K * N ^ 2)) := by gcongr
          _ = 1 := by rw [← Real.exp_add]; simp
      linarith [(hE w hw).1]
    have h5 : N ^ 4 < Real.log ‖tr b c₀ (g ζ)‖ := by
      by_contra h; push Not at h
      exact h2 ⟨h3, h4, h⟩
    have h6 : 0 < ‖tr b c₀ (g ζ)‖ := norm_pos_iff.mpr (tr_ne_zero hc₀ _)
    have hd0 : deriv g ζ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h1)
    have hdN : N ≤ ‖deriv g ζ‖ * s := by
      calc N = N ^ 7 * s := by rw [hs]; field_simp
        _ ≤ _ := by gcongr
    have hdK : ‖deriv g ζ‖ * s ≤ K * N ^ 2 := by
      calc _ ≤ K * ‖c‖ * s := by gcongr; exact (hK c ζ (by linarith)).2.1
        _ = _ := by rw [hΛ, mul_assoc, hΛs]
    have h7 := local_density hgd hEm hs0 hη0 hη2 hρ hσ hd0 (fun ξ hξ => ?_) ?_ (fun w hw => hσE w ?_)
    · rwa [ENNReal.ofReal_mul (by positivity)] at h7
    · have hξ' : ‖ξ - ζ‖ ≤ s := by rw [← dist_eq_norm]; exact hξ
      have hξ2 : ‖ξ‖ ≤ ρ + 2 := by
        have := norm_add_le (ξ - ζ) ζ
        rw [sub_add_cancel] at this; linarith
      calc _ ≤ K * ‖c‖ * ‖ξ - ζ‖ := (hK c ζ (by linarith)).2.2 ξ hξ2
        _ ≤ K * N ^ 8 * s := by rw [hΛ]; gcongr
        _ = K * N ^ 2 := by rw [mul_assoc, hΛs]
        _ ≤ K * (1 / N) * N ^ 7 := by
            have : K * (1 / N) * N ^ 7 = K * N ^ 6 := by field_simp
            rw [this]; gcongr; norm_num
        _ ≤ η * ‖deriv g ζ‖ := by
            rw [hη]; gcongr; linarith
    · calc ρ = ρ * (1 / N) * N := by field_simp
        _ ≤ η * (‖deriv g ζ‖ * s) := by rw [hη]; gcongr; linarith
    · have hw' : ‖w - g ζ‖ ≤ 2 * (K * N ^ 2) := by
        rw [mem_closedBall, dist_eq_norm] at hw
        refine hw.trans ?_
        gcongr; linarith
      have h8 := norm_tr_ge b (tr b c₀ (g ζ)) (w - g ζ)
      rw [tr_tr, add_sub_cancel] at h8
      refine le_trans ?_ h8
      have h9 : Real.exp (N ^ 4) ≤ ‖tr b c₀ (g ζ)‖ := ((Real.lt_log_iff_exp_lt h6).mp h5).le
      have h10 : N ^ 8 ≤ Real.exp (8 * N) := by
        have h11 : N ≤ Real.exp N := by linarith [Real.add_one_le_exp N]
        calc N ^ 8 ≤ Real.exp N ^ 8 := by gcongr
          _ = _ := by rw [← Real.exp_nat_mul]; norm_num
      have h12 : 8 * N + bs b * (2 * (K * N ^ 2)) ≤ N ^ 4 := by
        have h13 : N ≤ N ^ 3 := le_self_pow₀ hN1 (by norm_num)
        have h14 : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
        calc _ ≤ 8 * N ^ 3 + bs b * (2 * (K * N ^ 3)) := by gcongr
          _ = (2 * K * bs b + 8) * N ^ 3 := by ring
          _ ≤ N * N ^ 3 := by gcongr
          _ = _ := by ring
      calc N ^ 8 ≤ Real.exp (8 * N) := h10
        _ ≤ Real.exp (N ^ 4 + -(bs b * (2 * (K * N ^ 2)))) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (N ^ 4) * Real.exp (-(bs b * (2 * (K * N ^ 2)))) := Real.exp_add _ _
        _ ≤ _ := by gcongr
  -- the sizes of the exceptional sets
  have hv0 : volume B₀ ≤ ENNReal.ofReal (C₀ * (1 / N) ^ (1 / (q:ℝ))) := (hLD c hc0).1 N hN1
  have hv2 : volume B₂ ≤ ENNReal.ofReal (C₀ * (K₂ ^ (1 / (q:ℝ)) * (1 / N) ^ (1 / (q:ℝ)))) := by
    have h1 : volume X ≤ ENNReal.ofReal (K₂ / N ^ 4 * ‖c‖ ^ 2) := by
      refine (volume_strip hβ0 hβ hc₀ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hΛ]
      have h2 : N ^ 4 - -(bs b * (K * N ^ 2)) ≤ (1 + bs b * K) * N ^ 4 := by
        have h3 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
        have h4 : bs b * (K * N ^ 2) ≤ bs b * (K * N ^ 4) := by gcongr
        linarith
      calc _ ≤ 2 * (K * N ^ 8) * ((1 + bs b * K) * N ^ 4 / β) := by gcongr
        _ = _ := by rw [hK₂]; field_simp
    refine ((hLD c hc0).2 X hXm _ (by positivity) h1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.mul_rpow hK₂0.le (by positivity), mul_one_div]
    gcongr
    exact le_self_pow₀ hN1 (by norm_num)
  have hvG : volume (closedBall (0:ℂ) (ρ + s) \ G) ≤ ENNReal.ofReal (Real.pi * (ρ + s) ^ 2 - θ₀) := by
    have hGs : G ⊆ closedBall (0:ℂ) (ρ + s) := fun ζ hζ => mem_closedBall_zero_iff.mpr (by linarith [hζ.1])
    have hGf : volume G ≠ ⊤ := measure_ne_top_of_subset hGs measure_closedBall_lt_top.ne
    rw [measure_sdiff hGs hGm.nullMeasurableSet hGf, vol_closedBall _ (by positivity), ENNReal.ofReal_sub _ hθ₀.le]
    exact tsub_le_tsub_left (hhit c hc0) _
  -- the average
  have hEg : volume (E ∩ closedBall z ρ) ≤ volume (g ⁻¹' E ∩ closedBall 0 ρ) := by
    have h1 : E ∩ closedBall z ρ ⊆ (fun x => z + x) '' (g ⁻¹' E ∩ closedBall 0 ρ) := fun w hw => by
      refine ⟨w - z, ⟨?_, ?_⟩, by simp⟩
      · change es b (tr b c₀ z) (w - z) ∈ E
        rw [← es_add, add_sub_cancel]; exact (hE w hw.1).2.2
      · rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact hw.2
    refine (measure_mono h1).trans (le_of_eq ?_)
    rw [image_add_left, measure_preimage_add]
  refine hEg.trans ?_
  have hav := average (hgd.continuous.measurable hEm) (0:ℂ) (T := ρ) hs0.le
  have hint : ∫⁻ ζ in closedBall (0:ℂ) (ρ + s), volume (g ⁻¹' E ∩ closedBall ζ s)
      ≤ Q * volume B₀ + Q * volume B₂ + Q * J * volume (closedBall (0:ℂ) (ρ + s) \ G) := by
    calc _ ≤ ∫⁻ ζ in closedBall (0:ℂ) (ρ + s), (B₀.indicator (fun _ => Q) ζ + B₂.indicator (fun _ => Q) ζ
        + (closedBall (0:ℂ) (ρ + s) \ G).indicator (fun _ => Q * J) ζ) := setLIntegral_mono' measurableSet_closedBall hpt
      _ ≤ ∫⁻ ζ, (B₀.indicator (fun _ => Q) ζ + B₂.indicator (fun _ => Q) ζ
        + (closedBall (0:ℂ) (ρ + s) \ G).indicator (fun _ => Q * J) ζ) := setLIntegral_le_lintegral _ _
      _ = _ := by
        have hm0 : Measurable (B₀.indicator fun _ => Q) := measurable_const.indicator hB₀m
        have hm2 : Measurable (B₂.indicator fun _ => Q) := measurable_const.indicator hB₂m
        have hm02 : Measurable fun ζ => B₀.indicator (fun _ => Q) ζ + B₂.indicator (fun _ => Q) ζ := hm0.add hm2
        rw [lintegral_add_left hm02, lintegral_add_left hm0, lintegral_indicator_const hB₀m,
          lintegral_indicator_const hB₂m, lintegral_indicator_const (measurableSet_closedBall.diff hGm)]
  set u : ℝ := (1 / N) ^ (1 / (q:ℝ)) with hu
  have hu0 : 0 ≤ u := by positivity
  have hfin : Q * volume (g ⁻¹' E ∩ closedBall 0 ρ)
      ≤ Q * ENNReal.ofReal ((C₀ * (1 + K₂ ^ (1 / (q:ℝ))) / P * u + (1 - θ) * σ) * P) := by
    refine hav.trans (hint.trans ?_)
    rw [mul_assoc, ← mul_add, ← mul_add]
    refine mul_le_mul_right ?_ Q
    calc _ ≤ ENNReal.ofReal (C₀ * u) + ENNReal.ofReal (C₀ * (K₂ ^ (1 / (q:ℝ)) * u))
          + ENNReal.ofReal (σ * (1 + 30 * η)) * ENNReal.ofReal (Real.pi * (ρ + 1 / N) ^ 2 - θ₀) := by
          refine add_le_add (add_le_add hv0 hv2) (mul_le_mul_right (hvG.trans (ENNReal.ofReal_le_ofReal ?_)) _)
          gcongr
      _ = ENNReal.ofReal (C₀ * u + C₀ * (K₂ ^ (1 / (q:ℝ)) * u))
          + ENNReal.ofReal (σ * ((1 + 30 * η) * (Real.pi * (ρ + 1 / N) ^ 2 - θ₀))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc σ]
      _ ≤ ENNReal.ofReal (C₀ * u + C₀ * (K₂ ^ (1 / (q:ℝ)) * u)) + ENNReal.ofReal (σ * ((1 - θ) * P)) := by
          gcongr
      _ = _ := by
          have h1 : 0 ≤ 1 - θ := by linarith
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; field_simp
  have hQ0 : Q ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact (ENNReal.mul_le_mul_iff_right hQ0 ENNReal.ofReal_ne_top).mp hfin

/-- The density of the set of points whose orbit stays large is at most a power of `1 / Λ`. -/
theorem density {b : Fin q → ℂ} (hb : Function.Injective b) {β : ℝ} (hβ0 : 0 < β) (hβ : ∀ j, β ≤ (b j).re)
    (hq : 0 < q) {c₀ : Fin q → ℂ} (hc₀ : c₀ ≠ 0) :
    ∃ ρ D γ : ℝ, 0 < ρ ∧ 0 < D ∧ 0 < γ ∧ ∀ E : Set ℂ, MeasurableSet E →
      (∀ w ∈ E, 1 ≤ ‖tr b c₀ w‖ ∧ 1 ≤ ‖es b c₀ w‖ ∧ es b c₀ w ∈ E) → ∀ z : ℂ,
      volume (E ∩ closedBall z ρ) ≤ ENNReal.ofReal (D * ‖tr b c₀ z‖ ^ (-γ)) := by
  obtain ⟨ρ, C, θ, N₁, hρ, hC, hθ0, hθ1, hN₁, H⟩ := density_step hb hβ0 hβ hq hc₀
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  set γ : ℝ := 1 / (8 * q) with hγ
  have hγ0 : 0 < γ := by positivity
  set P : ℝ := Real.pi * ρ ^ 2 with hP
  have hP0 : 0 < P := by positivity
  have hΛ₁ : 0 < N₁ ^ 8 := by positivity
  set D : ℝ := C / θ + (N₁ ^ 8) ^ γ with hD
  have hD0 : 0 < D := by positivity
  have hDθ : C ≤ θ * D := by
    rw [hD, mul_add, mul_div_cancel₀ _ hθ0.ne']
    have : 0 ≤ θ * (N₁ ^ 8) ^ γ := by positivity
    linarith
  refine ⟨ρ, D * P, γ, hρ, by positivity, hγ0, fun E hEm hE z => ?_⟩
  have hpos : ∀ w, 0 < ‖tr b c₀ w‖ := fun w => norm_pos_iff.mpr (tr_ne_zero hc₀ w)
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hind : ∀ n : ℕ, ∀ w, volume (E ∩ closedBall w ρ) ≤ ENNReal.ofReal (((1 - θ) ^ n + D * ‖tr b c₀ w‖ ^ (-γ)) * P) := by
    intro n
    induction n with
    | zero =>
      intro w
      have h1 : 0 ≤ ‖tr b c₀ w‖ ^ (-γ) := by positivity
      calc _ ≤ volume (closedBall w ρ) := measure_mono inter_subset_right
        _ = ENNReal.ofReal (1 * P) := by rw [vol_closedBall _ hρ.le, one_mul]
        _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          gcongr
          rw [pow_zero]; linarith [mul_nonneg hD0.le h1]
    | succ n ih =>
      intro w
      rcases lt_or_ge ‖tr b c₀ w‖ (N₁ ^ 8) with hw | hw
      · have h1 : 1 ≤ D * ‖tr b c₀ w‖ ^ (-γ) := by
          have h2 : ‖tr b c₀ w‖ ^ γ ≤ D := by
            refine (Real.rpow_le_rpow (hpos w).le hw.le hγ0.le).trans ?_
            rw [hD]; have : 0 < C / θ := by positivity
            linarith
          rw [Real.rpow_neg (hpos w).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (hpos w) _), one_mul]
          exact h2
        calc _ ≤ volume (closedBall w ρ) := measure_mono inter_subset_right
          _ = ENNReal.ofReal (1 * P) := by rw [vol_closedBall _ hρ.le, one_mul]
          _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hP0.le)
            have : 0 ≤ (1 - θ) ^ (n + 1) := by positivity
            linarith
      · set N : ℝ := ‖tr b c₀ w‖ ^ (1 / 8 : ℝ) with hN
        have hN8 : ‖tr b c₀ w‖ = N ^ 8 := by
          rw [hN, ← Real.rpow_natCast, ← Real.rpow_mul (hpos w).le]; norm_num
        have hNN : N₁ ≤ N := by
          have h1 : N₁ ^ 8 ≤ N ^ 8 := by rw [← hN8]; exact hw
          exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
        have hN0 : 0 < N := by linarith
        have hu : (1 / N) ^ (1 / (q:ℝ)) = ‖tr b c₀ w‖ ^ (-γ) := by
          rw [one_div N, Real.inv_rpow hN0.le, hN, ← Real.rpow_mul (hpos w).le, Real.rpow_neg (hpos w).le, hγ]
          congr 2; field_simp
        have hu0 : 0 ≤ ‖tr b c₀ w‖ ^ (-γ) := by positivity
        have h1 := H E hEm hE ((1 - θ) ^ n + D * ‖tr b c₀ w‖ ^ (-γ)) (by positivity) w N hNN hN8 fun w' hw' => by
          refine (ih w').trans (ENNReal.ofReal_le_ofReal ?_)
          gcongr ((1 - θ) ^ n + D * ?_) * P
          exact Real.rpow_le_rpow_of_nonpos (hpos w) (by rw [hN8]; exact hw') (by linarith)
        refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hP0.le))
        rw [hu]
        calc _ ≤ θ * D * ‖tr b c₀ w‖ ^ (-γ) + (1 - θ) * ((1 - θ) ^ n + D * ‖tr b c₀ w‖ ^ (-γ)) := by gcongr
          _ = _ := by ring
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (((1 - θ) ^ n + D * ‖tr b c₀ z‖ ^ (-γ)) * P)) atTop
      (𝓝 (ENNReal.ofReal ((0 + D * ‖tr b c₀ z‖ ^ (-γ)) * P))) := by
    refine ENNReal.tendsto_ofReal (Tendsto.mul_const _ (Tendsto.add_const _ ?_))
    exact tendsto_pow_atTop_nhds_zero_of_lt_one h1θ (by linarith)
  refine (ge_of_tendsto' hlim fun n => hind n z).trans (le_of_eq ?_)
  congr 1; ring

end ExpSum
