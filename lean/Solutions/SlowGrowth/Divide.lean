import Solutions.SlowGrowth.Basic

/-! Dividing an entire function by finitely many of its zeros, and counting zeros. -/

open Complex Set Metric Filter MeromorphicOn
open scoped Topology

namespace SlowGrowth

lemma ana {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) : AnalyticAt ℂ f z := hf.analyticAt z

lemma order_ne_top {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := fun h => by
  have := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z fun w => ana hf w).mp h
  exact h0 (by simp [this])

lemma exists_div_pow {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) (n : ℕ) (hn : (n : ℕ∞) ≤ analyticOrderAt f z) :
    ∃ h, Differentiable ℂ h ∧ ∀ w, f w = (w - z) ^ n * h w := by
  induction n with
  | zero => exact ⟨f, hf, fun w => by simp⟩
  | succ n ih =>
    obtain ⟨h, hh, he⟩ := ih (le_trans (by exact_mod_cast Nat.le_succ n) hn)
    have h1 : analyticOrderAt f z = n + analyticOrderAt h z := by
      have h2 : f = (fun w => w - z) ^ n * h := by ext w; simp [he w]
      rw [h2, analyticOrderAt_mul ((ana (by fun_prop) z).pow n) (ana hh z), analyticOrderAt_pow (ana (by fun_prop) z)]
      have : analyticOrderAt (fun w : ℂ => w - z) z = 1 := analyticOrderAt_id_sub_const_self
      rw [this]; simp
    have h3 : h z = 0 := by
      refine apply_eq_zero_of_analyticOrderAt_ne_zero fun h4 => ?_
      rw [h1, h4] at hn
      have : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ) := by simpa using hn
      exact absurd (by exact_mod_cast this) (Nat.not_succ_le_self n)
    refine ⟨dslope h z, ?_, fun w => ?_⟩
    · rw [← differentiableOn_univ] at hh ⊢
      exact (Complex.differentiableOn_dslope univ_mem).mpr hh
    · have := sub_smul_dslope h z w
      rw [h3, sub_zero, smul_eq_mul] at this
      rw [he w, ← this]; ring

lemma exists_div_full {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    ∃ h, Differentiable ℂ h ∧ (∀ w, f w = (1 - w / z) ^ analyticOrderNatAt f z * h w) ∧ h z ≠ 0 := by
  have ht := order_ne_top hf h0 z
  obtain ⟨h, hh, he⟩ := exists_div_pow hf z (analyticOrderNatAt f z) (Nat.cast_analyticOrderNatAt ht).le
  refine ⟨fun w => (-z) ^ analyticOrderNatAt f z * h w, by fun_prop, fun w => ?_, ?_⟩
  · rw [he w, ← mul_assoc, ← mul_pow]
    congr 2; field_simp; ring
  · refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hz)) fun h3 => ?_
    obtain ⟨k, hk, hk2⟩ := exists_div_pow hh z 1 (by
      rw [Nat.cast_one]
      exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (analyticOrderAt_ne_zero.mpr ⟨ana hh z, h3⟩)))
    have h2 : f = (fun w => w - z) ^ (analyticOrderNatAt f z + 1) * k := by
      ext w; simp [he w, hk2 w]; ring
    have h4 : analyticOrderAt f z = (analyticOrderNatAt f z + 1 : ℕ) + analyticOrderAt k z := by
      conv_lhs => rw [h2]
      rw [analyticOrderAt_mul ((ana (by fun_prop) z).pow _) (ana hk z), analyticOrderAt_pow (ana (by fun_prop) z)]
      have : analyticOrderAt (fun w : ℂ => w - z) z = 1 := analyticOrderAt_id_sub_const_self
      rw [this]; simp
    have h5 : ((analyticOrderNatAt f z + 1 : ℕ) : ℕ∞) ≤ (analyticOrderNatAt f z : ℕ) := by
      rw [Nat.cast_analyticOrderNatAt ht, h4]; exact le_self_add
    exact absurd (by exact_mod_cast h5) (Nat.not_succ_le_self (analyticOrderNatAt f z))

/-- Division by the zeros in a finite set. -/
lemma exists_div_finset {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (F : Finset {z : ℂ // f z = 0}) :
    ∃ g, Differentiable ℂ g ∧ (∀ w, f w = (∏ z ∈ F, (1 - w / z) ^ analyticOrderNatAt f z) * g w) ∧
      ∀ z ∈ F, g z ≠ 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨f, hf, fun w => by simp, by simp⟩
  | insert z F hzF ih =>
    obtain ⟨g, hg, he, hne⟩ := ih
    have hz : (z:ℂ) ≠ 0 := fun h => h0 (by have := z.2; rwa [h] at this)
    have hF0 : ∀ y ∈ F, (y:ℂ) ≠ 0 := fun y _ h => h0 (by have := y.2; rwa [h] at this)
    have hg0 : g 0 ≠ 0 := fun h => h0 (by rw [he 0, h, mul_zero])
    have hord : analyticOrderNatAt g z = analyticOrderNatAt f z := by
      have h2 : f = (fun w => ∏ y ∈ F, (1 - w / (y:ℂ)) ^ analyticOrderNatAt f y) * g := by ext w; simp [he w]
      have h3 : Differentiable ℂ fun w => ∏ y ∈ F, (1 - w / (y:ℂ)) ^ analyticOrderNatAt f y := by fun_prop
      have h4 : analyticOrderAt (fun w => ∏ y ∈ F, (1 - w / (y:ℂ)) ^ analyticOrderNatAt f y) z = 0 := by
        rw [analyticOrderAt_eq_zero]
        refine Or.inr (Finset.prod_ne_zero_iff.mpr fun y hy => pow_ne_zero _ fun h => hzF ?_)
        have : (z:ℂ) = y := by rw [sub_eq_zero, eq_div_iff (hF0 y hy), one_mul] at h; exact h.symm
        rwa [Subtype.ext this]
      have h5 : analyticOrderAt f z = analyticOrderAt g z := by
        refine (congrArg (fun k => analyticOrderAt k (z:ℂ)) h2).trans ?_
        rw [analyticOrderAt_mul (ana h3 z) (ana hg z), h4, zero_add]
      unfold analyticOrderNatAt; rw [h5]
    obtain ⟨h, hh, hhe, hhz⟩ := exists_div_full hg hg0 hz
    refine ⟨h, hh, fun w => ?_, fun y hy => ?_⟩
    · rw [Finset.prod_insert hzF, he w, hhe w, hord]; ring
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hhz
      · intro h6; exact hne y hy (by rw [hhe y, h6, mul_zero])

/-- The zeros of `f`, each repeated according to its order. -/
def Zer (f : ℂ → ℂ) : Type := Σ z : {z : ℂ // f z = 0}, Fin (analyticOrderNatAt f z)

/-- The zero with a given index. -/
def root {f : ℂ → ℂ} (i : Zer f) : ℂ := i.1.1

lemma root_ne {f : ℂ → ℂ} (h0 : f 0 ≠ 0) (i : Zer f) : root i ≠ 0 := fun h => h0 (by have := i.1.2; rwa [show (i.1:ℂ) = 0 from h] at this)

lemma zeros_finite {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (r : ℝ) :
    {z : {z : ℂ // f z = 0} | ‖(z:ℂ)‖ ≤ r}.Finite := by
  have h1 := (divisor f (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r)
  refine Set.Finite.of_finite_image (f := Subtype.val) (h1.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨z, hz, rfl⟩
  have hz' : (z:ℂ) ∈ closedBall 0 r := by simpa using hz
  have h2 : analyticOrderAt f z ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨ana hf z, z.2⟩
  have h3 := Nat.cast_analyticOrderNatAt (order_ne_top hf h0 z)
  rw [Function.mem_support, AnalyticOnNhd.divisor_apply (fun w _ => ana hf w) hz', ← h3]
  rw [← h3] at h2
  simpa using h2

/-- Jensen: the number of zeros in `|z| ≤ r`. -/
lemma card_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) {r M : ℝ} (hr : 0 < r) (hM : 1 ≤ M)
    (H : ∀ z, ‖z‖ ≤ Real.exp 1 * r → ‖f z‖ ≤ M) (J : Finset (Zer f)) (hJ : ∀ i ∈ J, ‖root i‖ ≤ r) :
    (J.card : ℝ) ≤ Real.log (M / ‖f 0‖) := by
  classical
  have he := Real.exp_one_gt_d9
  have hR : 0 < Real.exp 1 * r := by positivity
  have h1 := AnalyticOnNhd.sum_divisor_le (c := 0) (r := r) (R := Real.exp 1 * r) (M := M) (f := f)
    (abs_pos.mpr hr.ne') (by rw [abs_of_pos hr, abs_of_pos hR]; nlinarith) hM (fun w _ => ana hf w) h0
    (fun z hz => H z (by simpa [abs_of_pos hR] using (mem_sphere_iff_norm.mp hz).le))
  rw [mul_div_cancel_right₀ _ hr.ne', Real.log_exp, div_one, abs_of_pos hr] at h1
  refine le_trans ?_ h1
  set D := divisor f (closedBall 0 r) with hD
  have hDz : ∀ z : ℂ, ‖z‖ ≤ r → D z = analyticOrderNatAt f z := fun z hz => by
    rw [hD, AnalyticOnNhd.divisor_apply (fun w _ => ana hf w) (by simpa using hz),
      ← Nat.cast_analyticOrderNatAt (order_ne_top hf h0 z)]
    simp
  have hD0 : ∀ z, 0 ≤ D z := fun z => by
    by_cases hz : ‖z‖ ≤ r
    · rw [hDz z hz]; positivity
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ (by simpa using hz)]
  set F := J.image Sigma.fst with hF
  have h2 : J.card ≤ ∑ z ∈ F, analyticOrderNatAt f z := by
    calc J.card ≤ (F.sigma fun _ => Finset.univ).card := Finset.card_le_card fun i hi =>
          Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hi, Finset.mem_univ _⟩
      _ = _ := by simp [Finset.card_sigma]
  have hfin := D.finiteSupport (isCompact_closedBall (0:ℂ) r)
  have h3 : ∑ z ∈ F, (analyticOrderNatAt f z : ℤ) ≤ ∑ᶠ z, D z := by
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset ∪ F.image Subtype.val) D (by
      intro z hz; simp only [Finset.coe_union, Set.mem_union]; left; simpa using hz)]
    calc ∑ z ∈ F, (analyticOrderNatAt f z : ℤ) = ∑ z ∈ F.image Subtype.val, D z := by
          rw [Finset.sum_image Subtype.val_injective.injOn]
          refine Finset.sum_congr rfl fun z hz => ?_
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
          exact (hDz _ (hJ i hi)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun z _ _ => hD0 z
  exact_mod_cast (show (J.card : ℤ) ≤ ∑ z ∈ F, (analyticOrderNatAt f z : ℤ) by exact_mod_cast h2).trans h3

end SlowGrowth
