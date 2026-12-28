import Mathlib

/-! Lattice sums for the averaged equidistribution lemma. -/

open MeasureTheory Set Real
open scoped BigOperators

namespace ZorichMap

/-- The kernel `1/(1+y²)`. -/
noncomputable def q (y : ℝ) : ℝ := 1 / (1 + y ^ 2)

lemma q_pos (y : ℝ) : 0 < q y := by unfold q; positivity
lemma q_nonneg (y : ℝ) : 0 ≤ q y := (q_pos y).le
lemma q_le_one (y : ℝ) : q y ≤ 1 := by
  unfold q; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg y]
lemma q_neg (y : ℝ) : q (-y) = q y := by unfold q; simp
lemma continuous_q : Continuous q := by
  unfold q
  exact Continuous.div (g := fun y : ℝ => 1 + y ^ 2) continuous_const (by fun_prop) (fun y => by positivity)

lemma summable_q_int : Summable (fun k : ℤ => q k) := by
  have h : Summable (fun k : ℤ => 1 / |(k : ℝ)| ^ (2 : ℝ)) :=
    Real.summable_one_div_int_add_rpow 0 2 |>.mpr (by norm_num) |>.congr (fun k => by simp)
  refine Summable.of_norm_bounded_eventually h ?_
  refine (Set.finite_singleton (0 : ℤ)).eventually_cofinite_notMem.mono ?_
  · intro k hk
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by simpa using hk)
    rw [Real.norm_of_nonneg (q_nonneg _), Real.rpow_two, sq_abs]
    unfold q
    apply one_div_le_one_div_of_le (by positivity) (by linarith)

/-- The constant bounding one-dimensional lattice sums. -/
noncomputable def C1 : ℝ := 2 * ∑' k : ℤ, q k

lemma one_le_C1 : 1 ≤ C1 := by
  have h : q ((0 : ℤ) : ℝ) ≤ ∑' k : ℤ, q k :=
    summable_q_int.le_tsum 0 (fun k _ => q_nonneg _)
  have h0 : q ((0 : ℤ) : ℝ) = 1 := by simp [q]
  unfold C1; linarith

lemma sum_q_le {s : ℝ} (hs : 1 ≤ s) (a : ℝ) (A : Finset ℤ) :
    ∑ k ∈ A, q (s * k - a) ≤ C1 := by
  set m : ℤ := round (a / s) with hm
  have hs0 : 0 < s := by linarith
  have key : ∀ k : ℤ, q (s * k - a) ≤ 2 * q ((k - m : ℤ) : ℝ) := by
    intro k
    have h1 : |a / s - m| ≤ 1 / 2 := abs_sub_round (a / s)
    set y := a / s with hy
    have hay : a = s * y := by rw [hy]; field_simp
    have h2 : (s * k - a) ^ 2 = s ^ 2 * (k - y) ^ 2 := by rw [hay]; ring
    have h3 : (k - y) ^ 2 ≤ (s * k - a) ^ 2 := by
      rw [h2]; nlinarith [sq_nonneg ((k : ℝ) - y), mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hs]
    have h4 : (((k - m : ℤ) : ℝ)) ^ 2 ≤ 2 * ((k : ℝ) - y) ^ 2 + 1 / 2 := by
      push_cast
      have h5 := abs_le.mp h1
      have h6 : (y - m) ^ 2 ≤ 1 / 4 := by nlinarith [h5.1, h5.2]
      nlinarith [sq_nonneg ((k : ℝ) - y - (y - m))]
    unfold q
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ∑ k ∈ A, q (s * k - a) ≤ ∑ k ∈ A, 2 * q ((k - m : ℤ) : ℝ) := Finset.sum_le_sum fun k _ => key k
    _ = 2 * ∑ k ∈ A, q ((k - m : ℤ) : ℝ) := by rw [Finset.mul_sum]
    _ = 2 * ∑ k ∈ A.image (fun k => k - m), q (k : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
    _ ≤ C1 := by
        unfold C1
        have := summable_q_int.sum_le_tsum (A.image (fun k => k - m)) (fun k _ => q_nonneg _)
        linarith

/-- Integral of the kernel along one lattice direction. -/
lemma integral_q (S a : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ∫ s in S..(2 * S), q (s * k - a) = (arctan (2 * S * k - a) - arctan (S * k - a)) / k := by
  have h : ∀ s ∈ uIcc S (2 * S), HasDerivAt (fun s => arctan (s * k - a) / k) (q (s * k - a)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => s * k - a) k s := by
      simpa using ((hasDerivAt_id s).mul_const k).sub_const a
    have h2 := (h1.arctan).div_const k
    convert! h2 using 1
    unfold q; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_q.comp (by fun_prop)).intervalIntegrable _ _)]
  ring

/-- Telescoping estimate behind the averaged bound. -/
lemma sum_telescope (θ : ℕ → ℝ) (hθ : Monotone θ) (hb : ∀ j, |θ j| ≤ π / 2) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (θ (2 * k) - θ k) / k ≤ π := by
  have h1 : ∀ k ∈ Finset.Icc 1 N, (θ (2 * k) - θ k) / k
      = ∑ j ∈ Finset.range (2 * N), if (k ≤ j ∧ j < 2 * k) then (θ (j + 1) - θ j) / k else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [← Finset.sum_filter]
    have h2 : (Finset.range (2 * N)).filter (fun j => k ≤ j ∧ j < 2 * k) = Finset.Ico k (2 * k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [h2, ← Finset.sum_div, Finset.sum_Ico_sub θ (by omega)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h3 : ∀ j ∈ Finset.range (2 * N),
      (∑ k ∈ Finset.Icc 1 N, if (k ≤ j ∧ j < 2 * k) then (θ (j + 1) - θ j) / k else 0)
        ≤ θ (j + 1) - θ j := by
    intro j _
    have hΔ : 0 ≤ θ (j + 1) - θ j := sub_nonneg.mpr (hθ (Nat.le_succ j))
    rw [← Finset.sum_filter]
    have hsub : (Finset.Icc 1 N).filter (fun k => k ≤ j ∧ j < 2 * k) ⊆ Finset.Icc (j / 2 + 1) j := by
      intro k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    calc ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k ≤ j ∧ j < 2 * k), (θ (j + 1) - θ j) / k
        ≤ ∑ k ∈ Finset.Icc (j / 2 + 1) j, (θ (j + 1) - θ j) / k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
      _ ≤ ∑ k ∈ Finset.Icc (j / 2 + 1) j, (θ (j + 1) - θ j) / ((j / 2 + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          have : ((j / 2 + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk.1
          exact div_le_div_of_nonneg_left hΔ (by positivity) this
      _ = ((j - j / 2 : ℕ) : ℝ) * ((θ (j + 1) - θ j) / ((j / 2 + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; congr 2; omega
      _ ≤ θ (j + 1) - θ j := by
          have h5 : ((j - j / 2 : ℕ) : ℝ) ≤ ((j / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
          have h6 : (0 : ℝ) < ((j / 2 + 1 : ℕ) : ℝ) := by positivity
          rw [mul_div_assoc', div_le_iff₀ h6]
          nlinarith
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_range_sub]
  have := hb (2 * N); have h0 := hb 0
  rw [abs_le] at this h0
  linarith [this.2, h0.1]

lemma sum_integral_q_pos {S : ℝ} (hS : 1 ≤ S) (a : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ∫ s in S..(2 * S), q (s * (k : ℝ) - a) ≤ π := by
  have h := sum_telescope (fun j => arctan (S * j - a))
    (fun i j hij => arctan_strictMono.monotone (by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      nlinarith)) (fun j => by
        rw [abs_le]; exact ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩) N
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) h
  rw [Finset.mem_Icc] at hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega)
  rw [integral_q S a hk0]
  push_cast
  ring_nf

/-- One-dimensional averaged bound. -/
lemma sum_integral_q {S : ℝ} (hS : 1 ≤ S) (a : ℝ) (A : Finset ℤ) (hA : (0 : ℤ) ∉ A) :
    ∑ k ∈ A, ∫ s in S..(2 * S), q (s * (k : ℝ) - a) ≤ 2 * π := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ A, k.natAbs ≤ N :=
    ⟨A.sup Int.natAbs, fun k hk => Finset.le_sup (f := Int.natAbs) hk⟩
  have hnn : ∀ (k : ℝ) (b : ℝ), 0 ≤ ∫ s in S..(2 * S), q (s * k - b) := fun k b =>
    intervalIntegral.integral_nonneg (by linarith) (fun s _ => q_nonneg _)
  have hsub : A ⊆ (Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)) ∪
      (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ)) := by
    intro k hk
    have h1 := hN k hk
    have h2 : k ≠ 0 := fun h => hA (h ▸ hk)
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rcases lt_or_gt_of_ne h2 with h | h
    · right; exact ⟨k.natAbs, ⟨by omega, h1⟩, by omega⟩
    · left; exact ⟨k.natAbs, ⟨by omega, h1⟩, by omega⟩
  calc ∑ k ∈ A, ∫ s in S..(2 * S), q (s * (k : ℝ) - a)
      ≤ ∑ k ∈ (Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)) ∪
          (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ)), ∫ s in S..(2 * S), q (s * (k : ℝ) - a) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnn _ _)
    _ ≤ (∑ k ∈ (Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)), ∫ s in S..(2 * S), q (s * (k : ℝ) - a))
        + ∑ k ∈ (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ)), ∫ s in S..(2 * S), q (s * (k : ℝ) - a) := by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hnn _ _)
    _ ≤ π + π := by
        gcongr
        · rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
          simpa using sum_integral_q_pos hS a N
        · rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
          have := sum_integral_q_pos hS (-a) N
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) this
          refine intervalIntegral.integral_congr fun s _ => ?_
          rw [← q_neg]; congr 1; push_cast; ring
    _ = 2 * π := by ring

lemma sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

variable {ι : Type*} [Fintype ι]

/-- The constant in the averaged bound for the product kernel. -/
noncomputable def C3 (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι * (C1 ^ Fintype.card ι * (2 * π))

lemma C3_nonneg : 0 ≤ C3 ι := by
  unfold C3; have := one_le_C1; have := pi_pos; positivity

/-- Averaged bound for the product kernel. -/
lemma sum_integral_prod [DecidableEq ι] {S : ℝ} (hS : 1 ≤ S) (u : ι → ℝ) (Λ : Finset (ι → ℤ)) (hΛ : (0 : ι → ℤ) ∉ Λ) :
    ∑ κ ∈ Λ, ∫ s in S..(2 * S), ∏ j, q (s * (κ j : ℝ) - u j) ≤ C3 ι := by
  obtain ⟨A, hA⟩ : ∃ A : Finset ℤ, ∀ κ ∈ Λ, ∀ j, κ j ∈ A :=
    ⟨Λ.biUnion (fun κ => Finset.univ.image κ), fun κ hκ j => Finset.mem_biUnion.mpr
      ⟨κ, hκ, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩⟩
  have hC1 := one_le_C1
  have hcont : ∀ κ : ι → ℤ, Continuous (fun s : ℝ => ∏ j, q (s * (κ j : ℝ) - u j)) :=
    fun κ => continuous_finsetProd _ fun j _ => continuous_q.comp (by fun_prop)
  have hcont2 : ∀ i : ι, Continuous (fun s : ℝ => ∑ k ∈ A.erase 0, q (s * (k : ℝ) - u i)) :=
    fun i => continuous_finsetSum _ fun k _ => continuous_q.comp (by fun_prop)
  have hcont3 : ∀ i : ι, Continuous
      (fun s : ℝ => C1 ^ Fintype.card ι * ∑ k ∈ A.erase 0, q (s * (k : ℝ) - u i)) :=
    fun i => continuous_const.mul (hcont2 i)
  have hint : ∀ κ : ι → ℤ, IntervalIntegrable (fun s => ∏ j, q (s * (κ j : ℝ) - u j)) volume S (2 * S) :=
    fun κ => (hcont κ).intervalIntegrable _ _
  have hint1 : ∀ (k : ℝ) (b : ℝ), IntervalIntegrable (fun s => q (s * k - b)) volume S (2 * S) :=
    fun k b => (continuous_q.comp (by fun_prop)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum fun κ _ => hint κ]
  have hpt : ∀ s ∈ Icc S (2 * S), ∑ κ ∈ Λ, ∏ j, q (s * (κ j : ℝ) - u j)
      ≤ ∑ i, C1 ^ Fintype.card ι * ∑ k ∈ A.erase 0, q (s * (k : ℝ) - u i) := by
    intro s hs
    have hs1 : 1 ≤ s := hS.trans hs.1
    have hsub : Λ ⊆ Finset.univ.biUnion (fun i : ι =>
        Fintype.piFinset (Function.update (fun _ => A) i (A.erase 0))) := by
      intro κ hκ
      have hne : κ ≠ 0 := fun h => hΛ (h ▸ hκ)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
      rw [Fintype.mem_piFinset]
      intro j
      by_cases hj : j = i
      · subst hj; simpa using ⟨by simpa using hi, hA κ hκ j⟩
      · simpa [Function.update_of_ne hj] using hA κ hκ j
    calc ∑ κ ∈ Λ, ∏ j, q (s * (κ j : ℝ) - u j)
        ≤ ∑ κ ∈ Finset.univ.biUnion (fun i : ι =>
            Fintype.piFinset (Function.update (fun _ => A) i (A.erase 0))), ∏ j, q (s * (κ j : ℝ) - u j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun κ _ _ => Finset.prod_nonneg fun j _ => q_nonneg _)
      _ ≤ ∑ i, ∑ κ ∈ Fintype.piFinset (Function.update (fun _ => A) i (A.erase 0)),
            ∏ j, q (s * (κ j : ℝ) - u j) :=
          sum_biUnion_le _ _ _ (fun κ => Finset.prod_nonneg fun j _ => q_nonneg _)
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.prod_univ_sum (Function.update (fun _ => A) i (A.erase 0))
            (fun j k => q (s * (k : ℝ) - u j)), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
          simp only [Function.update_self]
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun k _ => q_nonneg _)
          calc ∏ j ∈ Finset.univ.erase i, ∑ k ∈ Function.update (fun _ => A) i (A.erase 0) j,
                q (s * (k : ℝ) - u j)
              ≤ ∏ j ∈ Finset.univ.erase i, C1 :=
                Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun k _ => q_nonneg _)
                  (fun j _ => sum_q_le hs1 _ _)
            _ ≤ C1 ^ Fintype.card ι := by
                rw [Finset.prod_const]
                exact pow_le_pow_right₀ hC1 (Finset.card_le_univ _)
  calc ∫ s in S..(2 * S), ∑ κ ∈ Λ, ∏ j, q (s * (κ j : ℝ) - u j)
      ≤ ∫ s in S..(2 * S), ∑ i, C1 ^ Fintype.card ι * ∑ k ∈ A.erase 0, q (s * (k : ℝ) - u i) := by
        refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ hpt
        · exact (continuous_finsetSum _ fun κ _ => hcont κ).intervalIntegrable _ _
        · exact (continuous_finsetSum _ fun i _ => continuous_const.mul (hcont2 i)).intervalIntegrable _ _
    _ = ∑ i, C1 ^ Fintype.card ι * ∑ k ∈ A.erase 0, ∫ s in S..(2 * S), q (s * (k : ℝ) - u i) := by
        rw [intervalIntegral.integral_finsetSum fun i _ => (hcont3 i).intervalIntegrable _ _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun k _ => hint1 _ _]
    _ ≤ ∑ _i : ι, C1 ^ Fintype.card ι * (2 * π) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (sum_integral_q hS _ _ (Finset.notMem_erase 0 A)) (by positivity)
    _ = C3 ι := by simp [C3]

end ZorichMap
