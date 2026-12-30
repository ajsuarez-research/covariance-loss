import CovarianceLoss.Intervention.Recursion












namespace CovarianceLoss.Intervention

open MeasureTheory Filter Finset
open scoped Topology ENNReal InnerProductSpace

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

 
theorem add_sq_three_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

 
theorem sum_inv_sqrt_le {a : ℝ} {p q : ℕ} (hp : 1 ≤ a + p)
    (hq : p ≤ q) : ∑ i ∈ Ico p q, (√(a + i))⁻¹ ≤ 3 * √(a + q) := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    have hx : 1 ≤ a + q := hp.trans (by
      have : (p : ℝ) ≤ q := by exact_mod_cast hq
      linarith)
    have hs : 0 < √(a + q) := Real.sqrt_pos.2 (by linarith)
    have h1 : √(a + q) ^ 2 = a + q := Real.sq_sqrt (by linarith)
    have h2 : √(a + (q + 1 : ℕ)) ^ 2 = a + q + 1 := by
      rw [Real.sq_sqrt (by push_cast; linarith)]
      push_cast
      ring
    have h3 : 0 ≤ √(a + (q + 1 : ℕ)) := Real.sqrt_nonneg _
    rw [sum_Ico_succ_top hq]
    have h4 : (√(a + q))⁻¹ ≤ 3 * (√(a + (q + 1 : ℕ)) - √(a + q)) := by
      rw [inv_le_iff_one_le_mul₀' hs]
      have h5 : √(a + (q + 1 : ℕ)) ≤ 2 * √(a + q) := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        nlinarith
      nlinarith
    linarith

namespace BudgetedRecursion

variable {ℱ : Filtration ℕ m₀} {a κ β : ℝ} {m : ℕ → ℝ} {u : ℕ → Ω → ℝ} {g ζ U : ℕ → Ω → H}

theorem spent_mono (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) {i j : ℕ} (hij : i ≤ j) (ω : Ω) :
    spent u i ω ≤ spent u j ω :=
  sum_le_sum_of_subset_of_nonneg (range_mono hij) fun k _ _ => h.weight_nonneg k ω

variable [IsProbabilityMeasure μ] [CompleteSpace H]

 
theorem overlap_step {l θ : ℝ} {n₀ : ℕ} (h : BudgetedRecursion μ ℱ a κ β m u g ζ U)
    (hr : BudgetRegime a κ l θ m n₀) (h0 : MemLp (U 0) 2 μ) {r : ℝ} {n : ℕ} (hn : n₀ ≤ n)
    (hrn : ∀ ω, spent u (n + 1) ω ≤ r) :
    (∫ ω, u n ω * budgetWeight l a u n ω * ‖U n ω‖ ^ 2 ∂μ) / (a + n) ^ 2 +
        (∫ ω, (r - spent u (n + 1) ω) * budgetWeight l a u (n + 1) ω * ‖U (n + 1) ω‖ ^ 2 ∂μ) /
          (a + (n + 1 : ℕ)) ^ 2 ≤
      (∫ ω, (r - spent u n ω) * budgetWeight l a u n ω * ‖U n ω‖ ^ 2 ∂μ) / (a + n) ^ 2 +
        (r * β ^ 2 / (a + n) - r * β ^ 2 / (a + (n + 1 : ℕ))) := by
  have hl := hr.weight_nonneg
  have ha := hr.pos
  have hκ := hr.drift_nonneg
  have hc := hr.mass_pos n
  have hc1 : 0 < a + n + 1 := by linarith
  have hU (j : ℕ) : MemLp (U j) 2 μ := h.memLp ha hκ h0 j
  have hw0 (j : ℕ) (ω : Ω) : 0 ≤ budgetWeight l a u j ω := (Real.exp_pos _).le
  have hw1 (j : ℕ) (ω : Ω) := h.budgetWeight_le_one ha hl j ω
  have hS (ω : Ω) : spent u n ω ≤ r := (h.spent_mono (Nat.le_succ n) ω).trans (hrn ω)
  have hr0 (ω : Ω) : 0 ≤ r := (h.spent_nonneg n ω).trans (hS ω)
  have hwm {i : ℕ} (hi : i ≤ n + 1) : StronglyMeasurable[ℱ n] fun ω =>
      (r - spent u i ω) * budgetWeight l a u i ω :=
    (stronglyMeasurable_const.sub (h.adapted_spent hi)).mul (h.adapted_budgetWeight l hi)
  have hb0 {i : ℕ} (hi : i ≤ n + 1) (ω : Ω) : 0 ≤ (r - spent u i ω) * budgetWeight l a u i ω :=
    mul_nonneg (by linarith [h.spent_mono hi ω, hrn ω]) (hw0 i ω)
  have hb1 (i : ℕ) (ω : Ω) : (r - spent u i ω) * budgetWeight l a u i ω ≤ r := by
    calc (r - spent u i ω) * budgetWeight l a u i ω ≤ r * budgetWeight l a u i ω :=
          mul_le_mul_of_nonneg_right (by linarith [h.spent_nonneg i ω]) (hw0 i ω)
      _ ≤ r := mul_le_of_le_one_right (hr0 ω) (hw1 i ω)
  have hstep := h.integral_weight_sq_succ_le ha hκ (hU n) (hwm le_rfl) (hb0 le_rfl) (hb1 (n + 1))
  have hiA : Integrable (fun ω => (r - spent u n ω) * budgetWeight l a u n ω * ‖U n ω‖ ^ 2) μ :=
    integrable_weight_sq ((hwm (Nat.le_succ n)).mono (ℱ.le n)).aestronglyMeasurable
      (hb0 (Nat.le_succ n)) (hb1 n) (hU n)
  have hiD : Integrable (fun ω => u n ω * budgetWeight l a u n ω * ‖U n ω‖ ^ 2) μ :=
    integrable_weight_sq (((h.adapted_weight n).mul
      (h.adapted_budgetWeight l (Nat.le_succ n))).mono (ℱ.le n)).aestronglyMeasurable
      (fun ω => mul_nonneg (h.weight_nonneg n ω) (hw0 n ω)) (R := 1)
      (fun ω => (mul_le_of_le_one_left (hw0 n ω) (h.weight_le_one n ω)).trans (hw1 n ω)) (hU n)
  have h1 : ∫ ω, (r - spent u (n + 1) ω) * budgetWeight l a u (n + 1) ω ∂μ ≤ r := by
    have h2 := integral_mono (Integrable.of_bound
      ((hwm le_rfl).mono (ℱ.le n)).aestronglyMeasurable r (ae_of_all μ fun ω => by
        rw [Real.norm_of_nonneg (hb0 le_rfl ω)]
        exact hb1 _ ω)) (integrable_const r) (hb1 (n + 1))
    simpa using h2
  have h3 : ∫ ω, (r - spent u (n + 1) ω) * budgetWeight l a u (n + 1) ω *
      (1 + κ * u n ω / (a + n)) ^ 2 * ‖U n ω‖ ^ 2 ∂μ ≤ Real.exp (θ / (a + n + 1)) *
        (∫ ω, (r - spent u n ω) * budgetWeight l a u n ω * ‖U n ω‖ ^ 2 ∂μ -
          ∫ ω, u n ω * budgetWeight l a u n ω * ‖U n ω‖ ^ 2 ∂μ) := by
    rw [← integral_sub hiA hiD, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) ((hiA.sub hiD).const_mul _)
      (ae_of_all _ fun ω => ?_)
    · exact mul_nonneg (mul_nonneg (hb0 le_rfl ω) (sq_nonneg _)) (sq_nonneg _)
    · have h5 := hr.exp_step hn (h.weight_nonneg n ω) (h.budget n ω)
      have h6 : budgetWeight l a u (n + 1) ω * (1 + κ * u n ω / (a + n)) ^ 2 ≤
          Real.exp (θ / (a + n + 1)) * budgetWeight l a u n ω := by
        rw [budgetWeight, budgetWeight, spent_succ, Nat.cast_succ, ← add_assoc]
        exact h5
      have h7 : 0 ≤ r - spent u (n + 1) ω := by linarith [hrn ω]
      have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 h7)
        (sq_nonneg ‖U n ω‖)
      beta_reduce
      calc _ = (r - spent u (n + 1) ω) * (budgetWeight l a u (n + 1) ω *
            (1 + κ * u n ω / (a + n)) ^ 2) * ‖U n ω‖ ^ 2 := by ring
        _ ≤ _ := h8
        _ = _ := by
          rw [spent_succ]
          ring
  have h9 : 0 ≤ ∫ ω, (r - spent u n ω) * budgetWeight l a u n ω * ‖U n ω‖ ^ 2 ∂μ -
      ∫ ω, u n ω * budgetWeight l a u n ω * ‖U n ω‖ ^ 2 ∂μ := by
    rw [← integral_sub hiA hiD]
    refine integral_nonneg fun ω => ?_
    have h10 : 0 ≤ r - spent u n ω - u n ω := by linarith [hrn ω, spent_succ u n ω]
    have h11 := mul_nonneg (mul_nonneg h10 (hw0 n ω)) (sq_nonneg ‖U n ω‖)
    simp only [Pi.zero_apply]
    linarith
  set A := ∫ ω, (r - spent u n ω) * budgetWeight l a u n ω * ‖U n ω‖ ^ 2 ∂μ
  set D := ∫ ω, u n ω * budgetWeight l a u n ω * ‖U n ω‖ ^ 2 ∂μ
  set V := ∫ ω, (r - spent u (n + 1) ω) * budgetWeight l a u (n + 1) ω * ‖U (n + 1) ω‖ ^ 2 ∂μ
  have hr1 : 0 ≤ r := by
    obtain ⟨ω⟩ := (μ.nonempty_of_neZero : Nonempty Ω)
    exact hr0 ω
  have h12 : Real.exp (θ / (a + n + 1)) * (a + n) ≤ a + n + 1 :=
    (hr.growth hn).trans (by linarith [hr.share_lt_one])
  have h13 : V ≤ Real.exp (θ / (a + n + 1)) * (A - D) + r * β ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg β)]
  have h14 : V / (a + n + 1) ^ 2 ≤ (A - D) / (a + n) ^ 2 + r * β ^ 2 / (a + n + 1) ^ 2 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have h15 : Real.exp (θ / (a + n + 1)) * (a + n) ^ 2 ≤ (a + n + 1) ^ 2 := by nlinarith
    have h16 := mul_le_mul_of_nonneg_left h15 h9
    have h17 := mul_le_mul_of_nonneg_right h13 (sq_nonneg (a + n))
    nlinarith [sq_nonneg (a + n + 1), mul_le_mul_of_nonneg_right (h17.trans (by linarith :
      (Real.exp (θ / (a + n + 1)) * (A - D) + r * β ^ 2) * (a + n) ^ 2 ≤
        (A - D) * (a + n + 1) ^ 2 + r * β ^ 2 * (a + n) ^ 2)) (sq_nonneg (a + n + 1))]
  have h18 : r * β ^ 2 / (a + n + 1) ^ 2 ≤ r * β ^ 2 / (a + n) - r * β ^ 2 / (a + n + 1) := by
    rw [div_sub_div _ _ hc.ne' hc1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hr1 (sq_nonneg β)) hc1.le]
  have h19 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by
    push_cast
    ring
  rw [h19]
  rw [sub_div] at h14
  linarith




theorem sum_overlap_le {l θ C : ℝ} {n₀ : ℕ} (h : BudgetedRecursion μ ℱ a κ β m u g ζ U)
    (hr : BudgetRegime a κ l θ m n₀) (h0 : MemLp (U 0) 2 μ)
    (hstart : ∫ ω, ‖U n₀ ω‖ ^ 2 ∂μ ≤ C * (a + n₀)) (hβ : 2 * β ^ 2 ≤ (1 - θ) * C) {r : ℝ}
    {τ n : ℕ} (hτ : n₀ ≤ τ) (hn : τ ≤ n) (hrn : ∀ ω, spent u n ω ≤ r) :
    ∑ i ∈ Ico τ n, (∫ ω, u i ω * ‖U i ω‖ ^ 2 ∂μ) / (a + i) ^ 2 ≤
      3 * (r * (C + β ^ 2)) / (a + τ) := by
  have hl := hr.weight_nonneg
  have ha := hr.pos
  have hκ := hr.drift_nonneg
  have hU (j : ℕ) : MemLp (U j) 2 μ := h.memLp ha hκ h0 j
  have hw0 (j : ℕ) (ω : Ω) : 0 ≤ budgetWeight l a u j ω := (Real.exp_pos _).le
  have hw1 (j : ℕ) (ω : Ω) := h.budgetWeight_le_one ha hl j ω
  have hwm (j : ℕ) : StronglyMeasurable[ℱ j] (budgetWeight l a u j) :=
    h.adapted_budgetWeight l (Nat.le_succ j)
  have hS {i : ℕ} (hi : i ≤ n) (ω : Ω) : spent u i ω ≤ r := (h.spent_mono hi ω).trans (hrn ω)
  have hr0 : 0 ≤ r := by
    obtain ⟨ω⟩ := (μ.nonempty_of_neZero : Nonempty Ω)
    exact (h.spent_nonneg n ω).trans (hrn ω)
  have hτ0 := hr.mass_pos τ
  have hpot (k : ℕ) (hk : τ ≤ k) (hkn : k ≤ n) :
      ∑ i ∈ Ico τ k, (∫ ω, u i ω * budgetWeight l a u i ω * ‖U i ω‖ ^ 2 ∂μ) / (a + i) ^ 2 +
          (∫ ω, (r - spent u k ω) * budgetWeight l a u k ω * ‖U k ω‖ ^ 2 ∂μ) / (a + k) ^ 2 ≤
        (∫ ω, (r - spent u τ ω) * budgetWeight l a u τ ω * ‖U τ ω‖ ^ 2 ∂μ) / (a + τ) ^ 2 +
          (r * β ^ 2 / (a + τ) - r * β ^ 2 / (a + k)) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have h1 := h.overlap_step hr h0 (hτ.trans hk) (hS hkn)
      rw [sum_Ico_succ_top hk]
      linarith [ih ((Nat.le_succ k).trans hkn)]
  have hfinal : ∑ i ∈ Ico τ n,
      (∫ ω, u i ω * budgetWeight l a u i ω * ‖U i ω‖ ^ 2 ∂μ) / (a + i) ^ 2 ≤
        r * (C + β ^ 2) / (a + τ) := by
    have h1 := hpot n hn le_rfl
    have h2 : 0 ≤ (∫ ω, (r - spent u n ω) * budgetWeight l a u n ω * ‖U n ω‖ ^ 2 ∂μ) /
        (a + n) ^ 2 := by
      refine div_nonneg (integral_nonneg fun ω => ?_) (sq_nonneg _)
      exact mul_nonneg (mul_nonneg (by linarith [hrn ω]) (hw0 n ω)) (sq_nonneg _)
    have h3 : 0 ≤ r * β ^ 2 / (a + n) :=
      div_nonneg (mul_nonneg hr0 (sq_nonneg _)) (hr.mass_pos n).le
    have h4 : (∫ ω, (r - spent u τ ω) * budgetWeight l a u τ ω * ‖U τ ω‖ ^ 2 ∂μ) / (a + τ) ^ 2 ≤
        r * C / (a + τ) := by
      have h5 : ∫ ω, (r - spent u τ ω) * budgetWeight l a u τ ω * ‖U τ ω‖ ^ 2 ∂μ ≤
          r * (C * (a + τ)) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (h.weighted_second_moment_le hr h0 hstart hβ hτ) hr0)
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => ?_)
          ((integrable_weight_sq ((hwm τ).mono (ℱ.le τ)).aestronglyMeasurable (hw0 τ) (hw1 τ)
            (hU τ)).const_mul r) (ae_of_all _ fun ω => ?_)
        · exact mul_nonneg (mul_nonneg (by linarith [hS hn ω]) (hw0 τ ω)) (sq_nonneg _)
        · beta_reduce
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith [h.spent_nonneg τ ω])
            (mul_nonneg (hw0 τ ω) (sq_nonneg _))
      rw [div_le_div_iff₀ (by positivity) hτ0]
      nlinarith [mul_le_mul_of_nonneg_right h5 hτ0.le]
    have h6 : r * (C + β ^ 2) / (a + τ) = r * C / (a + τ) + r * β ^ 2 / (a + τ) := by ring
    rw [h6]
    linarith
  rw [mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hfinal (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun ω => mul_nonneg (h.weight_nonneg i ω) (sq_nonneg _))
    ((integrable_weight_sq (((h.adapted_weight i).mul (hwm i)).mono (ℱ.le i)).aestronglyMeasurable
      (fun ω => mul_nonneg (h.weight_nonneg i ω) (hw0 i ω)) (R := 1)
      (fun ω => (mul_le_of_le_one_left (hw0 i ω) (h.weight_le_one i ω)).trans (hw1 i ω))
      (hU i)).const_mul 3) (ae_of_all _ fun ω => ?_)
  have h1 : 1 ≤ 3 * budgetWeight l a u i ω := by
    have h2 := hr.exp_share_le (hτ.trans hi1) (h.budget i ω)
    have h3 : budgetWeight l a u i ω * Real.exp (l * spent u i ω / (a + i)) = 1 := by
      rw [budgetWeight, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [hw0 i ω]
  beta_reduce
  have h4 : 0 ≤ u i ω * ‖U i ω‖ ^ 2 := mul_nonneg (h.weight_nonneg i ω) (sq_nonneg _)
  calc u i ω * ‖U i ω‖ ^ 2 ≤ 3 * budgetWeight l a u i ω * (u i ω * ‖U i ω‖ ^ 2) :=
        le_mul_of_one_le_left h4 h1
    _ = _ := by ring



theorem second_moment_le {l θ C : ℝ} {n₀ : ℕ} (h : BudgetedRecursion μ ℱ a κ β m u g ζ U)
    (hr : BudgetRegime a κ l θ m n₀) (h0 : MemLp (U 0) 2 μ)
    (hstart : ∫ ω, ‖U n₀ ω‖ ^ 2 ∂μ ≤ C * (a + n₀)) (hβ : 2 * β ^ 2 ≤ (1 - θ) * C) {n : ℕ}
    (hn : n₀ ≤ n) : ∫ ω, ‖U n ω‖ ^ 2 ∂μ ≤ 3 * C * (a + n) := by
  have hl := hr.weight_nonneg
  have ha := hr.pos
  have hU : MemLp (U n) 2 μ := h.memLp ha hr.drift_nonneg h0 n
  have hw0 (ω : Ω) : 0 ≤ budgetWeight l a u n ω := (Real.exp_pos _).le
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.weighted_second_moment_le hr h0 hstart hβ hn)
    (by norm_num))
  rw [← integral_const_mul]
  refine integral_mono hU.norm.integrable_sq ((integrable_weight_sq
    ((h.adapted_budgetWeight l (Nat.le_succ n)).mono (ℱ.le n)).aestronglyMeasurable hw0
    (h.budgetWeight_le_one ha hl n) hU).const_mul 3) fun ω => ?_
  have h2 := hr.exp_share_le hn (h.budget n ω)
  have h3 : budgetWeight l a u n ω * Real.exp (l * spent u n ω / (a + n)) = 1 := by
    rw [budgetWeight, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 : 1 ≤ 3 * budgetWeight l a u n ω := by nlinarith [hw0 ω]
  beta_reduce
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) h1

omit [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem memLp_overlap (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) {i : ℕ}
    (hU : MemLp (U i) 2 μ) : MemLp (fun ω => u i ω * (‖U i ω‖ / (a + i))) 2 μ := by
  have hm : AEStronglyMeasurable (fun ω => u i ω * (‖U i ω‖ / (a + i))) μ := by
    simp_rw [div_eq_mul_inv]
    exact ((h.adapted_weight i).mono (ℱ.le i)).aestronglyMeasurable.mul
      (hU.norm.aestronglyMeasurable.mul_const _)
  refine hU.norm.of_le_mul (c := |(a + i)⁻¹|) hm (ae_of_all _ fun ω => ?_)
  rw [norm_mul, Real.norm_of_nonneg (h.weight_nonneg i ω), norm_div, norm_norm, Real.norm_eq_abs,
    div_eq_inv_mul, abs_inv, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (h.weight_le_one i ω))
    (norm_nonneg _)



theorem integral_sq_sum_late_le {l θ C : ℝ} {n₀ : ℕ} (h : BudgetedRecursion μ ℱ a κ β m u g ζ U)
    (hr : BudgetRegime a κ l θ m n₀) (h0 : MemLp (U 0) 2 μ)
    (hstart : ∫ ω, ‖U n₀ ω‖ ^ 2 ∂μ ≤ C * (a + n₀)) (hβ : 2 * β ^ 2 ≤ (1 - θ) * C) {r : ℝ}
    {τ n : ℕ} (hτ : n₀ ≤ τ) (hn : τ ≤ n) (hrn : ∀ ω, spent u n ω ≤ r) :
    ∫ ω, (∑ i ∈ Ico τ n, u i ω * (‖U i ω‖ / (a + i))) ^ 2 ∂μ ≤
      3 * r ^ 2 * (C + β ^ 2) / (a + τ) := by
  have hU (j : ℕ) : MemLp (U j) 2 μ := h.memLp hr.pos hr.drift_nonneg h0 j
  have hr0 : 0 ≤ r := by
    obtain ⟨ω⟩ := (μ.nonempty_of_neZero : Nonempty Ω)
    exact (h.spent_nonneg n ω).trans (hrn ω)
  have hi (i : ℕ) : Integrable (fun ω => u i ω * ‖U i ω‖ ^ 2) μ :=
    integrable_weight_sq ((h.adapted_weight i).mono (ℱ.le i)).aestronglyMeasurable
      (h.weight_nonneg i) (h.weight_le_one i) (hU i)
  have h1 (ω : Ω) : (∑ i ∈ Ico τ n, u i ω * (‖U i ω‖ / (a + i))) ^ 2 ≤
      r * ∑ i ∈ Ico τ n, u i ω * ‖U i ω‖ ^ 2 / (a + i) ^ 2 := by
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (Ico τ n) (f := fun i => u i ω)
      (g := fun i => u i ω * ‖U i ω‖ ^ 2 / (a + i) ^ 2) (fun i _ => h.weight_nonneg i ω)
      (fun i _ => div_nonneg (mul_nonneg (h.weight_nonneg i ω) (sq_nonneg _)) (sq_nonneg _))
      (fun i _ => le_of_eq (by rw [mul_pow, div_pow]; ring))).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (h.weight_nonneg i ω) (sq_nonneg _)) (sq_nonneg _))
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun k _ _ =>
      h.weight_nonneg k ω) (hrn ω)
    exact mem_range.mpr (mem_Ico.mp hi).2
  have h2 : ∫ ω, r * ∑ i ∈ Ico τ n, u i ω * ‖U i ω‖ ^ 2 / (a + i) ^ 2 ∂μ =
      r * ∑ i ∈ Ico τ n, (∫ ω, u i ω * ‖U i ω‖ ^ 2 ∂μ) / (a + i) ^ 2 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hi i).div_const _]
    simp_rw [integral_div]
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
    ((integrable_finsetSum _ fun i _ => (hi i).div_const _).const_mul r) (ae_of_all _ h1)).trans ?_
  rw [h2]
  refine (mul_le_mul_of_nonneg_left (h.sum_overlap_le hr h0 hstart hβ hτ hn hrn) hr0).trans_eq ?_
  ring

 
theorem integral_sq_sum_early_le {l θ C : ℝ} {n₀ : ℕ} (h : BudgetedRecursion μ ℱ a κ β m u g ζ U)
    (hr : BudgetRegime a κ l θ m n₀) (h0 : MemLp (U 0) 2 μ)
    (hstart : ∫ ω, ‖U n₀ ω‖ ^ 2 ∂μ ≤ C * (a + n₀)) (hβ : 2 * β ^ 2 ≤ (1 - θ) * C) {q : ℕ}
    (hq : n₀ ≤ q) :
    ∫ ω, (∑ i ∈ Ico n₀ q, u i ω * (‖U i ω‖ / (a + i))) ^ 2 ∂μ ≤ 27 * C * (a + q) := by
  have ha := hr.pos
  have hU (j : ℕ) : MemLp (U j) 2 μ := h.memLp ha hr.drift_nonneg h0 j
  have hC : 0 ≤ C := by
    have h1 := hr.share_lt_one
    by_contra hc
    nlinarith [sq_nonneg β]
  have hlarge : 1 ≤ a + n₀ := by
    have h1 := hr.large
    have h2 := hr.share_nonneg
    have h3 := hr.mass_pos n₀
    nlinarith
  have hi (i : ℕ) : Integrable (fun ω => √(a + i) * (u i ω * (‖U i ω‖ / (a + i))) ^ 2) μ :=
    (h.memLp_overlap (hU i)).integrable_sq.const_mul _
  have hsum := sum_inv_sqrt_le hlarge hq
  have h1 (ω : Ω) : (∑ i ∈ Ico n₀ q, u i ω * (‖U i ω‖ / (a + i))) ^ 2 ≤
      3 * √(a + q) * ∑ i ∈ Ico n₀ q, √(a + i) * (u i ω * (‖U i ω‖ / (a + i))) ^ 2 := by
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (Ico n₀ q) (f := fun i => (√(a + i))⁻¹)
      (g := fun i => √(a + i) * (u i ω * (‖U i ω‖ / (a + i))) ^ 2) (fun i _ => by positivity)
      (fun i _ => by positivity) (fun i _ => le_of_eq ?_)).trans
      (mul_le_mul_of_nonneg_right hsum (sum_nonneg fun i _ => by positivity))
    have h2 : √(a + i) ≠ 0 := (Real.sqrt_pos.2 (hr.mass_pos i)).ne'
    rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  have h2 (i : ℕ) (hi1 : i ∈ Ico n₀ q) :
      ∫ ω, √(a + i) * (u i ω * (‖U i ω‖ / (a + i))) ^ 2 ∂μ ≤ 3 * C * (√(a + i))⁻¹ := by
    have hc := hr.mass_pos i
    have h3 := h.second_moment_le hr h0 hstart hβ (mem_Ico.mp hi1).1
    have h4 : ∫ ω, (u i ω * (‖U i ω‖ / (a + i))) ^ 2 ∂μ ≤ 3 * C * (a + i) / (a + i) ^ 2 := by
      refine le_trans (integral_mono (h.memLp_overlap (hU i)).integrable_sq
        ((hU i).norm.integrable_sq.div_const ((a + i) ^ 2)) fun ω => ?_) ?_
      · beta_reduce
        rw [mul_pow, div_pow]
        exact mul_le_of_le_one_left (by positivity)
          (pow_le_one₀ (h.weight_nonneg i ω) (h.weight_le_one i ω))
      · rw [integral_div]
        exact div_le_div_of_nonneg_right h3 (sq_nonneg _)
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)).trans_eq ?_
    have h5 : a + i = √(a + i) ^ 2 := (Real.sq_sqrt hc.le).symm
    have h6 : √(a + i) ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    generalize √(a + i) = s at h5 h6 ⊢
    rw [h5]
    field_simp
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
    ((integrable_finsetSum _ fun i _ => hi i).const_mul _) (ae_of_all _ h1)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  have h3 := (sum_le_sum h2).trans_eq (mul_sum _ _ _).symm
  have h4 := h3.trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hC))
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  have h5 : √(a + q) * √(a + q) = a + q := Real.mul_self_sqrt (hr.mass_pos q).le
  linear_combination (27 * C) * h5



theorem integral_sq_sum_le {l θ C b : ℝ} {n₀ : ℕ} (h : BudgetedRecursion μ ℱ a κ β m u g ζ U)
    (hr : BudgetRegime a κ l θ m n₀) (h0 : MemLp (U 0) 2 μ)
    (hstart : ∫ ω, ‖U n₀ ω‖ ^ 2 ∂μ ≤ C * (a + n₀)) (hβ : 2 * β ^ 2 ≤ (1 - θ) * C)
    (hb : ∀ i < n₀, ∀ ω, ‖U i ω‖ ≤ b * (a + i)) {r : ℝ} {n : ℕ} (hrn : ∀ ω, spent u n ω ≤ r) :
    ∫ ω, (∑ i ∈ range n, u i ω * (‖U i ω‖ / (a + i))) ^ 2 ∂μ ≤
      3 * (b ^ 2 * n₀ ^ 2 + 27 * C * (a + n₀ + 1 + r) + 3 * r * (C + β ^ 2)) := by
  have ha := hr.pos
  have hU (j : ℕ) : MemLp (U j) 2 μ := h.memLp ha hr.drift_nonneg h0 j
  have hC : 0 ≤ C := by
    have h1 := hr.share_lt_one
    by_contra hc
    nlinarith [sq_nonneg β]
  have hr0 : 0 ≤ r := by
    obtain ⟨ω⟩ := (μ.nonempty_of_neZero : Nonempty Ω)
    exact (h.spent_nonneg n ω).trans (hrn ω)
  have hinit (s : Finset ℕ) (hs : s ⊆ range n₀) (ω : Ω) :
      (∑ i ∈ s, u i ω * (‖U i ω‖ / (a + i))) ^ 2 ≤ b ^ 2 * n₀ ^ 2 := by
    have h1 (i : ℕ) (hi : i ∈ range n₀) : u i ω * (‖U i ω‖ / (a + i)) ≤ b := by
      have h2 : ‖U i ω‖ / (a + i) ≤ b := by
        rw [div_le_iff₀ (hr.mass_pos i)]
        exact hb i (mem_range.mp hi) ω
      exact (mul_le_of_le_one_left (div_nonneg (norm_nonneg _) (hr.mass_pos i).le)
        (h.weight_le_one i ω)).trans h2
    have h3 (i : ℕ) : 0 ≤ u i ω * (‖U i ω‖ / (a + i)) :=
      mul_nonneg (h.weight_nonneg i ω) (div_nonneg (norm_nonneg _) (hr.mass_pos i).le)
    have h4 : ∑ i ∈ s, u i ω * (‖U i ω‖ / (a + i)) ≤ n₀ * b := by
      refine (sum_le_sum_of_subset_of_nonneg hs fun i _ _ => h3 i).trans ?_
      simpa using sum_le_sum h1
    rw [← mul_pow, mul_comm b]
    exact pow_le_pow_left₀ (sum_nonneg fun i _ => h3 i) h4 2
  rcases le_total n n₀ with hn | hn
  · have h1 := integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun ω => sq_nonneg _)
      (integrable_const (b ^ 2 * (n₀ : ℝ) ^ 2)) (ae_of_all _ (hinit (range n) (range_mono hn)))
    rw [integral_const, probReal_univ, one_smul] at h1
    have h2 : 0 ≤ C * (a + n₀ + 1 + r) := by positivity
    have h3 : 0 ≤ r * (C + β ^ 2) := by positivity
    have h4 : 0 ≤ b ^ 2 * (n₀ : ℝ) ^ 2 := by positivity
    linarith
  · set r' := min r n with hr'
    have hr'0 : 0 ≤ r' := le_min hr0 (Nat.cast_nonneg n)
    have hrn' (ω : Ω) : spent u n ω ≤ r' := by
      refine le_min (hrn ω) ?_
      have h1 := sum_le_sum fun i (_ : i ∈ range n) => h.weight_le_one i ω
      simpa [spent] using h1
    set q := max n₀ ⌈r'⌉₊ with hq
    have hq1 : n₀ ≤ q := le_max_left _ _
    have hq2 : q ≤ n := max_le hn (Nat.ceil_le.2 (min_le_right _ _))
    have hq3 : r' ≤ q := (Nat.le_ceil r').trans (by exact_mod_cast le_max_right n₀ ⌈r'⌉₊)
    have hq4 : (q : ℝ) ≤ n₀ + (r' + 1) := by
      rw [hq, Nat.cast_max]
      exact max_le (by linarith)
        (by linarith [Nat.ceil_lt_add_one hr'0, Nat.cast_nonneg (α := ℝ) n₀])
    have hsplit (ω : Ω) : ∑ i ∈ range n, u i ω * (‖U i ω‖ / (a + i)) =
        ∑ i ∈ range n₀, u i ω * (‖U i ω‖ / (a + i)) +
          ∑ i ∈ Ico n₀ q, u i ω * (‖U i ω‖ / (a + i)) +
            ∑ i ∈ Ico q n, u i ω * (‖U i ω‖ / (a + i)) := by
      rw [sum_range_add_sum_Ico _ hq1, sum_range_add_sum_Ico _ hq2]
    have hm (s : Finset ℕ) : MemLp (fun ω => ∑ i ∈ s, u i ω * (‖U i ω‖ / (a + i))) 2 μ :=
      memLp_finsetSum _ fun i _ => h.memLp_overlap (hU i)
    have h1 (ω : Ω) : (∑ i ∈ range n, u i ω * (‖U i ω‖ / (a + i))) ^ 2 ≤
        3 * ((∑ i ∈ range n₀, u i ω * (‖U i ω‖ / (a + i))) ^ 2 +
          (∑ i ∈ Ico n₀ q, u i ω * (‖U i ω‖ / (a + i))) ^ 2 +
            (∑ i ∈ Ico q n, u i ω * (‖U i ω‖ / (a + i))) ^ 2) := by
      rw [hsplit ω]
      exact add_sq_three_le _ _ _
    have h2 := h.integral_sq_sum_early_le hr h0 hstart hβ hq1
    have h3 := h.integral_sq_sum_late_le hr h0 hstart hβ hq1 hq2 hrn'
    have h4 := integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun ω => sq_nonneg _)
      (integrable_const (b ^ 2 * (n₀ : ℝ) ^ 2)) (ae_of_all _ (hinit (range n₀) subset_rfl))
    rw [integral_const, probReal_univ, one_smul] at h4
    have hi12 : Integrable (fun ω => (∑ i ∈ range n₀, u i ω * (‖U i ω‖ / (a + i))) ^ 2 +
        (∑ i ∈ Ico n₀ q, u i ω * (‖U i ω‖ / (a + i))) ^ 2) μ :=
      (hm _).integrable_sq.add (hm _).integrable_sq
    have hi3 : Integrable (fun ω => (∑ i ∈ range n₀, u i ω * (‖U i ω‖ / (a + i))) ^ 2 +
        (∑ i ∈ Ico n₀ q, u i ω * (‖U i ω‖ / (a + i))) ^ 2 +
          (∑ i ∈ Ico q n, u i ω * (‖U i ω‖ / (a + i))) ^ 2) μ :=
      hi12.add (hm _).integrable_sq
    refine (integral_mono (hm _).integrable_sq (hi3.const_mul 3) h1).trans ?_
    rw [integral_const_mul, integral_add hi12 (hm _).integrable_sq,
      integral_add (hm _).integrable_sq (hm _).integrable_sq]
    have hrr : r' ≤ r := min_le_left _ _
    have h5 : 3 * r' ^ 2 * (C + β ^ 2) / (a + q) ≤ 3 * r * (C + β ^ 2) := by
      rw [div_le_iff₀ (hr.mass_pos q)]
      have h6 : r' ^ 2 ≤ r * (a + q) := by nlinarith
      have h7 : 0 ≤ C + β ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h6 h7]
    have h6 : 27 * C * (a + q) ≤ 27 * C * (a + n₀ + 1 + r) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

end BudgetedRecursion

end CovarianceLoss.Intervention
