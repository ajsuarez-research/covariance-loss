import CovarianceLoss.Intervention.FutureLoss



















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.Intervention CovarianceLoss.JointPath
open scoped Topology

universe u

section Series

 
def iciEquiv (n : ℕ) : ℕ ≃ Set.Ici n where
  toFun k := ⟨n + k, Nat.le_add_right n k⟩
  invFun i := i.1 - n
  left_inv k := Nat.add_sub_cancel_left n k
  right_inv i := Subtype.ext (Nat.add_sub_cancel' i.2)

variable {v : ℕ → ℝ} {a ε : ℝ} {n : ℕ}



theorem mul_tsum_ici_le (ha : 0 ≤ a) (hε : 0 ≤ ε) (h0 : ∀ i, 0 ≤ v i)
    (hv : ∀ K : ℕ, ∑ k ∈ range K, v (n + k) ≤ ε * (a + n + K)) :
    Summable (fun i : Set.Ici n => v i / ((a + (i : ℕ) + 1) * (a + (i : ℕ) + 2))) ∧
      n * ∑' i : Set.Ici n, v i / ((a + (i : ℕ) + 1) * (a + (i : ℕ) + 2)) ≤ 2 * ε := by
  have hs : 0 ≤ a + n := by positivity
  obtain ⟨h1, h2⟩ := summable_div_of_sum_le hs hε (fun k => h0 (n + k)) hv
  have h3 (k : ℕ) : v (iciEquiv n k) / ((a + (iciEquiv n k : ℕ) + 1) * (a + (iciEquiv n k : ℕ) + 2))
      = v (n + k) / ((a + n + k + 1) * (a + n + k + 2)) := by
    simp only [iciEquiv, Equiv.coe_fn_mk, Nat.cast_add, ← add_assoc]
  constructor
  · refine (iciEquiv n).summable_iff.1 ?_
    exact h1.congr fun k => (h3 k).symm
  · rw [← (iciEquiv n).tsum_eq, tsum_congr h3]
    refine (mul_le_mul_of_nonneg_left h2 n.cast_nonneg).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

 
theorem mul_tsum_ici_sq_le (ha : 0 ≤ a) (hε : 0 ≤ ε) (h0 : ∀ i, 0 ≤ v i)
    (hv : ∀ K : ℕ, ∑ k ∈ range K, v (n + k) ≤ ε * (a + n + K)) :
    Summable (fun i : Set.Ici n => v i / (a + (i : ℕ) + 1) ^ 2) ∧
      n * ∑' i : Set.Ici n, v i / (a + (i : ℕ) + 1) ^ 2 ≤ 4 * ε := by
  obtain ⟨h1, h2⟩ := mul_tsum_ici_le ha hε h0 hv
  have h3 (i : Set.Ici n) := div_sq_le (h0 i) ha i
  have h4 := Summable.of_nonneg_of_le (fun i : Set.Ici n => div_nonneg (h0 i) (sq_nonneg _)) h3
    (h1.mul_left 2)
  refine ⟨h4, ?_⟩
  have h5 := h4.tsum_le_tsum h3 (h1.mul_left 2)
  rw [tsum_mul_left] at h5
  linarith [mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) n)]

 
theorem sum_le_of_le_one (ha : 0 ≤ a) (h1 : ∀ i, v i ≤ 1) (K : ℕ) :
    ∑ k ∈ range K, v (n + k) ≤ 1 * (a + n + K) := by
  have h := sum_le_card_nsmul (range K) (fun k => v (n + k)) 1 fun k _ => h1 (n + k)
  rw [card_range, nsmul_one] at h
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end Series

section Budget

variable {m : ℕ → ℝ} {a : ℝ}

 
theorem bddAbove_budget (ha : 0 ≤ a) (h0 : ∀ t, 0 ≤ m t)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) {n : ℕ} (hn : 1 ≤ n) :
    BddAbove (Set.range fun t : Set.Ici n => m t / (a + (t : ℕ))) := by
  obtain ⟨C, hC⟩ := hmn.bddAbove_range
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  have ht : (0 : ℝ) < (t : ℕ) := by exact_mod_cast hn.trans t.2
  exact (div_le_div_of_nonneg_left (h0 t) ht (by linarith)).trans (hC ⟨t, rfl⟩)

 
theorem budget_le_iSup (ha : 0 ≤ a) (h0 : ∀ t, 0 ≤ m t)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (hj : n ≤ j) :
    m j ≤ (⨆ t : Set.Ici n, m t / (a + (t : ℕ))) * (a + j) := by
  have hp : 0 < a + j := by
    have : (0 : ℝ) < j := by exact_mod_cast hn.trans hj
    linarith
  exact (div_le_iff₀ hp).1 (le_ciSup (bddAbove_budget ha h0 hmn hn) (⟨j, hj⟩ : Set.Ici n))

theorem iSup_budget_nonneg (ha : 0 ≤ a) (h0 : ∀ t, 0 ≤ m t) (n : ℕ) :
    0 ≤ ⨆ t : Set.Ici n, m t / (a + (t : ℕ)) :=
  Real.iSup_nonneg fun t => div_nonneg (h0 t) (by positivity)

 
theorem tendsto_iSup_budget (ha : 0 ≤ a) (h0 : ∀ t, 0 ≤ m t)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ⨆ t : Set.Ici n, m t / (a + (t : ℕ))) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_budget_le hmn ha (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (iSup_budget_nonneg ha h0 n)]
  refine (Real.iSup_le (fun t => ?_) (half_pos hε).le).trans_lt (half_lt_self hε)
  exact div_le_of_le_mul₀ (by positivity) (half_pos hε).le (hN n hn t t.2)

 
theorem tendsto_iSup_of_le_budget (ha : 0 ≤ a) (h0 : ∀ t, 0 ≤ m t)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) {ι : ℕ → Type*} {f : ∀ n, ι n → ℝ} {c : ℝ}
    (hf : ∀ n i, 0 ≤ f n i)
    (h : ∀ n, 1 ≤ n → ⨆ i, f n i ≤ c * ⨆ t : Set.Ici n, m t / (a + (t : ℕ))) :
    Tendsto (fun n => ⨆ i, f n i) atTop (𝓝 0) := by
  have h1 := (tendsto_iSup_budget ha h0 hmn).const_mul c
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun n => Real.iSup_nonneg (hf n)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn using h n hn

end Budget

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} (M : Mixture R)
  {m : ℕ → ℝ}

theorem budget_nonneg {M : Mixture R} (hm : M.WithinBudget m) (t : ℕ) : 0 ≤ m t := by
  have := nonempty_of_isProbabilityMeasure (R.opinion 0 finZeroElim)
  exact hm.nonneg t

 
theorem sum_weight_le (hm : M.WithinBudget m) {ε : ℝ} {n : ℕ}
    (h : ∀ j, n ≤ j → m j ≤ ε * (a + j)) (ω : ℕ → E) (K : ℕ) :
    ∑ k ∈ range K, M.weight (n + k) (samplePrefix (n + k) ω) ≤ ε * (a + n + K) := by
  have h1 := (hm (n + K) (samplePrefix (n + K) ω)).trans (h (n + K) (Nat.le_add_right n K))
  rw [M.used_samplePrefix, sum_range_add, ← M.used_samplePrefix, Nat.cast_add, ← add_assoc] at h1
  linarith [M.used_nonneg n (samplePrefix n ω)]

 
theorem sum_expected_weight_le (hm : M.WithinBudget m) {ε : ℝ} {n : ℕ}
    (h : ∀ j, n ≤ j → m j ≤ ε * (a + j)) (x : Fin n → E) (K : ℕ) :
    ∑ k ∈ range K, ∫ y, M.weight (n + k) (samplePrefix (n + k) (joinedPath x y))
      ∂(continuation (R.future n) x) ≤ ε * (a + n + K) := by
  have h1 := (M.sum_integral_futureWeight_le hm n x K).trans (h (n + K) (Nat.le_add_right n K))
  rw [Nat.cast_add, ← add_assoc] at h1
  simpa only [Mixture.futureWeight, Mixture.samplePrefix_joinedPath] using h1

theorem expected_weight_nonneg {n : ℕ} (x : Fin n → E) (i : ℕ) :
    0 ≤ ∫ y, M.weight i (samplePrefix i (joinedPath x y)) ∂(continuation (R.future n) x) :=
  integral_nonneg fun _ => M.weight_nonneg i _

theorem expected_weight_le_one {n : ℕ} (x : Fin n → E) (i : ℕ) :
    ∫ y, M.weight i (samplePrefix i (joinedPath x y)) ∂(continuation (R.future n) x) ≤ 1 := by
  have h := integral_mono_of_nonneg (μ := continuation (R.future n) x)
    (ae_of_all _ fun y => M.weight_nonneg i (samplePrefix i (joinedPath x y)))
    (integrable_const (1 : ℝ)) (ae_of_all _ fun y => M.weight_le_one i _)
  rwa [integral_const, probReal_univ, one_smul] at h

section Occupation

 
theorem occupation_finite (ha : 0 ≤ a) (n : ℕ) :
    (∀ ω : ℕ → E, Summable fun i : Set.Ici n =>
      M.weight i (samplePrefix i ω) / ((a + (i : ℕ) + 1) * (a + (i : ℕ) + 2))) ∧
    BddAbove (Set.range fun ω : ℕ → E => (n : ℝ) * ∑' i : Set.Ici n,
      M.weight i (samplePrefix i ω) / ((a + (i : ℕ) + 1) * (a + (i : ℕ) + 2))) := by
  have h (ω : ℕ → E) := mul_tsum_ici_le (n := n) ha zero_le_one
    (fun i => M.weight_nonneg i (samplePrefix i ω))
    (sum_le_of_le_one ha fun i => M.weight_le_one i (samplePrefix i ω))
  exact ⟨fun ω => (h ω).1, ⟨2 * 1, by rintro _ ⟨ω, rfl⟩; exact (h ω).2⟩⟩



theorem iSup_occupation_le (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (n : ℕ) (hn : 1 ≤ n) :
    ⨆ ω : ℕ → E, (n : ℝ) * ∑' i : Set.Ici n,
        M.weight i (samplePrefix i ω) / ((a + (i : ℕ) + 1) * (a + (i : ℕ) + 2)) ≤
      2 * ⨆ t : Set.Ici n, m t / (a + (t : ℕ)) := by
  have h0 := iSup_budget_nonneg ha (budget_nonneg hm) n
  refine Real.iSup_le (fun ω => ?_) (mul_nonneg zero_le_two h0)
  exact (mul_tsum_ici_le ha h0 (fun i => M.weight_nonneg i (samplePrefix i ω))
    (sum_weight_le M hm (budget_le_iSup ha (budget_nonneg hm) hmn hn) ω)).2

 
theorem tendsto_iSup_occupation (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ⨆ ω : ℕ → E, (n : ℝ) * ∑' i : Set.Ici n,
      M.weight i (samplePrefix i ω) / ((a + (i : ℕ) + 1) * (a + (i : ℕ) + 2))) atTop (𝓝 0) :=
  tendsto_iSup_of_le_budget ha (budget_nonneg hm) hmn (fun n ω => mul_nonneg n.cast_nonneg
    (tsum_nonneg fun i => div_nonneg (M.weight_nonneg _ _) (by positivity)))
    (iSup_occupation_le M ha hm hmn)

end Occupation

section SquareDenominator

 
theorem occupation_sq_finite (ha : 0 ≤ a) (n : ℕ) :
    (∀ ω : ℕ → E, Summable fun i : Set.Ici n =>
      M.weight i (samplePrefix i ω) / (a + (i : ℕ) + 1) ^ 2) ∧
    BddAbove (Set.range fun ω : ℕ → E => (n : ℝ) * ∑' i : Set.Ici n,
      M.weight i (samplePrefix i ω) / (a + (i : ℕ) + 1) ^ 2) := by
  have h (ω : ℕ → E) := mul_tsum_ici_sq_le (n := n) ha zero_le_one
    (fun i => M.weight_nonneg i (samplePrefix i ω))
    (sum_le_of_le_one ha fun i => M.weight_le_one i (samplePrefix i ω))
  exact ⟨fun ω => (h ω).1, ⟨4 * 1, by rintro _ ⟨ω, rfl⟩; exact (h ω).2⟩⟩

theorem iSup_occupation_sq_le (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (n : ℕ) (hn : 1 ≤ n) :
    ⨆ ω : ℕ → E, (n : ℝ) * ∑' i : Set.Ici n,
        M.weight i (samplePrefix i ω) / (a + (i : ℕ) + 1) ^ 2 ≤
      4 * ⨆ t : Set.Ici n, m t / (a + (t : ℕ)) := by
  have h0 := iSup_budget_nonneg ha (budget_nonneg hm) n
  refine Real.iSup_le (fun ω => ?_) (mul_nonneg zero_le_four h0)
  exact (mul_tsum_ici_sq_le ha h0 (fun i => M.weight_nonneg i (samplePrefix i ω))
    (sum_weight_le M hm (budget_le_iSup ha (budget_nonneg hm) hmn hn) ω)).2

 
theorem tendsto_iSup_occupation_sq (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ⨆ ω : ℕ → E, (n : ℝ) * ∑' i : Set.Ici n,
      M.weight i (samplePrefix i ω) / (a + (i : ℕ) + 1) ^ 2) atTop (𝓝 0) :=
  tendsto_iSup_of_le_budget ha (budget_nonneg hm) hmn (fun n _ => mul_nonneg n.cast_nonneg
    (tsum_nonneg fun _ => div_nonneg (M.weight_nonneg _ _) (sq_nonneg _)))
    (iSup_occupation_sq_le M ha hm hmn)

end SquareDenominator

section Expected

 
theorem expected_occupation_finite (ha : 0 ≤ a) (n : ℕ) :
    (∀ x : Fin n → E, Summable fun i : Set.Ici n =>
      (∫ y, M.weight i (samplePrefix i (joinedPath x y)) ∂(continuation (R.future n) x)) /
        (a + (i : ℕ) + 1) ^ 2) ∧
    BddAbove (Set.range fun x : Fin n → E => (n : ℝ) * ∑' i : Set.Ici n,
      (∫ y, M.weight i (samplePrefix i (joinedPath x y)) ∂(continuation (R.future n) x)) /
        (a + (i : ℕ) + 1) ^ 2) := by
  have h (x : Fin n → E) := mul_tsum_ici_sq_le (n := n) ha zero_le_one (expected_weight_nonneg M x)
    (sum_le_of_le_one ha (expected_weight_le_one M x))
  exact ⟨fun x => (h x).1, ⟨4 * 1, by rintro _ ⟨x, rfl⟩; exact (h x).2⟩⟩

theorem iSup_expected_occupation_le (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (n : ℕ) (hn : 1 ≤ n) :
    ⨆ x : Fin n → E, (n : ℝ) * ∑' i : Set.Ici n,
        (∫ y, M.weight i (samplePrefix i (joinedPath x y)) ∂(continuation (R.future n) x)) /
          (a + (i : ℕ) + 1) ^ 2 ≤
      4 * ⨆ t : Set.Ici n, m t / (a + (t : ℕ)) := by
  have h0 := iSup_budget_nonneg ha (budget_nonneg hm) n
  refine Real.iSup_le (fun x => ?_) (mul_nonneg zero_le_four h0)
  exact (mul_tsum_ici_sq_le ha h0 (expected_weight_nonneg M x)
    (sum_expected_weight_le M hm (budget_le_iSup ha (budget_nonneg hm) hmn hn) x)).2



theorem tendsto_iSup_expected_occupation (ha : 0 ≤ a) (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ⨆ x : Fin n → E, (n : ℝ) * ∑' i : Set.Ici n,
      (∫ y, M.weight i (samplePrefix i (joinedPath x y)) ∂(continuation (R.future n) x)) /
        (a + (i : ℕ) + 1) ^ 2) atTop (𝓝 0) :=
  tendsto_iSup_of_le_budget ha (budget_nonneg hm) hmn (fun n x => mul_nonneg n.cast_nonneg
    (tsum_nonneg fun i => div_nonneg (expected_weight_nonneg M x i) (sq_nonneg _)))
    (iSup_expected_occupation_le M ha hm hmn)

end Expected

end CovarianceLoss.PrintedSteps
