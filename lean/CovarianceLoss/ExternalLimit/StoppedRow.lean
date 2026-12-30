import CovarianceLoss.ExternalLimit.ConditionedRow


















namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset GaussianInterval
open scoped Topology ENNReal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}

 
def stopSet (V : ℕ → Ω → ℝ) (j : ℕ) (M : ℝ) (i : ℕ) : Set Ω :=
  {ω | ∑ l ∈ Ico j (i + 1), V l ω ≤ M}



noncomputable def stopInc (y V : ℕ → Ω → ℝ) (j : ℕ) (M : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  if j ≤ i then (stopSet V j M i).indicator (y i) ω else 0

 
noncomputable def stopSum (y V : ℕ → Ω → ℝ) (j : ℕ) (M : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range k, stopInc y V j M i ω

section Algebra

variable {y V : ℕ → Ω → ℝ} {j i : ℕ}

theorem stopInc_of_le (M : ℝ) (h : j ≤ i) :
    stopInc y V j M i = (stopSet V j M i).indicator (y i) := by
  funext ω
  rw [stopInc, ite_eq_left h]

theorem stopInc_of_lt (M : ℝ) (h : i < j) : stopInc y V j M i = 0 := by
  funext ω
  rw [stopInc, ite_eq_right (not_le.2 h)]
  rfl

theorem abs_stopInc_le (M : ℝ) (ω : Ω) : |stopInc y V j M i ω| ≤ |y i ω| := by
  rw [stopInc]
  split_ifs
  · by_cases hω : ω ∈ stopSet V j M i
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, abs_zero]
      exact abs_nonneg _
  · rw [abs_zero]
    exact abs_nonneg _

theorem stopInc_sq (M : ℝ) (ω : Ω) :
    stopInc y V j M i ω ^ 2 = stopInc (fun i ω => y i ω ^ 2) V j M i ω := by
  rw [stopInc, stopInc]
  split_ifs
  · by_cases hω : ω ∈ stopSet V j M i
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
      exact zero_pow two_ne_zero
  · exact zero_pow two_ne_zero

theorem stopInc_nonneg (hy : ∀ i ω, 0 ≤ y i ω) (M : ℝ) (ω : Ω) : 0 ≤ stopInc y V j M i ω := by
  rw [stopInc]
  split_ifs
  · exact Set.indicator_nonneg (fun _ _ => hy i _) _
  · exact le_rfl

theorem stopSum_nonneg (hy : ∀ i ω, 0 ≤ y i ω) (M : ℝ) (k : ℕ) (ω : Ω) :
    0 ≤ stopSum y V j M k ω :=
  sum_nonneg fun _ _ => stopInc_nonneg hy M ω

theorem stopSum_succ_sub (M : ℝ) (k : ℕ) (ω : Ω) :
    stopSum y V j M (k + 1) ω - stopSum y V j M k ω = stopInc y V j M k ω := by
  rw [stopSum, stopSum, sum_range_succ, add_sub_cancel_left]

theorem stopSum_eq_sum_Ico (M : ℝ) (k : ℕ) (ω : Ω) :
    stopSum y V j M k ω = ∑ i ∈ Ico j k, (stopSet V j M i).indicator (y i) ω := by
  simp only [stopSum, stopInc]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_range, mem_Ico]
  omega

 
theorem stopSum_le (hV0 : ∀ i ω, 0 ≤ V i ω) (j : ℕ) {M : ℝ} (hM : 0 ≤ M) (k : ℕ) (ω : Ω) :
    stopSum V V j M k ω ≤ M := by
  induction k with
  | zero =>
    rw [stopSum, range_zero, sum_empty]
    exact hM
  | succ k ih =>
    by_cases h : j ≤ k ∧ ω ∈ stopSet V j M k
    · have h1 : stopSum V V j M (k + 1) ω ≤ ∑ i ∈ Ico j (k + 1), V i ω := by
        rw [stopSum_eq_sum_Ico]
        refine sum_le_sum fun i _ => ?_
        by_cases hω : ω ∈ stopSet V j M i
        · rw [Set.indicator_of_mem hω]
        · rw [Set.indicator_of_notMem hω]
          exact hV0 i ω
      exact h1.trans h.2
    · have h2 : stopInc V V j M k ω = 0 := by
        rw [stopInc]
        split_ifs with hjk
        · exact Set.indicator_of_notMem (fun hω => h ⟨hjk, hω⟩) _
        · rfl
      rw [stopSum, sum_range_succ, h2, add_zero]
      exact ih

 
theorem stopSum_eq_sub (hV0 : ∀ i ω, 0 ≤ V i ω) {n : ℕ} (hjn : j ≤ n) {M : ℝ} {ω : Ω}
    (hM : ∑ k ∈ range n, V k ω ≤ M) :
    stopSum y V j M n ω = ∑ k ∈ range n, y k ω - ∑ k ∈ range j, y k ω := by
  rw [stopSum_eq_sum_Ico, ← sum_Ico_eq_sub _ hjn]
  refine sum_congr rfl fun i hi => Set.indicator_of_mem ?_ _
  change ∑ l ∈ Ico j (i + 1), V l ω ≤ M
  refine (sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => hV0 l ω).trans hM
  have h1 := (mem_Ico.1 hl).2
  have h2 := (mem_Ico.1 hi).2
  exact mem_range.2 (by omega)

end Algebra

section Measurable

variable {y V : ℕ → Ω → ℝ} {K : ℕ}

theorem measurableSet_stopSet (hV : ∀ k < K, StronglyMeasurable[ℱ k] (V k)) (j : ℕ) (M : ℝ)
    {i : ℕ} (hi : i < K) : MeasurableSet[ℱ i] (stopSet V j M i) := by
  have h : StronglyMeasurable[ℱ i] fun ω => ∑ l ∈ Ico j (i + 1), V l ω :=
    Finset.stronglyMeasurable_fun_sum _ fun l hl =>
      (hV l (by have := (mem_Ico.1 hl).2; omega)).mono
        (ℱ.mono (by have := (mem_Ico.1 hl).2; omega))
  exact measurableSet_le h.measurable measurable_const

theorem stronglyMeasurable_stopInc (hV : ∀ k < K, StronglyMeasurable[ℱ k] (V k)) (j : ℕ) (M : ℝ)
    {i : ℕ} (hi : i < K) {m : MeasurableSpace Ω} (hm : ℱ i ≤ m)
    (hy : StronglyMeasurable[m] (y i)) : StronglyMeasurable[m] (stopInc y V j M i) := by
  rcases le_or_gt j i with h | h
  · rw [stopInc_of_le M h]
    exact hy.indicator (hm _ (measurableSet_stopSet hV j M hi))
  · rw [stopInc_of_lt M h]
    exact stronglyMeasurable_zero

end Measurable

variable [IsProbabilityMeasure μ] {x V : ℕ → Ω → ℝ} {b : ℝ} {K : ℕ}



theorem martingaleRow_stopSum (j : ℕ) (M : ℝ)
    (hx : ∀ k < K, StronglyMeasurable[ℱ (k + 1)] (x k)) (hb : ∀ k < K, ∀ᵐ ω ∂μ, |x k ω| ≤ b)
    (hc : ∀ k < K, μ[x k | ℱ k] =ᵐ[μ] 0) (hVm : ∀ k < K, StronglyMeasurable[ℱ k] (V k))
    (hV : ∀ k < K, μ[fun ω => x k ω ^ 2 | ℱ k] =ᵐ[μ] V k) :
    MartingaleRow μ ℱ (stopSum x V j M) (stopInc V V j M) b K := by
  have hxi (k : ℕ) (hk : k < K) : MemLp (x k) 2 μ :=
    MemLp.of_bound ((hx k hk).mono (ℱ.le _)).aestronglyMeasurable b (hb k hk)
  refine ⟨.of_forall fun ω => by rw [stopSum, range_zero, sum_empty], fun k hk => ?_,
    fun k hk => stronglyMeasurable_stopInc hVm j M hk le_rfl (hVm k hk), fun k hk => ?_,
    fun k hk => ?_, fun k hk => ?_⟩
  · exact Finset.stronglyMeasurable_fun_sum _ fun i hi =>
      stronglyMeasurable_stopInc hVm j M ((mem_range.1 hi).trans_le hk)
        (ℱ.mono (mem_range.1 hi).le)
        ((hx i ((mem_range.1 hi).trans_le hk)).mono (ℱ.mono (mem_range.1 hi)))
  · filter_upwards [hb k hk] with ω hω
    rw [stopSum_succ_sub]
    exact (abs_stopInc_le M ω).trans hω
  · simp only [stopSum_succ_sub]
    rcases le_or_gt j k with h | h
    · have e : (fun ω => stopInc x V j M k ω) = (stopSet V j M k).indicator (x k) :=
        stopInc_of_le M h
      rw [e]
      refine (condExp_indicator ((hxi k hk).integrable one_le_two)
        (measurableSet_stopSet hVm j M hk)).trans ?_
      filter_upwards [hc k hk] with ω hω
      by_cases hmem : ω ∈ stopSet V j M k
      · rw [Set.indicator_of_mem hmem, hω]
      · rw [Set.indicator_of_notMem hmem, Pi.zero_apply]
    · have e : (fun ω => stopInc x V j M k ω) = 0 := stopInc_of_lt M h
      rw [e]
      exact .of_eq condExp_zero
  · simp only [stopSum_succ_sub, stopInc_sq]
    rcases le_or_gt j k with h | h
    · have e : (fun ω => stopInc (fun i ω => x i ω ^ 2) V j M k ω) =
          (stopSet V j M k).indicator fun ω => x k ω ^ 2 := stopInc_of_le M h
      rw [e, stopInc_of_le M h]
      refine (condExp_indicator (hxi k hk).integrable_sq
        (measurableSet_stopSet hVm j M hk)).trans ?_
      filter_upwards [hV k hk] with ω hω
      by_cases hmem : ω ∈ stopSet V j M k
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hω]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
    · have e : (fun ω => stopInc (fun i ω => x i ω ^ 2) V j M k ω) = 0 := stopInc_of_lt M h
      rw [e, stopInc_of_lt M h]
      exact .of_eq condExp_zero

 
theorem norm_setIntegral_cexp_stopSum_sub_le {M w : ℝ} {j : ℕ} {F : Set Ω}
    (hrow : MartingaleRow μ ℱ (stopSum x V j M) (stopInc V V j M) b K)
    (hV0 : ∀ i ω, 0 ≤ V i ω) (hb : 0 ≤ b) (hw : 0 ≤ w) (hwM : w ≤ M)
    (hF : MeasurableSet[ℱ j] F) (t : ℝ) :
    ‖∫ ω in F, Complex.exp ((t * stopSum x V j M K ω : ℝ) * Complex.I) ∂μ -
        (μ.real F : ℂ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ)‖ ≤
      Real.exp (t ^ 2 / 2 * M) * ((4 * |t| ^ 3 * b + t ^ 4 * b ^ 2 / 4) * M +
        t ^ 2 / 2 * ∫ ω in F, |stopSum V V j M K ω - w| ∂μ) := by
  have hM0 : 0 ≤ M := hw.trans hwM
  have hI0 : 0 ≤ ∫ ω in F, |stopSum V V j M K ω - w| ∂μ := integral_nonneg fun _ => abs_nonneg _
  have hR0 : 0 ≤ (4 * |t| ^ 3 * b + t ^ 4 * b ^ 2 / 4) * M := by positivity
  by_cases hF0 : μ F = 0
  · have h1 : ∫ ω in F, Complex.exp ((t * stopSum x V j M K ω : ℝ) * Complex.I) ∂μ = 0 :=
      setIntegral_measure_zero _ hF0
    have h2 : μ.real F = 0 := by rw [measureReal_def, hF0, ENNReal.toReal_zero]
    rw [h1, h2, Complex.ofReal_zero, zero_mul, sub_zero, norm_zero]
    positivity
  · have hrow' := martingaleRow_conditioned hrow hF hF0
      (fun k hk => .of_forall fun ω => by
        have h := stopSum_succ_sub (y := x) (V := V) (j := j) M k ω
        rw [stopInc_of_lt M hk, Pi.zero_apply, sub_eq_zero] at h
        exact h)
      (fun k hk => .of_forall fun ω => by rw [stopInc_of_lt M hk, Pi.zero_apply])
    have : IsProbabilityMeasure (cond μ F) := cond_isProbabilityMeasure hF0
    have h1 := hrow'.norm_integral_cexp_sub_le hb (M := M) (w := w)
      (.of_forall fun ω => stopSum_le hV0 j hM0 K ω) hw hwM t
    rw [integral_cond_eq, integral_cond_eq] at h1
    have hp : 0 < μ.real F := ENNReal.toReal_pos hF0 (measure_ne_top μ F)
    have hp1 : μ.real F ≤ 1 := measureReal_le_one
    have e : ∫ ω in F, Complex.exp ((t * stopSum x V j M K ω : ℝ) * Complex.I) ∂μ -
        (μ.real F : ℂ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ) =
          μ.real F • ((μ.real F)⁻¹ •
            ∫ ω in F, Complex.exp ((t * stopSum x V j M K ω : ℝ) * Complex.I) ∂μ -
              (Real.exp (-(t ^ 2 / 2 * w)) : ℂ)) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, Complex.real_smul]
    have h3 : μ.real F * ((μ.real F)⁻¹ * ∫ ω in F, |stopSum V V j M K ω - w| ∂μ) =
        ∫ ω in F, |stopSum V V j M K ω - w| ∂μ := by
      rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    rw [e, norm_smul, Real.norm_of_nonneg hp.le]
    calc μ.real F * ‖(μ.real F)⁻¹ •
            ∫ ω in F, Complex.exp ((t * stopSum x V j M K ω : ℝ) * Complex.I) ∂μ -
              (Real.exp (-(t ^ 2 / 2 * w)) : ℂ)‖
        ≤ μ.real F * (Real.exp (t ^ 2 / 2 * M) * ((4 * |t| ^ 3 * b + t ^ 4 * b ^ 2 / 4) * M +
            t ^ 2 / 2 * ((μ.real F)⁻¹ • ∫ ω in F, |stopSum V V j M K ω - w| ∂μ))) :=
          mul_le_mul_of_nonneg_left h1 hp.le
      _ = Real.exp (t ^ 2 / 2 * M) * (μ.real F * ((4 * |t| ^ 3 * b + t ^ 4 * b ^ 2 / 4) * M) +
            t ^ 2 / 2 * ∫ ω in F, |stopSum V V j M K ω - w| ∂μ) := by
          rw [smul_eq_mul]
          linear_combination (Real.exp (t ^ 2 / 2 * M) * (t ^ 2 / 2)) * h3
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          linarith [mul_le_of_le_one_left hR0 hp1]

end CovarianceLoss.ExternalLimit
