import CovarianceLoss.PredictiveCentering.AverageErrors





















namespace CovarianceLoss.PredictiveCentering

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.FixedKernel CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

 
noncomputable def predictionErrorSum (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ j ∈ range n, (Y j ω - (μ[Y j | 𝒢 j]) ω)



noncomputable def centeringError (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  (√(n : ℝ))⁻¹ * (∑ j ∈ range n, Y j ω - n * (μ[Y n | 𝒢 n]) ω)

 
noncomputable def centeringIncrement (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ) (j : ℕ)
    (ω : Ω) : ℝ :=
  Y j ω - (j + 1) * (μ[Y (j + 1) | 𝒢 (j + 1)]) ω + j * (μ[Y j | 𝒢 j]) ω



noncomputable def weightedRevision (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ) (j : ℕ)
    (ω : Ω) : ℝ :=
  (j + 1) * ((μ[Y (j + 1) | 𝒢 (j + 1)]) ω - (μ[Y j | 𝒢 j]) ω)

section Identities

variable (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ)

theorem centeringIncrement_eq (j : ℕ) (ω : Ω) : centeringIncrement μ 𝒢 Y j ω =
    Y j ω - (μ[Y j | 𝒢 j]) ω - weightedRevision μ 𝒢 Y j ω := by
  rw [centeringIncrement, weightedRevision]
  ring

 
theorem sum_weightedRevision (n : ℕ) (ω : Ω) : ∑ j ∈ range n, weightedRevision μ 𝒢 Y j ω =
    n * (μ[Y n | 𝒢 n]) ω - ∑ j ∈ range n, (μ[Y j | 𝒢 j]) ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, weightedRevision]
    push_cast
    ring

 
theorem centeringError_eq_sum (n : ℕ) (ω : Ω) : centeringError μ 𝒢 Y n ω =
    (√(n : ℝ))⁻¹ * ∑ j ∈ range n, centeringIncrement μ 𝒢 Y j ω := by
  simp only [centeringIncrement_eq]
  rw [centeringError, sum_sub_distrib, sum_sub_distrib, sum_weightedRevision]
  ring

 
theorem predictionErrorSum_sub (n : ℕ) (ω : Ω) :
    predictionErrorSum μ 𝒢 Y n ω - centeringError μ 𝒢 Y n ω =
      (√(n : ℝ))⁻¹ * ∑ j ∈ range n, weightedRevision μ 𝒢 Y j ω := by
  rw [predictionErrorSum, centeringError, sum_weightedRevision, sum_sub_distrib]
  ring

end Identities

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m₀} {Y : ℕ → Ω → ℝ}
  {U V W : Ω → ℝ}

section Increments

variable (h : IsAdaptedCid μ 𝒢 Y) (h2 : MemLp (Y 0) 2 μ)
include h h2

theorem memLp_observation (j : ℕ) : MemLp (Y j) 2 μ := (h.identDistrib j).memLp_iff.2 h2

theorem memLp_prediction (j : ℕ) : MemLp (μ[Y j | 𝒢 j]) 2 μ :=
  (memLp_observation h h2 j).condExp one_le_two

theorem memLp_predictionError (j : ℕ) : MemLp (fun ω => Y j ω - (μ[Y j | 𝒢 j]) ω) 2 μ :=
  (memLp_observation h h2 j).sub (memLp_prediction h h2 j)

theorem memLp_weightedRevision (j : ℕ) : MemLp (weightedRevision μ 𝒢 Y j) 2 μ :=
  ((memLp_prediction h h2 (j + 1)).sub (memLp_prediction h h2 j)).const_mul _

theorem memLp_centeringIncrement (j : ℕ) : MemLp (centeringIncrement μ 𝒢 Y j) 2 μ := by
  rw [funext (centeringIncrement_eq μ 𝒢 Y j)]
  exact (memLp_predictionError h h2 j).sub (memLp_weightedRevision h h2 j)

omit [IsProbabilityMeasure μ] h2 in
theorem stronglyMeasurable_predictionError (j : ℕ) :
    StronglyMeasurable[𝒢 (j + 1)] fun ω => Y j ω - (μ[Y j | 𝒢 j]) ω :=
  (h.adapted j).sub (stronglyMeasurable_condExp.mono (𝒢.mono j.le_succ))

omit [IsProbabilityMeasure μ] h h2 in
theorem stronglyMeasurable_weightedRevision (j : ℕ) :
    StronglyMeasurable[𝒢 (j + 1)] (weightedRevision μ 𝒢 Y j) :=
  (stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono (𝒢.mono j.le_succ))).const_mul _

omit [IsProbabilityMeasure μ] h2 in
theorem stronglyMeasurable_centeringIncrement (j : ℕ) :
    StronglyMeasurable[𝒢 (j + 1)] (centeringIncrement μ 𝒢 Y j) := by
  rw [funext (centeringIncrement_eq μ 𝒢 Y j)]
  exact (stronglyMeasurable_predictionError h j).sub (stronglyMeasurable_weightedRevision j)

theorem condExp_predictionError (j : ℕ) :
    μ[fun ω => Y j ω - (μ[Y j | 𝒢 j]) ω | 𝒢 j] =ᵐ[μ] 0 := by
  have h1 := condExp_sub ((memLp_observation h h2 j).integrable one_le_two)
    (integrable_condExp (m := 𝒢 j) (f := Y j) (μ := μ)) (𝒢 j)
  rw [condExp_of_stronglyMeasurable (𝒢.le j) stronglyMeasurable_condExp integrable_condExp,
    sub_self] at h1
  exact h1

 
theorem condExp_weightedRevision (j : ℕ) : μ[weightedRevision μ 𝒢 Y j | 𝒢 j] =ᵐ[μ] 0 := by
  have hM := h.martingale fun n => (memLp_observation h h2 n).integrable one_le_two
  have h1 := condExp_smul (μ := μ) ((j : ℝ) + 1) (μ[Y (j + 1) | 𝒢 (j + 1)] - μ[Y j | 𝒢 j]) (𝒢 j)
  have h3 := condExp_sub (hM.integrable (j + 1)) (hM.integrable j) (𝒢 j)
  have h4 : weightedRevision μ 𝒢 Y j =
      ((j : ℝ) + 1) • (μ[Y (j + 1) | 𝒢 (j + 1)] - μ[Y j | 𝒢 j]) := rfl
  rw [h4]
  filter_upwards [h1, h3, hM.condExp_ae_eq (Nat.le_succ j), hM.condExp_ae_eq (le_refl j)]
    with ω h5 h6 h7 h8
  rw [h5, Pi.smul_apply, h6, Pi.sub_apply, h7, h8, sub_self, smul_zero, Pi.zero_apply]

theorem condExp_centeringIncrement (j : ℕ) : μ[centeringIncrement μ 𝒢 Y j | 𝒢 j] =ᵐ[μ] 0 := by
  rw [funext (centeringIncrement_eq μ 𝒢 Y j)]
  have h1 := condExp_sub ((memLp_predictionError h h2 j).integrable one_le_two)
    ((memLp_weightedRevision h h2 j).integrable one_le_two) (𝒢 j)
  filter_upwards [h1, condExp_predictionError h h2 j, condExp_weightedRevision h h2 j]
    with ω h3 h4 h5
  refine h3.trans ?_
  rw [Pi.sub_apply, h4, h5]
  exact sub_self _

 
theorem integral_sq_predictionErrorSum_le (n : ℕ) :
    ∫ ω, predictionErrorSum μ 𝒢 Y n ω ^ 2 ∂μ ≤ 4 * ∫ ω, Y 0 ω ^ 2 ∂μ := by
  have hY0 (j : ℕ) : ∫ ω, Y j ω ^ 2 ∂μ = ∫ ω, Y 0 ω ^ 2 ∂μ :=
    ((h.identDistrib j).comp (measurable_id.pow_const 2)).integral_eq
  have h1 (j : ℕ) : ∫ ω, (Y j ω - (μ[Y j | 𝒢 j]) ω) ^ 2 ∂μ ≤ 4 * ∫ ω, Y 0 ω ^ 2 ∂μ := by
    have hY := memLp_observation h h2 j
    have hZ := memLp_prediction h h2 j
    have h3 : ∫ ω, (μ[Y j | 𝒢 j]) ω ^ 2 ∂μ ≤ ∫ ω, Y j ω ^ 2 ∂μ := by
      have h4 := HilbertCoupling.integral_sq_eq hY
      have h5 := HilbertCoupling.integral_sq_eq hZ
      simp only [Real.norm_eq_abs, sq_abs] at h4 h5
      rw [h4, h5]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hY.eLpNorm_lt_top.ne
        (eLpNorm_condExp_le_eLpNorm (Y j) one_le_two)) 2
    calc ∫ ω, (Y j ω - (μ[Y j | 𝒢 j]) ω) ^ 2 ∂μ
        ≤ ∫ ω, (2 * Y j ω ^ 2 + 2 * (μ[Y j | 𝒢 j]) ω ^ 2) ∂μ :=
          integral_mono (memLp_predictionError h h2 j).integrable_sq
            ((hY.integrable_sq.const_mul 2).add (hZ.integrable_sq.const_mul 2)) fun ω => by
              beta_reduce
              nlinarith [sq_nonneg (Y j ω + (μ[Y j | 𝒢 j]) ω)]
      _ = 2 * ∫ ω, Y j ω ^ 2 ∂μ + 2 * ∫ ω, (μ[Y j | 𝒢 j]) ω ^ 2 ∂μ := by
          rw [integral_add (hY.integrable_sq.const_mul 2) (hZ.integrable_sq.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 4 * ∫ ω, Y 0 ω ^ 2 ∂μ := by linarith [hY0 j]
  simp only [predictionErrorSum, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [integral_const_mul, integral_sq_sum (stronglyMeasurable_predictionError h)
    (memLp_predictionError h h2) (condExp_predictionError h h2)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [range_zero, sum_empty, mul_zero]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  · rw [inv_mul_le_iff₀ (Nat.cast_pos.2 hn)]
    refine (sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]

end Increments

section Limits





theorem stableLimit_centeringError (h : IsAdaptedCid μ 𝒢 Y) (h2 : MemLp (Y 0) 2 μ) {C : ℝ≥0}
    (hC : ∀ n, ∫ ω, centeringError μ 𝒢 Y n ω ^ 2 ∂μ ≤ C) (hU : Measurable U)
    (hM : TendstoInMeasure μ (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ j ∈ range n, centeringIncrement μ 𝒢 Y j ω ^ 2) atTop U) :
    StableLimit μ (centeringError μ 𝒢 Y) (normalKernel hU) := by
  have h1 := stableLimit_of_average_squares (stronglyMeasurable_centeringIncrement h)
    (memLp_centeringIncrement h h2) (condExp_centeringIncrement h h2) (C := C)
    (fun n => by simpa only [← centeringError_eq_sum] using hC n) hU hM
  simp only [← centeringError_eq_sum] at h1
  exact h1



theorem stableLimit_predictionErrorSum (h : IsAdaptedCid μ 𝒢 Y)
    (h' : IsAdaptedCid μ 𝒢 fun n ω => Y n ω ^ 2) (h2 : MemLp (Y 0) 2 μ) (hVm : Measurable V)
    (hWm : Measurable W) (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[Y n | 𝒢 n]) ω) atTop (𝓝 (V ω)))
    (hW : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω => Y n ω ^ 2 | 𝒢 n]) ω) atTop (𝓝 (W ω))) :
    StableLimit μ (predictionErrorSum μ 𝒢 Y)
      (normalKernel (hWm.sub (hVm.pow_const 2) : Measurable fun ω => W ω - V ω ^ 2)) :=
  stableLimit_of_average_squares (stronglyMeasurable_predictionError h)
    (memLp_predictionError h h2) (condExp_predictionError h h2)
    (C := (4 * ∫ ω, Y 0 ω ^ 2 ∂μ).toNNReal)
    (fun n => (integral_sq_predictionErrorSum_le h h2 n).trans (Real.le_coe_toNNReal _)) _
    (tendstoInMeasure_average_sq_error h h' h2 hV hW)




theorem tendstoInMeasure_predictionErrorSum_sub (h : IsAdaptedCid μ 𝒢 Y) (h2 : MemLp (Y 0) 2 μ)
    {C : ℝ≥0} (hC : ∀ n, ∫ ω, centeringError μ 𝒢 Y n ω ^ 2 ∂μ ≤ C)
    (hD : TendstoInMeasure μ (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ j ∈ range n, weightedRevision μ 𝒢 Y j ω ^ 2) atTop fun _ => 0) :
    TendstoInMeasure μ (fun n ω => predictionErrorSum μ 𝒢 Y n ω - centeringError μ 𝒢 Y n ω) atTop
      fun _ => 0 := by
  have hB2 (n : ℕ) : MemLp (predictionErrorSum μ 𝒢 Y n) 2 μ :=
    (memLp_finsetSum _ fun j _ => memLp_predictionError h h2 j).const_mul _
  have hC2 (n : ℕ) : MemLp (centeringError μ 𝒢 Y n) 2 μ := by
    rw [funext (centeringError_eq_sum μ 𝒢 Y n)]
    exact (memLp_finsetSum _ fun j _ => memLp_centeringIncrement h h2 j).const_mul _
  simp only [predictionErrorSum_sub]
  refine tendstoInMeasure_zero_of_average_squares stronglyMeasurable_weightedRevision
    (memLp_weightedRevision h h2) (condExp_weightedRevision h h2)
    (C := (2 * (4 * ∫ ω, Y 0 ω ^ 2 ∂μ) + 2 * C).toNNReal) (fun n => ?_) hD
  simp only [← predictionErrorSum_sub]
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  calc ∫ ω, (predictionErrorSum μ 𝒢 Y n ω - centeringError μ 𝒢 Y n ω) ^ 2 ∂μ
      ≤ ∫ ω, (2 * predictionErrorSum μ 𝒢 Y n ω ^ 2 + 2 * centeringError μ 𝒢 Y n ω ^ 2) ∂μ :=
        integral_mono ((hB2 n).sub (hC2 n)).integrable_sq
          (((hB2 n).integrable_sq.const_mul 2).add ((hC2 n).integrable_sq.const_mul 2)) fun ω => by
            beta_reduce
            nlinarith [sq_nonneg (predictionErrorSum μ 𝒢 Y n ω + centeringError μ 𝒢 Y n ω)]
    _ = 2 * ∫ ω, predictionErrorSum μ 𝒢 Y n ω ^ 2 ∂μ +
        2 * ∫ ω, centeringError μ 𝒢 Y n ω ^ 2 ∂μ := by
        rw [integral_add ((hB2 n).integrable_sq.const_mul 2) ((hC2 n).integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (4 * ∫ ω, Y 0 ω ^ 2 ∂μ) + 2 * C := by
        linarith [integral_sq_predictionErrorSum_le h h2 n, hC n]



theorem stableLimit_centeringError_of_revision (h : IsAdaptedCid μ 𝒢 Y)
    (h' : IsAdaptedCid μ 𝒢 fun n ω => Y n ω ^ 2) (h2 : MemLp (Y 0) 2 μ) (hVm : Measurable V)
    (hWm : Measurable W) (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[Y n | 𝒢 n]) ω) atTop (𝓝 (V ω)))
    (hW : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω => Y n ω ^ 2 | 𝒢 n]) ω) atTop (𝓝 (W ω)))
    {C : ℝ≥0} (hC : ∀ n, ∫ ω, centeringError μ 𝒢 Y n ω ^ 2 ∂μ ≤ C)
    (hD : TendstoInMeasure μ (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ j ∈ range n, weightedRevision μ 𝒢 Y j ω ^ 2) atTop fun _ => 0) :
    StableLimit μ (centeringError μ 𝒢 Y)
      (normalKernel (hWm.sub (hVm.pow_const 2) : Measurable fun ω => W ω - V ω ^ 2)) := by
  have hZm (n : ℕ) : Measurable (μ[Y n | 𝒢 n]) :=
    (stronglyMeasurable_condExp.mono (𝒢.le n)).measurable
  refine SequenceTransfer.stableLimit_of_tendstoInMeasure_sub (Y := predictionErrorSum μ 𝒢 Y)
    (Y' := centeringError μ 𝒢 Y) (fun n =>
      (Finset.measurable_fun_sum _ fun j _ => (h.measurable j).sub (hZm j)).const_mul _)
    (fun n => ((Finset.measurable_fun_sum _ fun j _ => h.measurable j).sub
      ((hZm n).const_mul _)).const_mul _)
    (stableLimit_predictionErrorSum h h' h2 hVm hWm hV hW) ?_
  have h1 := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_predictionErrorSum_sub h h2 hC hD)
  refine tendstoInMeasure_iff_norm.2 fun ε hε => (h1 ε hε).congr fun n => ?_
  simp only [sub_zero]
  exact congrArg μ (Set.ext fun ω => by rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, norm_sub_rev])

end Limits

end CovarianceLoss.PredictiveCentering
