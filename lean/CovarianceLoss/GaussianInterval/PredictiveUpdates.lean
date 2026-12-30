import CovarianceLoss.GaussianInterval.VectorMartingaleLimit
import CovarianceLoss.GeneralGains.AdaptedTails



















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.PersistentCoverage
open scoped ENNReal NNReal Topology InnerProductSpace

variable {Ω ι : Type*} [Fintype ι]

section Coordinates

 
theorem stronglyMeasurable_toLp {m : MeasurableSpace Ω} {v : ι → Ω → ℝ}
    (h : ∀ i, StronglyMeasurable (v i)) :
    StronglyMeasurable fun ω => (WithLp.toLp 2 fun i => v i ω : EuclideanSpace ℝ ι) :=
  (PiLp.continuous_toLp 2 fun _ : ι => ℝ).comp_stronglyMeasurable
    (measurable_pi_iff.2 fun i => (h i).measurable : Measurable fun ω i => v i ω).stronglyMeasurable

variable {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m₀}
  {M : ι → ℕ → Ω → ℝ} {M' : ι → Ω → ℝ}

 
theorem integrable_toLp (h : ∀ i, Integrable (M' i) μ) :
    Integrable (fun ω => (WithLp.toLp 2 fun i => M' i ω : EuclideanSpace ℝ ι)) μ := by
  have h1 : Integrable (fun ω => fun i => M' i ω) μ := Integrable.of_eval h
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℝ).symm.toContinuousLinearMap).integrable_comp
    h1

 
theorem martingale_toLp [IsFiniteMeasure μ] (h : ∀ i, Martingale (M i) 𝒢 μ) :
    Martingale (fun n ω => (WithLp.toLp 2 fun i => M i n ω : EuclideanSpace ℝ ι)) 𝒢 μ := by
  refine ⟨fun n => stronglyMeasurable_toLp fun i => (h i).stronglyAdapted n, @fun n m hnm => ?_⟩
  · have h1 := integrable_toLp (μ := μ) fun i => (h i).integrable m
    have h2 : ∀ᵐ ω ∂μ, ∀ i, (μ[M i m | 𝒢 n]) ω = M i n ω :=
      ae_all_iff.2 fun i => (h i).condExp_ae_eq hnm
    have h3 : ∀ᵐ ω ∂μ, ∀ i, EuclideanSpace.proj (𝕜 := ℝ) i
        ((μ[fun ω => (WithLp.toLp 2 fun i => M i m ω : EuclideanSpace ℝ ι) | 𝒢 n]) ω) =
          (μ[M i m | 𝒢 n]) ω :=
      ae_all_iff.2 fun i =>
        (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_condExp_comm h1
    filter_upwards [h2, h3] with ω h4 h5
    refine PiLp.ext fun i => ?_
    exact (h5 i).trans (h4 i)

 
theorem tendsto_eLpNorm_toLp (hM : ∀ i n, AEStronglyMeasurable (M i n) μ)
    (hM' : ∀ i, AEStronglyMeasurable (M' i) μ)
    (h : ∀ i, Tendsto (fun n => eLpNorm (M i n - M' i) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun ω => (WithLp.toLp 2 fun i => M i n ω : EuclideanSpace ℝ ι)) -
      fun ω => WithLp.toLp 2 fun i => M' i ω) 1 μ) atTop (𝓝 0) := by
  have hc := PiLp.continuous_toLp 2 fun _ : ι => ℝ
  have h1 : Tendsto (fun n => ∑ i, eLpNorm (M i n - M' i) 1 μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ => h i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  have hm : AEStronglyMeasurable (fun ω => (WithLp.toLp 2 fun i => M i n ω : EuclideanSpace ℝ ι))
      μ := hc.comp_aestronglyMeasurable
    (aemeasurable_pi_iff.2 fun i => (hM i n).aemeasurable).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun ω => (WithLp.toLp 2 fun i => M' i ω : EuclideanSpace ℝ ι))
      μ := hc.comp_aestronglyMeasurable
    (aemeasurable_pi_iff.2 fun i => (hM' i).aemeasurable).aestronglyMeasurable
  have h2 (i : ι) : eLpNorm (M i n - M' i) 1 μ = ∫⁻ ω, ‖M i n ω - M' i ω‖ₑ ∂μ :=
    eLpNorm_one_eq_lintegral_eNorm ((hM i n).sub (hM' i))
  have h3 : ∑ i, ∫⁻ ω, ‖M i n ω - M' i ω‖ₑ ∂μ = ∫⁻ ω, ∑ i, ‖M i n ω - M' i ω‖ₑ ∂μ :=
    (lintegral_finsetSum' _ fun i _ => ((hM i n).sub (hM' i)).eNorm).symm
  simp only [h2]
  rw [eLpNorm_one_eq_lintegral_eNorm (hm.sub hm'), h3]
  refine lintegral_mono fun ω => ?_
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_iff.2 ⟨sum_nonneg fun i _ => norm_nonneg _,
    sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _⟩

end Coordinates

variable {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m₀}
  {P : ℕ → Ω → EuclideanSpace ℝ ι} {P' : Ω → EuclideanSpace ℝ ι} {U : Ω → Matrix ι ι ℝ}



noncomputable def predictableCovariance (μ : Measure Ω) (𝒢 : Filtration ℕ m₀)
    (P : ℕ → Ω → EuclideanSpace ℝ ι) (k : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  of fun i j => (μ[fun ω => ((k : ℝ) + 1) ^ 2 *
    ((P (k + 1) ω i - P k ω i) * (P (k + 1) ω j - P k ω j)) | 𝒢 k]) ω



theorem memLp_two_mul_of_four {X Y : Ω → ℝ} (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) :
    MemLp (fun ω => X ω * Y ω) 2 μ ∧
      ∫ ω, (X ω * Y ω) ^ 2 ∂μ ≤ (∫ ω, X ω ^ 4 ∂μ + ∫ ω, Y ω ^ 4 ∂μ) / 2 := by
  have h1 {Z : Ω → ℝ} (hZ : MemLp Z 4 μ) : Integrable (fun ω => Z ω ^ 4) μ := by
    refine (hZ.integrable_norm_pow (p := 4) (by norm_num)).congr (ae_of_all _ fun ω => ?_)
    simp only [Real.norm_eq_abs]
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  have h2 (ω : Ω) : (X ω * Y ω) ^ 2 ≤ (X ω ^ 4 + Y ω ^ 4) / 2 := by
    nlinarith [sq_nonneg (X ω ^ 2 - Y ω ^ 2)]
  have h3 : Integrable (fun ω => (X ω ^ 4 + Y ω ^ 4) / 2) μ := ((h1 hX).add (h1 hY)).div_const 2
  have h4 := hX.aestronglyMeasurable.mul hY.aestronglyMeasurable
  have h5 : Integrable (fun ω => (X ω * Y ω) ^ 2) μ :=
    h3.mono' (h4.pow 2) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h2 ω)
  refine ⟨(memLp_two_iff_integrable_sq h4).2 h5, (integral_mono h5 h3 h2).trans (le_of_eq ?_)⟩
  rw [integral_div, integral_add (h1 hX) (h1 hY)]

variable [IsProbabilityMeasure μ]




theorem ae_tendsto_realizedCovariance (hP : ∀ n, StronglyMeasurable[𝒢 n] (P n))
    (h4 : ∀ k i, MemLp (fun ω => P (k + 1) ω i - P k ω i) 4 μ)
    (hs : ∀ i, Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ∫ ω, (P (k + 1) ω i - P k ω i) ^ 4 ∂μ)
    (hU : ∀ᵐ ω ∂μ, Tendsto (fun k => predictableCovariance μ 𝒢 P k ω) atTop (𝓝 (U ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => realizedCovariance P n ω) atTop (𝓝 (U ω)) := by
  have hc (i : ι) : Continuous fun x : EuclideanSpace ℝ ι => x i := by fun_prop
  have h1 (i j : ι) : ∀ᵐ ω ∂μ, Tendsto (fun n => realizedCovariance P n ω i j) atTop
      (𝓝 (U ω i j)) := by
    have h2 (k : ℕ) := memLp_two_mul_of_four (h4 k i) (h4 k j)
    have h3 := GeneralGains.ae_tendsto_tail_and_average_succ (μ := μ) (ℱ := 𝒢)
      (Y := fun k ω => ((k : ℝ) + 1) ^ 2 * ((P (k + 1) ω i - P k ω i) * (P (k + 1) ω j - P k ω j)))
      (V := fun ω => U ω i j) (fun k => ?_) (fun k => (h2 k).1.const_mul _) ?_ ?_
    · filter_upwards [h3] with ω hω
      simpa only [realizedCovariance_apply] using hω.2.2
    · have h5 (l : ι) : StronglyMeasurable[𝒢 (k + 1)] fun ω => P (k + 1) ω l - P k ω l :=
        ((hc l).comp_stronglyMeasurable (hP (k + 1))).sub
          (((hc l).comp_stronglyMeasurable (hP k)).mono (𝒢.mono k.le_succ))
      exact ((h5 i).mul (h5 j)).const_mul _
    · refine Summable.of_nonneg_of_le (fun k => div_nonneg (integral_nonneg fun _ => sq_nonneg _)
        (sq_nonneg _)) (fun k => ?_) (((hs i).add (hs j)).div_const 2)
      have hk : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
      simp only [mul_pow (((k : ℝ) + 1) ^ 2)]
      rw [integral_const_mul, sq (((k : ℝ) + 1) ^ 2), mul_assoc, mul_div_assoc,
        mul_div_cancel_left₀ _ hk.ne', ← mul_add, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (h2 k).2 hk.le
    · filter_upwards [hU] with ω hω
      exact tendsto_matrix_iff.1 hω i j
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h1 i)] with ω hω
  exact tendsto_matrix_iff.2 hω

variable [DecidableEq ι]



theorem vectorConditionalLimit_of_predictableCovariance (hP : Martingale P 𝒢 μ)
    (hP' : Integrable P' μ) (hlim : Tendsto (fun n => eLpNorm (P n - P') 1 μ) atTop (𝓝 0))
    (ha : ∀ i, ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal
      (√((k : ℝ) + 1) * |P (k + 1) ω i - P k ω i|) ∂μ ≠ ∞)
    (h4 : ∀ k i, MemLp (fun ω => P (k + 1) ω i - P k ω i) 4 μ)
    (hs : ∀ i, Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ∫ ω, (P (k + 1) ω i - P k ω i) ^ 4 ∂μ)
    (hU : ∀ᵐ ω ∂μ, Tendsto (fun k => predictableCovariance μ 𝒢 P k ω) atTop (𝓝 (U ω))) :
    VectorConditionalLimit μ (fun n => 𝒢 n) (fun n ω => √(n : ℝ) • (P' ω - P n ω))
      (randomVectorNormal U) :=
  vectorConditionalLimit_of_realizedCovariance hP hP' hlim ha
    (ae_tendsto_realizedCovariance hP.stronglyAdapted h4 hs hU)



theorem vectorConditionalLimit_studentized_of_predictableCovariance (hP : Martingale P 𝒢 μ)
    (hP' : Integrable P' μ) (hlim : Tendsto (fun n => eLpNorm (P n - P') 1 μ) atTop (𝓝 0))
    (ha : ∀ i, ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal
      (√((k : ℝ) + 1) * |P (k + 1) ω i - P k ω i|) ∂μ ≠ ∞)
    (h4 : ∀ k i, MemLp (fun ω => P (k + 1) ω i - P k ω i) 4 μ)
    (hs : ∀ i, Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ∫ ω, (P (k + 1) ω i - P k ω i) ^ 4 ∂μ)
    (hU : ∀ᵐ ω ∂μ, Tendsto (fun k => predictableCovariance μ 𝒢 P k ω) atTop (𝓝 (U ω)))
    (hpos : ∀ᵐ ω ∂μ, (U ω).PosDef) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => realizedCovariance P n ω) atTop (𝓝 (U ω))) ∧
      VectorConditionalLimit μ (fun n => 𝒢 n)
        (fun n ω => √(n : ℝ) • whitening (realizedCovariance P n ω) (P' ω - P n ω))
        fun _ => ⟨stdGaussian (EuclideanSpace ℝ ι), inferInstance⟩ := by
  have h1 := ae_tendsto_realizedCovariance hP.stronglyAdapted h4 hs hU
  exact ⟨h1, vectorConditionalLimit_studentized hP hP' hlim ha h1 hpos⟩

end CovarianceLoss.GaussianInterval
