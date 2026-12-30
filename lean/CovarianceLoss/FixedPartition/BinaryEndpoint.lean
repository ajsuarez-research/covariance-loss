import CovarianceLoss.FixedPartition.SlopeFamily












namespace CovarianceLoss.FixedPartition

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology

 
def signFeature (b : Bool) : ℝ := if b then 1 else -1

 
noncomputable def fairCoin : Measure Bool := uniformOn univ

instance : IsProbabilityMeasure fairCoin := instIsProbabilityMeasure_uniformOn_univ

instance : PositiveCells fairCoin (id : Bool → Bool) where
  measurable := measurable_id
  ne_zero j := by
    rw [fairCoin, Ne, uniformOn_eq_zero_iff finite_univ, univ_inter]
    exact Nonempty.ne_empty ⟨j, rfl⟩

theorem abs_signFeature_le (b : Bool) : |signFeature b| ≤ 1 := by
  cases b <;> norm_num [signFeature]

theorem signFeature_sq (b : Bool) : signFeature b ^ 2 = 1 := by
  cases b <;> norm_num [signFeature]

theorem integral_fairCoin (φ : Bool → ℝ) :
    ∫ b, φ b ∂fairCoin = (φ true + φ false) / 2 := by
  rw [fairCoin, ← Finset.coe_univ, integral_uniformOn, Fintype.sum_bool, Finset.card_univ,
    Fintype.card_bool]
  push_cast
  ring

theorem integral_signFeature : ∫ b, signFeature b ∂fairCoin = 0 := by
  rw [integral_fairCoin]
  norm_num [signFeature]

theorem variance_signFeature : Var[signFeature; fairCoin] = 1 := by
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable, integral_signFeature,
    integral_fairCoin]
  norm_num [signFeature]

 
theorem cellMean_signFeature :
    cellMean (partitionKernel fairCoin id) signFeature = signFeature := by
  funext b
  rw [cellMean, partitionKernel_apply, fairCoin, uniformOn_univ_cond, preimage_id, id,
    ← Finset.coe_singleton, integral_uniformOn, Finset.sum_singleton, Finset.card_singleton,
    Nat.cast_one, inv_one, one_mul]

theorem score_signFeature : score fairCoin signFeature = signFeature := by
  funext b
  rw [score, integral_signFeature, variance_signFeature, Real.sqrt_one, sub_zero, div_one]

theorem slopeDomain_signFeature :
    slopeDomain fairCoin (score fairCoin signFeature) = Icc (-1) 1 := by
  have hg : IsBoundedScore fairCoin (score fairCoin signFeature) 1 := by
    rw [score_signFeature]
    exact ⟨measurable_of_countable _, abs_signFeature_le, integral_signFeature, by
      simp only [signFeature_sq, integral_const, probReal_univ, one_smul]⟩
  refine Subset.antisymm (fun c hc => abs_le.1 (abs_le_of_mem_slopeDomain hg hc)) ?_
  have h1 := Icc_subset_slopeDomain hg
  rwa [inv_one] at h1

variable {a : ℝ} (ha : 0 < a)





theorem binary_endpoint :
    cellMean (partitionKernel fairCoin id) signFeature = signFeature ∧
      slopeDomain fairCoin (score fairCoin signFeature) = Icc (-1) 1 ∧
      (∀ l u : ℝ, -1 < l → l ≤ u → u < 1 →
        Tendsto (calibrationError ((partitionRule fairCoin id ha).terminalLaw signFeature)
          signFeature (slopeFamily fairCoin (score fairCoin signFeature) (Icc l u)))
            atTop (𝓝 0)) ∧
      ∀ n, 1 / 2 ≤ calibrationError ((partitionRule fairCoin id ha).terminalLaw signFeature)
        signFeature (slopeFamily fairCoin (score fairCoin signFeature)
          (slopeDomain fairCoin (score fairCoin signFeature))) n := by
  have hf : Measurable signFeature := measurable_of_countable _
  have hσ : 0 < Var[signFeature; fairCoin] := by
    rw [variance_signFeature]
    exact one_pos
  have hmean : ∫ b, cellMean (partitionKernel fairCoin id) signFeature b ∂fairCoin =
      ∫ b, signFeature b ∂fairCoin := by rw [cellMean_signFeature]
  have hcov : cov[cellMean (partitionKernel fairCoin id) signFeature, signFeature; fairCoin] =
      Var[signFeature; fairCoin] := by
    rw [cellMean_signFeature, covariance_self hf.aemeasurable]
  have hD := slopeDomain_signFeature
  have hl : (-1 : ℝ) ∈ slopeDomain fairCoin (score fairCoin signFeature) := by
    rw [hD]
    norm_num
  have hu : (1 : ℝ) ∈ slopeDomain fairCoin (score fairCoin signFeature) := by
    rw [hD]
    norm_num
  refine ⟨cellMean_signFeature, hD, fun l u h1 h2 h3 => ?_, ?_⟩
  · exact tendsto_calibrationError_interior_slopes ha (isCellKernel_partitionKernel fairCoin id) hf
      abs_signFeature_le hσ hmean hcov hl hu h1 h2 h3
  · have h1 := tendsto_or_half_le_calibrationError fairCoin id ha hf abs_signFeature_le
      (slopeFamily_nonempty (isBoundedScore_score hf abs_signFeature_le hσ) Subset.rfl ⟨1, hu⟩)
      (integral_cellMean_eq_of_slopeFamily hf abs_signFeature_le hσ hmean hcov Subset.rfl)
    refine h1.resolve_left fun h2 => ?_
    have h3 := ((uniform_calibration_slopeDomain_iff fairCoin id ha hf abs_signFeature_le hσ hmean
      hcov hD).1 h2).2
    rw [variance_scoreTilt_of_sq_eq (d := 1) hf abs_signFeature_le (measurable_cellMean hf)
      (abs_cellMean_le abs_signFeature_le) hσ hcov
      (fun b => by rw [cellMean_signFeature, signFeature_sq])
      (hmean.trans integral_signFeature) hu, variance_signFeature] at h3
    norm_num at h3

end CovarianceLoss.FixedPartition
