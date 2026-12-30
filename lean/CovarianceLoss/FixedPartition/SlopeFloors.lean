import CovarianceLoss.FixedPartition.SlopeFamily
import CovarianceLoss.GaussianInterval.FourPointRoute
import CovarianceLoss.GaussianInterval.ProjectionExample











namespace CovarianceLoss.FixedPartition

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

section FourPoint

open FourPoint

variable {t : ℝ} [ht : Fact (1 < t)] {a : ℝ} (ha : 0 < a) {c : ℝ}

 
theorem fourPoint_score (x : FourPoint t) : score (law t) value x = value x / √t := by
  rw [score, FourPoint.integral_value.1, FourPoint.variance_value, sub_zero]

 
theorem fourPoint_slopeDomain :
    slopeDomain (law t) (score (law t) value) = Icc (-(√t)⁻¹) (√t)⁻¹ := by
  have h1 := ht.out
  have h0 : 0 < t := by linarith
  have hs : 0 < √t := Real.sqrt_pos.2 h0
  ext c
  constructor
  · intro hc
    have h2 : ∀ x, 0 ≤ 1 + c * score (law t) value x := fun x =>
      ae_iff_of_countable.1 hc x (full_support x).2
    have h3 : √t * (√t)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    have h4 := h2 (posFar t)
    have h5 := h2 (negFar t)
    simp only [fourPoint_score, FourPoint.value, posFar, negFar, neg_div, Real.div_sqrt] at h4 h5
    constructor
    · refine le_of_mul_le_mul_left ?_ hs
      linarith
    · refine le_of_mul_le_mul_left ?_ hs
      linarith
  · intro hc
    refine ae_of_all _ fun x => ?_
    have h2 : |c * score (law t) value x| ≤ 1 := by
      rw [fourPoint_score, abs_mul, abs_div, abs_of_pos hs]
      calc |c| * (|value x| / √t) ≤ (√t)⁻¹ * (t / √t) :=
            mul_le_mul (abs_le.2 hc) (div_le_div_of_nonneg_right (FourPoint.abs_value_le x) hs.le)
              (by positivity) (by positivity)
        _ = 1 := by rw [Real.div_sqrt, inv_mul_cancel₀ hs.ne']
    linarith [neg_abs_le (c * score (law t) value x)]

 
theorem fourPoint_variance (hc : c ∈ slopeDomain (law t) (score (law t) value)) :
    Var[cellMean (kernel t) value; scoreTilt (law t) (score (law t) value) c] =
      ((t + 1) / 2) ^ 2 - t * c ^ 2 := by
  have h1 := variance_scoreTilt_of_sq_eq (φ := cellMean (kernel t) value) (d := ((t + 1) / 2) ^ 2)
    FourPoint.measurable_value FourPoint.abs_value_le
    (measurable_cellMean FourPoint.measurable_value) (abs_cellMean_le FourPoint.abs_value_le)
    FourPoint.variances_pos.1 FourPoint.covariance_value
    (fun x => by rw [FourPoint.cellMean_value]; split_ifs <;> ring) FourPoint.integral_value.2 hc
  rwa [FourPoint.variance_value] at h1




theorem fourPoint_uniform_calibration :
    slopeDomain (law t) (score (law t) value) = Icc (-(√t)⁻¹) (√t)⁻¹ ∧
      (∀ c ∈ slopeDomain (law t) (score (law t) value),
        Var[cellMean (kernel t) value; scoreTilt (law t) (score (law t) value) c] =
            ((t + 1) / 2) ^ 2 - t * c ^ 2 ∧
          ((t + 1) / 2) ^ 2 - 1 ≤ ((t + 1) / 2) ^ 2 - t * c ^ 2) ∧
      0 < ((t + 1) / 2) ^ 2 - 1 ∧
      Tendsto (calibrationError ((rule t ha).terminalLaw value) value
        (slopeFamily (law t) (score (law t) value) (slopeDomain (law t) (score (law t) value))))
          atTop (𝓝 0) := by
  have h1 := ht.out
  have h0 : 0 < t := by linarith
  have h2 : ∀ c ∈ slopeDomain (law t) (score (law t) value),
      ((t + 1) / 2) ^ 2 - 1 ≤ ((t + 1) / 2) ^ 2 - t * c ^ 2 := by
    intro c hc
    rw [fourPoint_slopeDomain] at hc
    have h3 : c ^ 2 ≤ ((√t)⁻¹) ^ 2 := by
      rw [← sq_abs c]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hc) 2
    rw [inv_pow, Real.sq_sqrt h0.le] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 h0.le
    rw [mul_inv_cancel₀ h0.ne'] at h4
    linarith
  have h5 : 0 < ((t + 1) / 2) ^ 2 - 1 := by nlinarith
  refine ⟨fourPoint_slopeDomain, fun c hc => ⟨fourPoint_variance hc, h2 c hc⟩, h5, ?_⟩
  have hne : (slopeDomain (law t) (score (law t) value)).Nonempty := ⟨0, zero_mem_slopeDomain⟩
  have := hne.to_subtype
  refine tendsto_calibrationError_slopes ha FourPoint.isCellKernel FourPoint.measurable_value
    FourPoint.abs_value_le FourPoint.variances_pos.1 ?_ FourPoint.covariance_value Subset.rfl hne ?_
  · rw [FourPoint.integral_value.1, FourPoint.integral_value.2]
  · refine h5.trans_le (le_ciInf fun s => ?_)
    rw [fourPoint_variance s.2]
    exact h2 s s.2

end FourPoint

section Projection

open ProjState

variable {ε : ℝ} [hε : Fact (ε ∈ Ioo (0 : ℝ) (1 / 2))] {a : ℝ} (ha : 0 < a) {c : ℝ}

 
theorem projection_score (x : ProjState) :
    score (ProjState.law ε) ProjState.value x = ProjState.value x / √(2 * ε) := by
  rw [score, ProjState.integral_value.1, ProjState.variance_value, sub_zero]

 
theorem projection_slopeDomain : slopeDomain (ProjState.law ε)
    (score (ProjState.law ε) ProjState.value) = Icc (-√(2 * ε)) √(2 * ε) := by
  have h1 := hε.out.1
  have hs : 0 < √(2 * ε) := Real.sqrt_pos.2 (by linarith)
  ext c
  constructor
  · intro hc
    have h2 (g : ProjState → ℝ) (hg : ∀ x, 0 ≤ g x) :
        0 ≤ ∫ x, (1 + c * score (ProjState.law ε) ProjState.value x) * g x ∂(ProjState.law ε) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hc] with x hx
      exact mul_nonneg hx (hg x)
    have h3 := h2 (fun x => if x.1 = 2 then 1 else 0) fun x => by split_ifs <;> norm_num
    have h4 := h2 (fun x => if x.1 = 0 then 1 else 0) fun x => by split_ifs <;> norm_num
    simp only [projection_score] at h3 h4
    rw [ProjState.integral_law] at h3 h4
    generalize √(2 * ε) = r at hs h3 h4 ⊢
    norm_num [ProjState.value, neg_div] at h3 h4
    have h5 : 0 ≤ 1 + c * r⁻¹ := by
      by_contra h
      nlinarith [not_le.1 h]
    have h6 : 0 ≤ 1 - c * r⁻¹ := by
      by_contra h
      nlinarith [not_le.1 h]
    have h7 : c = c * r⁻¹ * r := (inv_mul_cancel_right₀ hs.ne' c).symm
    constructor <;> nlinarith
  · intro hc
    refine ae_of_all _ fun x => ?_
    have h2 : |c * score (ProjState.law ε) ProjState.value x| ≤ 1 := by
      rw [projection_score, abs_mul, abs_div, abs_of_pos hs]
      calc |c| * (|ProjState.value x| / √(2 * ε)) ≤ √(2 * ε) * (1 / √(2 * ε)) :=
            mul_le_mul (abs_le.2 hc)
              (div_le_div_of_nonneg_right (ProjState.abs_value_le x) hs.le)
              (by positivity) (by positivity)
        _ = 1 := by rw [mul_one_div, div_self hs.ne']
    linarith [neg_abs_le (c * score (ProjState.law ε) ProjState.value x)]

theorem projection_cellMean_sq (x : ProjState) :
    cellMean ProjState.kernel ProjState.value x ^ 2 = 1 := by
  rw [ProjState.cellMean_value]
  obtain ⟨i, b⟩ := x
  fin_cases i <;> cases b <;> norm_num [ProjState.value]

 
theorem projection_variance
    (hc : c ∈ slopeDomain (ProjState.law ε) (score (ProjState.law ε) ProjState.value)) :
    Var[cellMean ProjState.kernel ProjState.value;
      scoreTilt (ProjState.law ε) (score (ProjState.law ε) ProjState.value) c] =
        1 - 2 * ε * c ^ 2 := by
  have h1 := variance_scoreTilt_of_sq_eq (φ := cellMean ProjState.kernel ProjState.value) (d := 1)
    ProjState.measurable_value ProjState.abs_value_le
    (measurable_cellMean ProjState.measurable_value) (abs_cellMean_le ProjState.abs_value_le)
    ProjState.variances_pos.1 ProjState.covariance_value projection_cellMean_sq
    ProjState.integral_value.2 hc
  rwa [ProjState.variance_value] at h1




theorem projection_uniform_calibration :
    slopeDomain (ProjState.law ε) (score (ProjState.law ε) ProjState.value) =
        Icc (-√(2 * ε)) √(2 * ε) ∧
      (∀ c ∈ slopeDomain (ProjState.law ε) (score (ProjState.law ε) ProjState.value),
        Var[cellMean ProjState.kernel ProjState.value;
            scoreTilt (ProjState.law ε) (score (ProjState.law ε) ProjState.value) c] =
              1 - 2 * ε * c ^ 2 ∧
          1 - 4 * ε ^ 2 ≤ 1 - 2 * ε * c ^ 2) ∧
      0 < 1 - 4 * ε ^ 2 ∧
      Tendsto (calibrationError ((ProjState.rule ha).terminalLaw ProjState.value) ProjState.value
        (slopeFamily (ProjState.law ε) (score (ProjState.law ε) ProjState.value)
          (slopeDomain (ProjState.law ε) (score (ProjState.law ε) ProjState.value))))
            atTop (𝓝 0) := by
  have h1 := hε.out.1
  have h2 := hε.out.2
  have h3 : ∀ c ∈ slopeDomain (ProjState.law ε) (score (ProjState.law ε) ProjState.value),
      1 - 4 * ε ^ 2 ≤ 1 - 2 * ε * c ^ 2 := by
    intro c hc
    rw [projection_slopeDomain] at hc
    have h4 : c ^ 2 ≤ √(2 * ε) ^ 2 := by
      rw [← sq_abs c]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hc) 2
    rw [Real.sq_sqrt (by linarith)] at h4
    nlinarith
  have h5 : 0 < 1 - 4 * ε ^ 2 := by nlinarith
  refine ⟨projection_slopeDomain, fun c hc => ⟨projection_variance hc, h3 c hc⟩, h5, ?_⟩
  have hne : (slopeDomain (ProjState.law ε)
      (score (ProjState.law ε) ProjState.value)).Nonempty := ⟨0, zero_mem_slopeDomain⟩
  have := hne.to_subtype
  refine tendsto_calibrationError_slopes ha ProjState.isCellKernel ProjState.measurable_value
    ProjState.abs_value_le ProjState.variances_pos.1 ?_ ProjState.covariance_value Subset.rfl hne ?_
  · rw [ProjState.integral_value.1, ProjState.integral_value.2]
  · refine h5.trans_le (le_ciInf fun s => ?_)
    rw [projection_variance s.2]
    exact h3 s s.2

end Projection

end CovarianceLoss.FixedPartition
