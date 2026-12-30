import CovarianceLoss.HorizonCoverage
import CovarianceLoss.HorizonFactors

open MeasureTheory ProbabilityTheory Filter Topology Set
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ} {B : ℝ}
  {P : Measure E} [IsProbabilityMeasure P] {k : ℕ → ℕ} {r : ℝ}
  {α : ℝ}

include ha in
theorem _root_.CovarianceLoss.PrintedSteps.tendsto_raw_coverage_of_prefixLoss (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hσ : 0 < Var[f; P]) (hr : 1 < r)
    (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop (𝓝 r))
    (hv : ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P])
    (hl : ConvergesInProbability P (fun n x => R.prefixLoss f n x (k n)) 0)
    (hcent : ConvergesInProbability P
      (fun n x => √n * (∫ y, f y ∂R.opinion n x - empMean f n x)) 0)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | (∫ y, f y ∂P) ∈ equalTailed
        ((continuation (R.future n) (samplePrefix n ω)).map
          (pathMean (R.future n) f (samplePrefix n ω) (k n))) α})
      atTop (𝓝 (ENNReal.ofReal
        (2 * stdCDF (normalQuantile (1 - α / 2) * √(1 - r⁻¹)) - 1))) := by
  have h := _root_.CovarianceLoss.PrintedSteps.tendsto_adjusted_coverage_of_prefixLoss R ha hf hB hσ hr hk hv hl hcent
    zero_lt_one tendsto_const_nhds hα
  simp only [adjustedHorizonLaw_one, one_mul, mul_comm √(1 - r⁻¹)] at h
  have hz := (gaussianReal_Icc_normalQuantile hα).2
  have he := gaussianReal_real_Icc_centered 0 one_ne_zero
    (mul_nonneg hz.le (Real.sqrt_nonneg (1 - r⁻¹)))
  rw [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, div_one] at he
  rwa [← ofReal_measureReal (measure_ne_top _ _), he] at h

include ha in
theorem tendsto_raw_horizon_coverage (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hσ : 0 < Var[f; P]) (hr : 1 < r)
    (hk : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k n) / n) atTop (𝓝 r))
    (hv : ConvergesInProbability P (fun n x ↦ Var[f; R.opinion n x]) Var[f; P])
    (hl : ConvergesInProbability P (R.futureLoss f) 0)
    (hcent : ConvergesInProbability P
      (fun n x ↦ √n * (∫ y, f y ∂R.opinion n x - empMean f n x)) 0)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ ↦ P)
      {ω | (∫ y, f y ∂P) ∈ equalTailed
        ((continuation (R.future n) (samplePrefix n ω)).map
          (pathMean (R.future n) f (samplePrefix n ω) (k n))) α})
      atTop (𝓝 (ENNReal.ofReal
        (2 * stdCDF (normalQuantile (1 - α / 2) * √(1 - r⁻¹)) - 1))) := by
  exact _root_.CovarianceLoss.PrintedSteps.tendsto_raw_coverage_of_prefixLoss R ha hf hB hσ hr hk hv
    (R.conditional_prefixLoss_of_total ha hf hB hl) hcent hα

include ha in
theorem _root_.CovarianceLoss.PrintedSteps.tendsto_rescaled_coverage_of_prefixLoss (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hσ : 0 < Var[f; P]) (hr : 1 < r)
    (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop (𝓝 r))
    (hv : ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P])
    (hl : ConvergesInProbability P (fun n x => R.prefixLoss f n x (k n)) 0)
    (hcent : ConvergesInProbability P
      (fun n x => √n * (∫ y, f y ∂R.opinion n x - empMean f n x)) 0)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | (∫ y, f y ∂P) ∈ equalTailed
        (R.adjustedHorizonLaw f n (samplePrefix n ω) (k n) (√((1 - (n : ℝ) / (n + k n))⁻¹))) α})
      atTop (𝓝 (ENNReal.ofReal (1 - α))) := by
  have hpos : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  have ht : Tendsto (fun n : ℕ => √((1 - (n : ℝ) / (n + k n))⁻¹)) atTop
      (𝓝 (√(1 - r⁻¹))⁻¹) := by
    rw [← Real.sqrt_inv]
    have hi := hk.inv₀ (zero_lt_one.trans hr).ne'
    simp only [inv_div] at hi
    exact ((tendsto_const_nhds.sub hi).inv₀ hpos.ne').sqrt
  have hs := Real.sqrt_pos.mpr hpos
  have h := _root_.CovarianceLoss.PrintedSteps.tendsto_adjusted_coverage_of_prefixLoss R ha hf hB hσ hr hk hv hl hcent
    (inv_pos.mpr hs) ht hα
  rwa [inv_mul_cancel₀ hs.ne', one_mul, (gaussianReal_Icc_normalQuantile hα).1] at h

include ha in
theorem tendsto_rescaled_horizon_coverage (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hσ : 0 < Var[f; P]) (hr : 1 < r)
    (hk : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k n) / n) atTop (𝓝 r))
    (hv : ConvergesInProbability P (fun n x ↦ Var[f; R.opinion n x]) Var[f; P])
    (hl : ConvergesInProbability P (R.futureLoss f) 0)
    (hcent : ConvergesInProbability P
      (fun n x ↦ √n * (∫ y, f y ∂R.opinion n x - empMean f n x)) 0)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ ↦ P)
      {ω | (∫ y, f y ∂P) ∈ equalTailed
        (R.adjustedHorizonLaw f n (samplePrefix n ω) (k n) (√((1 - (n : ℝ) / (n + k n))⁻¹))) α})
      atTop (𝓝 (ENNReal.ofReal (1 - α))) := by
  exact _root_.CovarianceLoss.PrintedSteps.tendsto_rescaled_coverage_of_prefixLoss R ha hf hB hσ hr hk hv
    (R.conditional_prefixLoss_of_total ha hf hB hl) hcent hα

omit [StandardBorelSpace E] [Nonempty E] in
include ha in
theorem adjustedHorizonLaw_eq_horizonMeasure (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (n k : ℕ) (hk : 0 < k) (x : Fin n → E) :
    let c := √((1 - (n : ℝ) / (n + k))⁻¹)
    (∀ y : ℕ → E, IsProbabilityMeasure (R.horizonMeasure n k c x y)) ∧
    R.adjustedHorizonLaw f n x k c =
      (continuation (R.future n) x).map (fun y ↦ ∫ z, f z ∂R.horizonMeasure n k c x y) := by
  intro c
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hb : c * k ≤ a + n + k := by
    unfold c
    rw [(horizon_factors ha n k hk).1]
    exact (horizon_factors ha n k hk).2.1
  refine ⟨R.horizonMeasure_probability ha n k hc hb x, ?_⟩
  unfold adjustedHorizonLaw
  congr 1
  funext y
  exact (R.horizonMeasure_integral ha n k hc hb x y
    (integrable_of_abs_le hf hB) (integrable_of_abs_le hf hB)).2.symm

end CovarianceLoss.GaussianInterval.HarmonicRule
