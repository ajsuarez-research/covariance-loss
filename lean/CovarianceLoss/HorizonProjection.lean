import CovarianceLoss.FiniteRowLimit
import CovarianceLoss.GaussianInterval.EmpiricalCoverage

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

omit [StandardBorelSpace E] [Nonempty E] in
theorem map_inner_scaledHorizonLaw (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (u : H) (n : ℕ) (x : Fin n → E) (k : ℕ) :
    (R.scaledHorizonLaw Φ n x k).map (fun z ↦ ⟪u, z⟫) =
      R.scaledHorizonLaw (fun y ↦ ⟪u, Φ y⟫) n x k := by
  have hm := (hΦ.integral_kernel (κ := R.future n k)).measurable
  have hF : Measurable (fun z : H ↦ √n • (z - ∫ y, Φ y ∂R.opinion n x)) := by fun_prop
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, scaledHorizonLaw, scaledHorizonLaw,
    Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
    Measure.map_map (by fun_prop) (hF.comp hm)]
  congr 1
  funext z
  simp only [Function.comp_apply, real_inner_smul_right, inner_sub_right,
    integral_inner (integrable_of_norm_le hΦ hB (R.opinion n x)),
    integral_inner (integrable_of_norm_le hΦ hB (R.future n k z)), smul_eq_mul]

include ha in
theorem prefixLoss_inner_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (u : H) (n : ℕ) (x : Fin n → E) (k : ℕ) :
    R.prefixLoss (fun y ↦ ⟪u, Φ y⟫) n x k ≤ ‖u‖ ^ 2 * R.prefixLoss Φ n x k := by
  let μ := R.jointLaw ha n x
  let f := fun y ↦ ⟪u, Φ y⟫
  let Y := fun i ω ↦ ∫ y, Φ y ∂latentMeasure n i ω
  let Z := fun i ω ↦ Real.sqrt n • (Y i ω - ∫ z, Φ z ∂R.opinion n x)
  let W := fun i ω ↦ Real.sqrt n • ((∫ y, f y ∂latentMeasure n i ω) - ∫ z, f z ∂R.opinion n x)
  have hf : StronglyMeasurable f := stronglyMeasurable_inner_left hΦ u
  have hh : ∀ y, ‖f y‖ ≤ ‖u‖ * B := abs_inner_le_of_norm_le hB u
  have he (i ω) : W i ω = ⟪u, Z i ω⟫ := by
    simp only [W, Z, Y, f, real_inner_smul_right, inner_sub_right, smul_eq_mul,
      integral_inner (integrable_of_norm_le hΦ hB (R.opinion n x)),
      integral_inner (integrable_of_norm_le hΦ hB (latentMeasure n i ω))]
  obtain ⟨hZ, _, _, hz⟩ := R.jointLaw_scaled_completion ha n x hΦ (memLp_two_of_norm_le hΦ hB _) k
  obtain ⟨hW, _, _, hw⟩ := R.jointLaw_scaled_completion ha n x hf (memLp_two_of_norm_le hf hh _) k
  rw [← hw, ← hz, ← integral_const_mul]
  refine integral_mono ((hW k).sub (hW 0)).norm.integrable_sq
    (((hZ k).sub (hZ 0)).norm.integrable_sq.const_mul _) (fun ω ↦ ?_)
  change ‖W k ω - W 0 ω‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖Z k ω - Z 0 ω‖ ^ 2
  rw [he, he, ← inner_sub_right, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

include ha in
theorem tendsto_prefixLoss_inner (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (u : H) {n k : ℕ → ℕ} {x : ∀ i, Fin (n i) → E}
    (hl : Tendsto (fun i ↦ R.prefixLoss Φ (n i) (x i) (k i)) atTop (𝓝 0)) :
    Tendsto (fun i ↦ R.prefixLoss (fun y ↦ ⟪u, Φ y⟫) (n i) (x i) (k i)) atTop (𝓝 0) := by
  have hf := stronglyMeasurable_inner_left hΦ u
  have hb : ∀ y, ‖⟪u, Φ y⟫‖ ≤ ‖u‖ * B := abs_inner_le_of_norm_le hB u
  have hu := hl.const_mul (‖u‖ ^ 2)
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i ↦ ((R.prefixLoss_split ha (n i) (x i) hf (memLp_two_of_norm_le hf hb _)).2 (k i)).1)
    (fun i ↦ R.prefixLoss_inner_le ha hΦ hB u (n i) (x i) (k i))

end CovarianceLoss.GaussianInterval.HarmonicRule
