import Mathlib.Probability.Moments.Variance
import CovarianceLoss.KernelVariance









namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory CovarianceLoss.HilbertCoupling

variable {E H : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  {K : Kernel E E} [IsMarkovKernel K] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Φ : E → H} {B : ℝ}

omit [IsProbabilityMeasure q] [IsMarkovKernel K] [InnerProductSpace ℝ H] in
theorem sq_norm_sub_sq_norm_le [NormedSpace ℝ H] {u v : H} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖u‖ ^ 2 - ‖v‖ ^ 2 ≤ 2 * B * ‖v - u‖ := by
  have h1 : ‖u‖ - ‖v‖ ≤ ‖v - u‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le u v
  have h2 := norm_nonneg u
  have h3 := norm_nonneg v
  have h4 := norm_nonneg (v - u)
  nlinarith [mul_le_mul_of_nonneg_right h1 (add_nonneg h2 h3)]

omit [IsProbabilityMeasure q] in
theorem norm_kernel_mean_le (hB : ∀ y, ‖Φ y‖ ≤ B) (x : E) : ‖∫ y, Φ y ∂(K x)‖ ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := K x) (f := Φ) (ae_of_all _ hB)
  rwa [probReal_univ, mul_one] at h

variable [CompleteSpace H]

 
theorem kernelLoss_eq_integral (hK : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) :
    kernelLoss q K Φ = ∫ x, (‖Φ x‖ ^ 2 - ‖∫ y, Φ y ∂(K x)‖ ^ 2) ∂q := by
  have h2 : MemLp Φ 2 q := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  obtain ⟨ht, -, he, -⟩ := invariant_variance hK h2
  rw [he, featureVariance, featureVariance, invariant_average hK (h2.integrable (by norm_num)),
    integral_sub h2.norm.integrable_sq ht.norm.integrable_sq]
  ring

 
theorem kernelLoss_le_integral_norm (hK : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) :
    kernelLoss q K Φ ≤ 2 * B * ∫ x, ‖(∫ y, Φ y ∂(K x)) - Φ x‖ ∂q := by
  have h2 : MemLp Φ 2 q := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  obtain ⟨ht, -, -, -⟩ := invariant_variance hK h2
  rw [kernelLoss_eq_integral hK hΦ hB, ← integral_const_mul]
  refine integral_mono (h2.norm.integrable_sq.sub ht.norm.integrable_sq)
    (((ht.sub h2).integrable (by norm_num)).norm.const_mul _) fun x => ?_
  exact sq_norm_sub_sq_norm_le (hB x) (norm_kernel_mean_le hB x)

 
theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ ω, X ω ∂μ) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂μ := by
  have h := variance_nonneg X μ
  rw [variance_eq_sub hX] at h
  simpa using h



theorem kernelLoss_le_sqrt (hK : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ)
    (hB0 : 0 ≤ B) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    kernelLoss q K Φ ≤ 2 * B * √(∫ x, ‖(∫ y, Φ y ∂(K x)) - Φ x‖ ^ 2 ∂q) := by
  have h2 : MemLp Φ 2 q := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  obtain ⟨ht, -, -, -⟩ := invariant_variance hK h2
  refine (kernelLoss_le_integral_norm hK hΦ hB).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.le_sqrt_of_sq_le (sq_integral_le_integral_sq (ht.sub h2).norm)

end CovarianceLoss.Interior
