import CovarianceLoss.Interior.Displacement
import CovarianceLoss.MeanSquareLimit

open MeasureTheory ProbabilityTheory CovarianceLoss.HilbertCoupling

namespace CovarianceLoss.Interior

variable {E H : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  {K : Kernel E E} [IsMarkovKernel K] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Φ : E → H} {B : ℝ}

theorem kernelLoss_factorization (hK : K ∘ₘ q = q) (hΦ : MemLp Φ 2 q) :
    let T := fun x => ∫ y, Φ y ∂K x
    let u := ‖hΦ.toLp Φ‖
    let v := ‖(invariant_variance hK hΦ).1.toLp T‖
    let d := √(∫ x, ‖T x - Φ x‖ ^ 2 ∂q)
    kernelLoss q K Φ = (u - v) * (u + v) ∧ v ≤ u ∧ u - v ≤ d ∧
      kernelLoss q K Φ ≤ 2 * u * d := by
  intro T u v d
  have ht : MemLp T 2 q := (invariant_variance hK hΦ).1
  have hv : kernelLoss q K Φ = u ^ 2 - v ^ 2 := by
    have he := (invariant_variance hK hΦ).2.2.1
    rw [featureVariance, featureVariance, invariant_average hK (hΦ.integrable one_le_two),
      integral_sq_eq hΦ, integral_sq_eq ht] at he
    unfold u v
    rw [Lp.norm_toLp, Lp.norm_toLp, he]
    ring
  have hle : v ≤ u := by
    have hu : 0 ≤ u := norm_nonneg _
    have hn := (invariant_variance hK hΦ).2.2.2.1
    exact le_of_sq_le_sq (sub_nonneg.mp (hv ▸ hn)) hu
  have hd : ‖ht.toLp T - hΦ.toLp Φ‖ = d := by
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    change _ = √(∫ x, ‖(T - Φ) x‖ ^ 2 ∂q)
    rw [integral_sq_eq (ht.sub hΦ), Real.sqrt_sq ENNReal.toReal_nonneg]
  have hfac : kernelLoss q K Φ = (u - v) * (u + v) := by rw [hv]; ring
  have hdiff : u - v ≤ d :=
    (norm_sub_norm_le (hΦ.toLp Φ) (ht.toLp T)).trans_eq ((norm_sub_rev _ _).trans hd)
  refine ⟨hfac, hle, hdiff, ?_⟩
  rw [hfac, mul_comm (2 * u)]
  exact mul_le_mul hdiff (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (Real.sqrt_nonneg _)

theorem kernelLoss_factorization_bound (hK : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ x, ‖Φ x‖ ≤ B) :
    let h₂ := MemLp.of_bound (p := 2) (μ := q) hΦ.aestronglyMeasurable B (ae_of_all _ hB)
    ‖(invariant_variance hK h₂).1.toLp (fun x => ∫ y, Φ y ∂K x)‖ ≤ ‖h₂.toLp Φ‖ ∧
    ‖h₂.toLp Φ‖ ≤ B ∧
    kernelLoss q K Φ ≤ 2 * B * √(∫ x, ‖(∫ y, Φ y ∂K x) - Φ x‖ ^ 2 ∂q) := by
  intro h₂
  obtain ⟨_,hv,_,hl⟩ := kernelLoss_factorization hK h₂
  obtain ⟨x,hx⟩ := (ae_of_all q hB).exists
  have hp : 0 ≤ B := (norm_nonneg _).trans hx
  have hu : ‖h₂.toLp Φ‖ ≤ B := by
    apply le_of_sq_le_sq _ hp
    rw [Lp.norm_toLp, ← integral_sq_eq h₂]
    refine (integral_mono h₂.norm.integrable_sq (integrable_const (B ^ 2))
      (fun x => pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)).trans_eq ?_
    simp
  exact ⟨hv, hu, hl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num)) (Real.sqrt_nonneg _))⟩

end CovarianceLoss.Interior
