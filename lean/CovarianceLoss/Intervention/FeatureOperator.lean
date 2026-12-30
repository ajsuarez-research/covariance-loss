import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.Integral










namespace CovarianceLoss.Intervention

open MeasureTheory

variable {E H F : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]




def OperatorCriterion (M : E → Measure E) (Ψ : E → H) (A : H →L[ℝ] H) : Prop :=
  ∀ ν : SignedMeasure E, ν Set.univ = 0 →
    ∫ᵛ y, (∫ z, Ψ z ∂(M y)) ∂<•ν = A (∫ᵛ y, Ψ y ∂<•ν)



theorem integral_signedMeasure_eq (ν : SignedMeasure E) {f : E → F}
    (hpos : Integrable f ν.toJordanDecomposition.posPart)
    (hneg : Integrable f ν.toJordanDecomposition.negPart) :
    ∫ᵛ y, f y ∂<•ν = ∫ y, f y ∂ν.toJordanDecomposition.posPart -
      ∫ y, f y ∂ν.toJordanDecomposition.negPart := by
  conv_lhs => rw [← ν.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
  rw [VectorMeasure.integral_sub_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  · rwa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
  · rwa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]

 
theorem integral_toSignedMeasure_sub {p q : Measure E} [IsFiniteMeasure p] [IsFiniteMeasure q]
    {f : E → F} (hp : Integrable f p) (hq : Integrable f q) :
    ∫ᵛ y, f y ∂<•(p.toSignedMeasure - q.toSignedMeasure) = ∫ y, f y ∂p - ∫ y, f y ∂q := by
  rw [VectorMeasure.integral_sub_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  · rwa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
  · rwa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]

variable [CompleteSpace H] {M : E → Measure E} [∀ y, IsProbabilityMeasure (M y)] {Ψ : E → H} {B : ℝ}
  {A : H →L[ℝ] H}

omit [CompleteSpace H] in
theorem norm_average_le (hB : ∀ y, ‖Ψ y‖ ≤ B) (y : E) : ‖∫ z, Ψ z ∂(M y)‖ ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := M y) (ae_of_all _ hB)
  rwa [probReal_univ, mul_one] at h

omit [∀ y, IsProbabilityMeasure (M y)] in
 
theorem integral_average_sub {p q : Measure E} [IsFiniteMeasure p] [IsFiniteMeasure q]
    (hpq : p.real Set.univ = q.real Set.univ) (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B)
    (h : ∀ y z, ∫ w, Ψ w ∂(M y) - ∫ w, Ψ w ∂(M z) = A (Ψ y - Ψ z)) :
    ∫ y, ∫ z, Ψ z ∂(M y) ∂p - ∫ y, ∫ z, Ψ z ∂(M y) ∂q = A (∫ y, Ψ y ∂p - ∫ y, Ψ y ∂q) := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨z₀⟩⟩
  · simp [Measure.eq_zero_of_isEmpty]
  have hi (r : Measure E) [IsFiniteMeasure r] : Integrable Ψ r :=
    Integrable.of_bound hΨ.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 (r : Measure E) [IsFiniteMeasure r] : ∫ y, ∫ z, Ψ z ∂(M y) ∂r =
      A (∫ y, Ψ y ∂r) + r.real Set.univ • (∫ w, Ψ w ∂(M z₀) - A (Ψ z₀)) := by
    have h2 : (fun y => ∫ z, Ψ z ∂(M y)) = fun y => A (Ψ y) + (∫ w, Ψ w ∂(M z₀) - A (Ψ z₀)) := by
      funext y
      have h3 := h y z₀
      rw [map_sub, sub_eq_iff_eq_add] at h3
      rw [h3]
      abel
    rw [h2, integral_add (A.integrable_comp (hi r)) (integrable_const _),
      A.integral_comp_comm (hi r), integral_const]
  rw [h1 p, h1 q, hpq, map_sub]
  abel



theorem operatorCriterion_iff (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B)
    (hM : StronglyMeasurable fun y => ∫ z, Ψ z ∂(M y)) :
    OperatorCriterion M Ψ A ↔
      ∀ y z, ∫ w, Ψ w ∂(M y) - ∫ w, Ψ w ∂(M z) = A (Ψ y - Ψ z) := by
  have hi (r : Measure E) [IsFiniteMeasure r] : Integrable Ψ r :=
    Integrable.of_bound hΨ.aestronglyMeasurable B (ae_of_all _ hB)
  have hiM (r : Measure E) [IsFiniteMeasure r] : Integrable (fun y => ∫ z, Ψ z ∂(M y)) r :=
    Integrable.of_bound hM.aestronglyMeasurable B (ae_of_all _ (norm_average_le hB))
  refine ⟨fun h y z => ?_, fun h ν hν => ?_⟩
  · have h1 := h ((Measure.dirac y).toSignedMeasure - (Measure.dirac z).toSignedMeasure) (by simp)
    rwa [integral_toSignedMeasure_sub (hiM _) (hiM _), integral_toSignedMeasure_sub (hi _) (hi _),
      integral_dirac' _ _ hM, integral_dirac' _ _ hM, integral_dirac' _ _ hΨ,
      integral_dirac' _ _ hΨ] at h1
  · rw [integral_signedMeasure_eq ν (hiM _) (hiM _), integral_signedMeasure_eq ν (hi _) (hi _)]
    refine integral_average_sub ?_ hΨ hB h
    have h1 : (ν.toJordanDecomposition.toSignedMeasure) Set.univ = 0 := by
      rw [ν.toSignedMeasure_toJordanDecomposition, hν]
    rw [JordanDecomposition.toSignedMeasure, sub_apply,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ] at h1
    exact sub_eq_zero.mp h1

end CovarianceLoss.Intervention
