import CovarianceLoss.Intervention.Budget











namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval CovarianceLoss.Intervention

universe u

section Criterion

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {M : Kernel E E} [IsMarkovKernel M] {Ψ : E → H} {B : ℝ} {A : H →L[ℝ] H}

 
theorem operatorCriterion_iff_const (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) :
    OperatorCriterion (fun y => M y) Ψ A ↔
      ∃ c : H, ∀ y, ∫ w, Ψ w ∂(M y) - A (Ψ y) = c := by
  rw [operatorCriterion_iff hΨ hB hΨ.integral_kernel]
  constructor
  · intro h
    rcases isEmpty_or_nonempty E with hE | ⟨⟨z⟩⟩
    · exact ⟨0, fun y => hE.elim y⟩
    · refine ⟨∫ w, Ψ w ∂(M z) - A (Ψ z), fun y => ?_⟩
      have h1 := h y z
      rw [map_sub, sub_eq_sub_iff_add_eq_add] at h1
      rw [sub_eq_sub_iff_add_eq_add, h1, add_comm]
  · rintro ⟨c, h⟩ y z
    rw [map_sub, ← sub_eq_zero,
      show ∫ w, Ψ w ∂(M y) - ∫ w, Ψ w ∂(M z) - (A (Ψ y) - A (Ψ z)) =
        (∫ w, Ψ w ∂(M y) - A (Ψ y)) - (∫ w, Ψ w ∂(M z) - A (Ψ z)) by abel, h, h, sub_self]



theorem operatorCriterion_iff_invariant {q : Measure E} [IsProbabilityMeasure q]
    (hq : M ∘ₘ q = q) (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) :
    OperatorCriterion (fun y => M y) Ψ A ↔
      ∀ y, ∫ w, Ψ w ∂(M y) - A (Ψ y) = ∫ w, Ψ w ∂q - A (∫ w, Ψ w ∂q) := by
  rw [operatorCriterion_iff_const hΨ hB]
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨c, h⟩ y
  have hi (r : Measure E) [IsProbabilityMeasure r] : Integrable Ψ r :=
    Integrable.of_bound hΨ.aestronglyMeasurable B (ae_of_all _ hB)
  have hiM : Integrable (fun y => ∫ w, Ψ w ∂(M y)) q :=
    Integrable.of_bound hΨ.integral_kernel.aestronglyMeasurable B
      (ae_of_all _ (norm_average_le (M := fun y => M y) hB))
  have h1 : ∫ y, (∫ w, Ψ w ∂(M y) - A (Ψ y)) ∂q = ∫ w, Ψ w ∂q - A (∫ w, Ψ w ∂q) := by
    rw [integral_sub hiM (A.integrable_comp (hi q)), HilbertCoupling.invariant_average hq (hi q),
      A.integral_comp_comm (hi q)]
  rw [← h1, h y]
  simp only [h, integral_const, probReal_univ, one_smul]

end Criterion

section Rule

variable {E : Type u} [MeasurableSpace E] {a L B : ℝ} {R : HarmonicRule E a} {M : Mixture R}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Ψ : E → H}



theorem row_criterion (S : M.BoundedOperators Ψ L) (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) (i : ℕ) (x : Fin i → E) (y : E) :
    ∫ w, Ψ w ∂(M.kernel i (x, y)) - S.op i x (Ψ y) =
      ∫ w, Ψ w ∂(R.opinion i x) - S.op i x (∫ w, Ψ w ∂(R.opinion i x)) := by
  have h1 : OperatorCriterion (fun y => (M.kernel i).sectR x y) Ψ (S.op i x) := by
    simpa only [Kernel.sectR_apply] using S.criterion i x
  have h2 := (operatorCriterion_iff_invariant (M.invariant i x) hΨ hB).1 h1 y
  rwa [Kernel.sectR_apply] at h2

end Rule

end CovarianceLoss.PrintedSteps
