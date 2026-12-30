import CovarianceLoss.FixedKernel.PartitionExample
import CovarianceLoss.SymmetricMixture.WithinCell
















namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval CovarianceLoss.FixedKernel
open scoped ENNReal

universe u v

variable {E : Type u} [MeasurableSpace E] {J : Type v} [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {cell : E → J} {a : ℝ} {R : HarmonicRule E a}

namespace SmoothsWithinCells



theorem isUrnLaw_of_zero [StandardBorelSpace E] [Nonempty E] (h : SmoothsWithinCells R cell 0)
    (hcell : Measurable cell) (ha : 0 < a)
    [PositiveCells (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell] :
    IsUrnLaw (R.opinion 0 (Fin.elim0 : Fin 0 → E))
      (partitionKernel (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell) a R.workingLaw := by
  intro n
  have h1 : cellOpinion (R.opinion 0 (Fin.elim0 : Fin 0 → E))
      (partitionKernel (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell) a n = R.opinion n :=
    Kernel.ext fun x => (h.opinion_of_zero hcell ha n x).symm
  rw [h1]
  exact R.workingLaw_predicts n




theorem ae_variance_of_zero [TopologicalSpace E] [PolishSpace E] [BorelSpace E] [Nonempty E]
    (h : SmoothsWithinCells R cell 0) (hcell : Measurable cell) (ha : 0 < a)
    [PositiveCells (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell] {f : E → ℝ} {B : ℝ}
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂R.workingLaw,
      Var[cellMean (partitionKernel (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell) f;
          (R.occupation ω : Measure E)] =
        ∑ j, (R.occupation ω : Measure E).real (cell ⁻¹' {j}) *
            (∫ y, f y ∂(R.opinion 0 (Fin.elim0 : Fin 0 → E))[|cell ⁻¹' {j}]) ^ 2 -
          (∫ y, f y ∂(R.occupation ω : Measure E)) ^ 2 := by
  filter_upwards [(h.usesKernel_of_zero hcell ha).ae_comp_occupation ha] with ω hω
  have h1 := variance_cellMean_countablePartitionKernel
    (q := R.opinion 0 (Fin.elim0 : Fin 0 → E)) (c := cell) hω hf hB
  rwa [tsum_fintype] at h1

end SmoothsWithinCells

end CovarianceLoss.ContinuationLimit
