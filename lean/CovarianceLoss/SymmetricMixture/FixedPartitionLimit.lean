import CovarianceLoss.GaussianInterval.PrintedKernelRoute
import CovarianceLoss.SymmetricMixture.FixedPartition













namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval CovarianceLoss.FixedKernel

universe u v

variable {E : Type u} [MeasurableSpace E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
  [Nonempty E] {J : Type v} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {cell : E → J} {a : ℝ} {R : HarmonicRule E a}

namespace SmoothsWithinCells




theorem convergesConditionally_of_zero (h : SmoothsWithinCells R cell 0) (hcell : Measurable cell)
    (ha : 0 < a) [PositiveCells (R.opinion 0 (Fin.elim0 : Fin 0 → E)) cell] {f : E → ℝ} {B : ℝ}
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    ConvergesConditionally R.workingLaw (fun n => prefixFiltration E n) (terminalError R f)
      (randomNormal 0 fun ω =>
        ∑ j, (R.occupation ω : Measure E).real (cell ⁻¹' {j}) *
            (∫ y, f y ∂(R.opinion 0 (Fin.elim0 : Fin 0 → E))[|cell ⁻¹' {j}]) ^ 2 -
          (∫ y, f y ∂(R.occupation ω : Measure E)) ^ 2) :=
  (convergesConditionally_terminalError (h.usesKernel_of_zero hcell ha) ha hf hB).congr_limit
    (randomNormal_congr Filter.EventuallyEq.rfl (h.ae_variance_of_zero hcell ha hf hB))

end SmoothsWithinCells

end CovarianceLoss.ContinuationLimit
