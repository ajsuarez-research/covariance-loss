import CovarianceLoss.Interior.VanishingDisplacement













namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Interior
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Φ : E → H} {B κ : ℝ} (P : Measure E) [IsProbabilityMeasure P]

 
theorem fourth_moment_window_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hκ : 1 ≤ κ)
    {n : ℕ} (hn : 0 < n) :
    ∫ ω, ‖(√n)⁻¹ • (displacementSum R Φ ⌊κ * n⌋₊ ω - displacementSum R Φ n ω)‖ ^ 4
        ∂(hybridLaw R P n) ≤ 48 * B ^ 4 * (κ - 1) ^ 2 := by
  have _ := hn
  exact displacement_window_fourth R (drawsFrom_hybridLaw R P n) hΦ hB hκ

end CovarianceLoss.PrintedSteps
