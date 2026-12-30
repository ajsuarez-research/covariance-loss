import CovarianceLoss.ContinuationLimit.VectorPath
import CovarianceLoss.IntegrableContinuation

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.ContinuationLimit CovarianceLoss.GaussianInterval
open scoped ENNReal Topology Real

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

noncomputable def scaledInnovation (Φ : E → H) (n : ℕ) (x : Fin n → E) (k : ℕ) (y : ℕ → E) : H :=
  √(n : ℝ) • (a + n + k + 1)⁻¹ •
    ((∫ z, Φ z ∂R.futureSmoothing n k (withStart x k y, y k)) - pathVector (R.future n) Φ x k y)

include ha

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] in
theorem scaledInnovation_eq (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) (k : ℕ) (y : ℕ → E) :
    R.scaledInnovation Φ n x k y =
      √(n : ℝ) • (pathVector (R.future n) Φ x (k + 1) y - pathVector (R.future n) Φ x k y) := by
  rw [pathVector_step (R.harmonicSteps n) (by positivity) hΦ hb]
  rfl

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] in
theorem sum_scaledInnovation (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) (K : ℕ) (y : ℕ → E) :
    ∑ k ∈ range K, R.scaledInnovation Φ n x k y =
      √(n : ℝ) • (pathVector (R.future n) Φ x K y - ∫ z, Φ z ∂R.opinion n x) := by
  simp_rw [R.scaledInnovation_eq ha n x hΦ hb]
  rw [← Finset.smul_sum, Finset.sum_range_sub (fun k ↦ pathVector (R.future n) Φ x k y),
    pathVector_zero, R.future_zero]

theorem tendsto_sum_scaledInnovation (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) :
    ∀ᵐ y ∂continuation (R.future n) x,
      Tendsto (fun K ↦ ∑ k ∈ range K, R.scaledInnovation Φ n x k y) atTop
        (𝓝 (√(n : ℝ) • (R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x))) := by
  have hi : Integrable Φ (R.opinion n x) := Integrable.of_bound hΦ.aestronglyMeasurable B
    (ae_of_all _ hb)
  filter_upwards [R.tendsto_terminalFeature ha n x hΦ hi] with y hy
  simp_rw [R.sum_scaledInnovation ha n x hΦ hb]
  exact (hy.sub_const _).const_smul _

omit R [StandardBorelSpace E] [Nonempty E] in
theorem summable_innovation_bound (n : ℕ) (B : ℝ) :
    let b := fun k : ℕ ↦ 2 * (B * √(n : ℝ)) / (a + n + k + 1)
    Summable (fun k ↦ b k ^ 2) ∧ ∑' k, b k ^ 2 ≤ 4 * B ^ 2 := by
  intro b
  have h (K : ℕ) : ∑ k ∈ range K, b k ^ 2 ≤ 4 * B ^ 2 := by
    refine (HarmonicPath.sum_mean_bound_le (B := B * √(n : ℝ))
      (by positivity : 0 < a + n) K).trans ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (sq_nonneg B) ha.le]
  have hs := summable_of_sum_range_le (fun k ↦ sq_nonneg (b k)) h
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall h)⟩

end CovarianceLoss.GaussianInterval.HarmonicRule
