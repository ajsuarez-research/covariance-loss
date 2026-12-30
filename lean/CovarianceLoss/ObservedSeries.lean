import CovarianceLoss.ObservedIncrements
import CovarianceLoss.FeatureLaws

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

include ha

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem observed_innovation (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) (k : ℕ) :
    let μ := continuation (R.future n) x
    let D := R.scaledInnovation Φ n x k
    μ[D | futureFiltration E x k] =ᵐ[μ] 0 ∧
      ∀ᵐ y ∂μ, ‖D y‖ ≤ 2 * (B * √(n : ℝ)) / (a + n + k + 1) := by
  intro μ D
  have h := boundedMartingale_pathVector (R.harmonicSteps n) (by positivity) hΦ hb x
  let T := fun y ↦ pathVector (R.future n) Φ x (k + 1) y - pathVector (R.future n) Φ x k y
  have he : D = √(n : ℝ) • T := funext (R.scaledInnovation_eq ha n x hΦ hb k)
  have hz : μ[T | futureFiltration E x k] =ᵐ[μ] 0 := by
    simpa only [sub_sub_sub_cancel_right] using h.centred k
  constructor
  · rw [he]
    refine (condExp_smul _ _ _).trans ?_
    filter_upwards [hz] with y hy
    simp [hy]
  · filter_upwards [h.bound k] with y hy
    simp only [sub_sub_sub_cancel_right] at hy
    rw [he, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _)).trans_eq ?_
    ring

theorem observed_series (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) :
    let μ := continuation (R.future n) x
    let Z := fun y ↦ √(n : ℝ) • (R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x)
    let D := R.scaledInnovation Φ n x
    let b := fun k : ℕ ↦ 2 * (B * √(n : ℝ)) / (a + n + k + 1)
    (R.scaledFeatureLaw Φ n x : Measure H) = μ.map Z ∧
      (∀ᵐ y ∂μ, Tendsto (fun K ↦ ∑ k ∈ range K, D k y) atTop (𝓝 (Z y))) ∧
      (∀ k, μ[D k | futureFiltration E x k] =ᵐ[μ] 0) ∧
      (∀ᵐ y ∂μ, ∀ k, ‖D k y‖ ≤ b k) ∧
      Summable (fun k ↦ b k ^ 2) ∧ ∑' k, b k ^ 2 ≤ 4 * B ^ 2 := by
  intro μ Z D b
  have hz : Measurable Z :=
    ((R.stronglyMeasurable_terminalFeature hΦ n x).measurable.sub measurable_const).const_smul
      (√(n : ℝ))
  have hm := R.observed_innovation ha n x hΦ hb
  refine ⟨?_, R.tendsto_sum_scaledInnovation ha n x hΦ hb, fun k ↦ (hm k).1,
    ae_all_iff.mpr (fun k ↦ (hm k).2), summable_innovation_bound ha n B⟩
  have : IsProbabilityMeasure (μ.map Z) := by
    constructor
    rw [Measure.map_apply hz MeasurableSet.univ, Set.preimage_univ, measure_univ]
  change ((μ.map Z).toProbabilityMeasure : Measure H) = _
  rw [Measure.coe_toProbabilityMeasure]

end CovarianceLoss.GaussianInterval.HarmonicRule
