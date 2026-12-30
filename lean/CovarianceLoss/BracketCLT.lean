import CovarianceLoss.BracketVariance
import CovarianceLoss.ScalarHorizon

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.ContinuationLimit CovarianceLoss.GaussianInterval
open CovarianceLoss.TraceClass CovarianceLoss.TraceClass.Operator
open scoped ENNReal NNReal Topology Real RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

include ha

theorem horizon_projection_clt (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    {r : ℝ} (hr : 1 ≤ r)
    (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    {p : Measure E} [IsProbabilityMeasure p]
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0))
    (hl : Tendsto (fun i ↦ R.prefixLoss Φ (n i) (x i) (k i)) atTop (𝓝 0))
    (u : H) {v : ℝ≥0} (hv : (v : ℝ) = (1 - r⁻¹) * ⟪featureCovariance p Φ u, u⟫) :
    Tendsto (fun i ↦ (R.scaledHorizonLaw Φ (n i) (x i) (k i)).map (fun z ↦ ⟪u, z⟫))
      atTop (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  have hf := (stronglyMeasurable_inner_left hΦ u).measurable
  have hB := abs_inner_le_of_norm_le hb u
  have hp (i) := (R.harmonicSteps (n i)).harmonicPath (by positivity) hf hB (x i)
  simp_rw [R.future_zero] at hp
  have hs (i) : 0 < a + (n i : ℝ) := by positivity
  have ha' (i) : (n i : ℝ) ≤ a + n i := le_add_of_nonneg_left ha.le
  have hpos := (hp 0).bound_nonneg
  have hs' : Tendsto (fun i ↦ √(a + n i)) atTop atTop := Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_left _ a ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn))
  simp_rw [R.map_inner_scaledHorizonLaw hΦ hb, R.scaledHorizonLaw_real hf]
  refine tendsto_martingaleRow_gaussianReal
    (fun i ↦ (hp i).martingaleRow hpos (hs i) (ha' i) (k i)) (fun _ ↦ by positivity)
    (hs'.const_div_atTop _) (fun i ↦ (hp i).sum_stepVariance_le (hs i) (ha' i) (k i)) ?_
  intro ε hε
  refine (R.tendsto_horizonBracket ha hΦ hb hn x hr hk ht hl u ε hε).congr fun i ↦ ?_
  apply measure_congr
  filter_upwards [R.sum_stepVariance_eq_bracket ha (n i) (x i) hΦ hb (k i) u] with y hy
  simp only [hy, hv]

end CovarianceLoss.GaussianInterval.HarmonicRule
