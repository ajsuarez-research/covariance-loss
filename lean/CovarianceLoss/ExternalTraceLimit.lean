import CovarianceLoss.TraceClass.Consistency

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal

namespace CovarianceLoss.HilbertCoupling

variable {E H Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] {S : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Φ : E → H} {B : ℝ}

theorem vanishes_traceNorm_of_tv {p : Measure E} [IsProbabilityMeasure p]
    {q : ℕ → Ω → Measure E} [∀ i ω, IsProbabilityMeasure (q i ω)]
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hq : VanishesUnder S fun n ω ↦ ENNReal.ofReal (tvDist (q n ω) p / 2)) :
    VanishesUnder S fun n ω ↦ traceNorm
      (featureCovariance (q n ω) Φ - featureCovariance p Φ) := by
  have hh : VanishesUnder S fun n ω ↦ ENNReal.ofReal (tvDist (q n ω) p) := by
    refine hq.transfer hq fun n _ ω h _ ↦ ?_
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 2) h
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    refine h1.congr fun i ↦ ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have h := TraceClass.vanishesUnder_covariance_of_tvDist hΦ hB hh
  simpa only [TraceClass.eNorm_covariance_sub (memLp_two_of_norm_le hΦ hB _)
    (memLp_two_of_norm_le hΦ hB p)] using h

theorem vanishes_traceNorm_of_weak [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
    {p : ProbabilityMeasure E} {q : ℕ → Ω → ProbabilityMeasure E} (hΦ : Measurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hc : ∀ᵐ y ∂(p : Measure E), ContinuousAt Φ y)
    (hq : ∀ V ∈ 𝓝 p, Tendsto (fun n ↦ S {ω | q n ω ∉ V}) atTop (𝓝 0)) :
    VanishesUnder S fun n ω ↦ traceNorm
      (featureCovariance (q n ω : Measure E) Φ - featureCovariance (p : Measure E) Φ) := by
  intro ε hε
  have hl := (TraceClass.tendsto_covariance_iff (l := 𝓝 p)
    (Q := fun r : ProbabilityMeasure E ↦ (r : Measure E))
    (fun r ↦ memLp_two_of_norm_le hΦ.stronglyMeasurable hB (r : Measure E))
    (memLp_two_of_norm_le hΦ.stronglyMeasurable hB (p : Measure E))).mp
      (TraceClass.tendsto_covariance_of_weak hΦ.stronglyMeasurable hB (q := id) tendsto_id hc)
  have h := hq {r | traceNorm (featureCovariance (r : Measure E) Φ -
    featureCovariance (p : Measure E) Φ) < ε} (hl.eventually (gt_mem_nhds hε))
  simpa only [Set.mem_ofPred_eq, not_lt] using h

end CovarianceLoss.HilbertCoupling
