import CovarianceLoss.HorizonTail

open MeasureTheory InnerProductSpace ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology Real RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

variable {p : Measure E} [IsProbabilityMeasure p] {n : ℕ → ℕ}

include ha

omit [StandardBorelSpace E] [Nonempty E] in
theorem tendsto_horizon_tail_ceiling (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0))
    {ι : Type*} (b : ι → H) (s : Finset ι) :
    let V := fun q ↦ featureVariance q Φ -
      ∑ j ∈ s, featureVariance q (fun y ↦ ⟪b j, Φ y⟫)
    Tendsto (fun i ↦ (n i / (a + n i + 1)) * V (R.opinion (n i) (x i))) atTop (𝓝 (V p)) := by
  intro V
  have hi (i) := memLp_two_of_norm_le hΦ hb (R.opinion (n i) (x i))
  obtain ⟨hv, hu⟩ := tendsto_featureVariance_of_trace hi (memLp_two_of_norm_le hΦ hb p) ht
  have he := ((tendsto_nat_div_add ha).comp hn).mul
    (hv.sub (tendsto_finsetSum s fun j _ ↦ hu (b j)))
  rw [one_mul] at he
  exact he

theorem tight_horizon (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E) (k : ℕ → ℕ)
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0)) :
    IsTightMeasureSet (Set.range fun i ↦ (R.scaledHorizonLaw Φ (n i) (x i) (k i) : Measure H)) := by
  have hi (i) := memLp_two_of_norm_le hΦ hb (R.opinion (n i) (x i))
  have hz (i) := R.memLp_scaledHorizonLaw ha (n i) (x i) hΦ (hi i) (k i)
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ H
  let : Countable ι := countable_orthonormal b.orthonormal
  refine tight_of_projection_tails b.orthonormal hz ?_ ?_
  · have h := R.tendsto_horizon_tail_ceiling ha hΦ hb hn x ht b ∅
    simp only [sum_empty, sub_zero] at h
    refine ⟨featureVariance p Φ + 1, ?_⟩
    filter_upwards [h.eventually (ge_mem_nhds (lt_add_one _))] with i he
    exact (R.horizon_moment_bound ha (n i) (x i) hΦ hb (k i)).trans he
  · intro c hc
    have hs := featureVariance_trace b (memLp_two_of_norm_le hΦ hb p)
    obtain ⟨s, hs'⟩ := (hs.eventually (lt_mem_nhds (sub_lt_self _ hc))).exists
    have h := R.tendsto_horizon_tail_ceiling ha hΦ hb hn x ht b s
    refine ⟨s, ?_⟩
    filter_upwards [h.eventually (ge_mem_nhds (sub_lt_comm.mp hs'))] with i he
    exact (R.horizon_tail_bound ha (n i) (x i) hΦ hb (k i) b s).trans he

end CovarianceLoss.GaussianInterval.HarmonicRule
