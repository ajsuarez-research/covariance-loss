import CovarianceLoss.ClippedAverage
import CovarianceLoss.ClippedFourth

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

open HarmonicRule

universe u

open scoped BoundedContinuousFunction

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [MeasurableEq E]
  {a c : ℝ} {g : E → ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
  (ha : 0 < a) (hc : 0 ≤ c) (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)

include hg1 in
theorem tendsto_rule_weak :
    let A := rule Q₀ ha hc hg
    letI := A.isMarkovKernel_terminalLaw hg
    Tendsto (fun p : Σ n, Fin n → E =>
        (centredErrorLaw (A.terminalLaw g) p.1 p.2).toProbabilityMeasure)
      (distinctHistories (A.predictiveMean g)) (𝓝 (clippedNormal c)) := by
  intro A
  have := A.isMarkovKernel_terminalLaw hg
  refine tendsto_of_seq_tendsto fun s hs => ?_
  have hn := (tendsto_length (A.predictiveMean g)).comp hs
  have hm := (tendsto_statistic (A.predictiveMean g)).comp hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hn.eventually_gt_atTop 0).and
    (hs.eventually (eventually_injective (A.predictiveMean g))))
  let n (i : ℕ) := (s (i+N)).1
  let x (i : ℕ) : Fin (n i) → E := (s (i+N)).2
  have hn' : Tendsto n atTop atTop := hn.comp (tendsto_add_atTop_nat N)
  have hm' : Tendsto (fun i => A.predictiveMean g (n i) (x i)) atTop (𝓝 0) :=
    hm.comp (tendsto_add_atTop_nat N)
  have hi (i : ℕ) : Function.Injective (x i) := (hN (i+N) (Nat.le_add_left N i)).2
  rw [← tendsto_add_atTop_iff_nat N]
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  choose y hy hb using fun i => exists_repeat_bound Q₀ ha hc hg hg1
    (n := n i) (x := x i) (hN (i+N) (Nat.le_add_left N i)).1 (hi i) f
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (tendsto_branch Q₀ ha hc hg hg1 hn' hi hy hm') f
  have he := (((tendsto_const_div_add_nat (a := a) a).comp hn').mul_const
    (2 * ‖f‖)).add (tendsto_iff_norm_sub_tendsto_zero.1 h)
  rw [zero_mul, zero_add] at he
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun i => norm_nonneg _) hb he)

include hg1 in
theorem tendsto_rule_wasserstein :
    let A := rule Q₀ ha hc hg
    Tendsto (fun p : Σ n, Fin n → E =>
      wassersteinTwo (centredErrorLaw (A.terminalLaw g) p.1 p.2) (clippedNormal c))
      (distinctHistories (A.predictiveMean g)) (𝓝 0) := by
  intro A
  have := A.isMarkovKernel_terminalLaw hg
  refine tendsto_of_seq_tendsto fun s hs => ?_
  let μ := fun i => (centredErrorLaw (A.terminalLaw g) (s i).1 (s i).2).toProbabilityMeasure
  have hw : Tendsto μ atTop (𝓝 (clippedNormal c)) := (tendsto_rule_weak Q₀ ha hc hg hg1).comp hs
  have hμ (i : ℕ) : μ i ∈ fourthMomentBall 3 := by
    exact (centred_fourth A ha hg hg1 (s i).1 (s i).2).trans (by norm_num)
  have hν := (isClosed_fourthMomentBall 3).mem_of_tendsto hw (Eventually.of_forall hμ)
  exact tendsto_wassersteinTwo (νs := fun i => ⟨_, hμ i⟩) (ν := ⟨_, hν⟩)
    (tendsto_subtype_rng.2 hw)

end CovarianceLoss.GaussianInterval.Clipped
