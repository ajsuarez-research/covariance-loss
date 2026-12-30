import CovarianceLoss.BanachTight
import CovarianceLoss.GaussianQuotient
import Mathlib.Probability.Independence.CharacteristicFunction

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace CovarianceLoss.HilbertCoupling.QuantileProcess

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {X Y : ℕ → Ω → E} {U V : Ω' → E}

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem dual_of_weak (h : TendstoInDistribution X atTop U (fun _ ↦ P) Q) (L : StrongDual ℝ E) :
    Tendsto (fun i ↦ charFunDual (P.map (X i)) L) atTop (𝓝 (charFunDual (Q.map U) L)) := by
  simpa only [Measure.coe_toProbabilityMeasure] using dual_limit h.tendsto L

theorem independent_difference (hx : TendstoInDistribution X atTop U (fun _ ↦ P) Q)
    {b c : ℝ} (hy : TendstoInDistribution Y atTop (fun ω ↦ b • U ω) (fun _ ↦ P) Q)
    (hind : ∀ i, IndepFun (X i - Y i) (Y i) P)
    [IsGaussian (Q.map U)] (hz : ∀ L : StrongDual ℝ E, (∫ x, L x ∂Q.map U) = 0)
    (hc : c ^ 2 + b ^ 2 = 1) :
    TendstoInDistribution (fun i ↦ X i - Y i) atTop (fun ω ↦ c • U ω) (fun _ ↦ P) Q := by
  have hm (i : ℕ) := (hx.forall_aemeasurable i).sub (hy.forall_aemeasurable i)
  have hU := hx.aemeasurable_limit
  have hmap (a : ℝ) : Q.map (fun ω ↦ a • U ω) = (Q.map U).map (fun x ↦ a • x) :=
    (AEMeasurable.map_map_of_aemeasurable
      (show Continuous (fun x : E ↦ a • x) by fun_prop).aemeasurable hU).symm
  refine ⟨hm, hU.const_smul c, limit_of_tight_dual (by
    simpa only [Measure.coe_toProbabilityMeasure] using tight_difference hx hy) ?_⟩
  intro L
  simp only [Measure.coe_toProbabilityMeasure]
  have ht := dual_of_weak hy L
  rw [hmap b] at ht
  have hn := scaled_ne_zero hz b L
  rw [hmap c, quotient_scaled hz hc L]
  refine ((dual_of_weak hx L).div ht hn).congr' ?_
  filter_upwards [ht.eventually_ne hn] with i hi
  have hprod := congrFun ((hind i).charFunDual_map_add_eq_mul (hm i)
    (hy.forall_aemeasurable i)) L
  rw [sub_add_cancel, Pi.mul_apply] at hprod
  exact (div_eq_iff hi).2 hprod

end CovarianceLoss.HilbertCoupling.QuantileProcess
