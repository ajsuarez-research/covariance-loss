import CovarianceLoss.IndependentTails

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace CovarianceLoss.HilbertCoupling.QuantileProcess

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S X : ℕ → Ω → E} {n k : ℕ → ℕ} {r : ℝ}
variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {U : Ω' → E}

theorem OrderedTails.block_limit (ht : OrderedTails X S P)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (h : TendstoInDistribution (fun (j : ℕ) ω ↦ √(j : ℝ) • S j ω) atTop U (fun _ ↦ P) Q)
    (hn : Tendsto n atTop atTop) (hr : 1 < r)
    (hR : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    [IsGaussian (Q.map U)] (hz : ∀ L : StrongDual ℝ E, (∫ x, L x ∂Q.map U) = 0) :
    TendstoInDistribution
      (fun i ω ↦ √(n i : ℝ) • ∑ j ∈ Finset.range (k i), X (n i + j) ω)
      atTop (fun ω ↦ √(1 - r⁻¹) • U ω) (fun _ ↦ P) Q := by
  have hN : Tendsto (fun i ↦ n i + k i) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_add_right _ _) hn
  have hl := raw_quantile_limit h hn hN hr (by simpa only [Nat.cast_add] using hR)
    (fun i ↦ ht.indep hm hi (Nat.le_add_right _ _)) hz
  refine hl.congr (fun i ↦ ?_) EventuallyEq.rfl
  filter_upwards [ht.block (n i) (k i)] with ω hω
  exact congrArg (fun x : E ↦ √(n i : ℝ) • x) hω.symm

theorem marked_block_limit {B : Type*} [MeasurableSpace B] {V : ℕ → Ω → B}
    (hV : ∀ j, Measurable (V j)) (hind : iIndepFun V P)
    {F : ℕ → B → E} (hF : ∀ j, Measurable (F j))
    (ht : OrderedTails (fun j ↦ F j ∘ V j) S P)
    (h : TendstoInDistribution (fun (j : ℕ) ω ↦ √(j : ℝ) • S j ω) atTop U (fun _ ↦ P) Q)
    (hn : Tendsto n atTop atTop) (hr : 1 < r)
    (hR : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    [IsGaussian (Q.map U)] (hz : ∀ L : StrongDual ℝ E, (∫ x, L x ∂Q.map U) = 0) :
    TendstoInDistribution
      (fun i ω ↦ √(n i : ℝ) • ∑ j ∈ Finset.range (k i), F (n i + j) (V (n i + j) ω))
      atTop (fun ω ↦ √(1 - r⁻¹) • U ω) (fun _ ↦ P) Q :=
  ht.block_limit (fun j ↦ (hF j).comp (hV j)) (hind.comp F hF) h hn hr hR hz

end CovarianceLoss.HilbertCoupling.QuantileProcess
