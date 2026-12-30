import CovarianceLoss.BoundedShifts.BoundedRange












namespace CovarianceLoss.BoundedShifts

open CovarianceLoss.GaussianInterval
open CovarianceLoss.GaussianInterval.HarmonicRule (polyaRule)
open CovarianceLoss.GaussianInterval.Clipped (clippedNormal)
open CovarianceLoss.GaussianInterval.SingleLevel (halfSign measurable_halfSign halfSign_sq
  integral_halfSign)
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology unitInterval

universe u



noncomputable def limitDistance {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {a : ℝ} (R : HarmonicRule E a) (g : E → ℝ) (ν : Measure ℝ) (ρ : ℝ) (n : ℕ) (x : Fin n → E) :
    ℝ≥0∞ :=
  wassersteinTwo (centredErrorLaw (R.terminalLaw g) n x)
    (if |√n * R.predictiveMean g n x| ≤ ρ then ν else gaussianReal 0 1)

section Switch

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [MeasurableEq E]
  {a : ℝ} {g : E → ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : HarmonicRule E a}
  (hA : ∀ n (x : Fin n → E), Function.Injective x →
    A.opinion n x = (polyaRule Q₀ ha).opinion n x)
  (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1) (ρ : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
  (hW : Tendsto (fun p : Σ n, Fin n → E =>
    wassersteinTwo (centredErrorLaw (A.terminalLaw g) p.1 p.2) ν)
      (distinctHistories (A.predictiveMean g)) (𝓝 0))

include hg1 hW



theorem tendsto_limitDistance_switch :
    Tendsto (fun p : Σ n, Fin n → E => limitDistance
      (switchRule A (polyaRule Q₀ ha) hA (measurableSet_centred Q₀ ha hg ρ)) g ν ρ p.1 p.2)
      (distinctHistories ((switchRule A (polyaRule Q₀ ha) hA
        (measurableSet_centred Q₀ ha hg ρ)).predictiveMean g)) (𝓝 0) := by
  classical
  have hG := measurableSet_centred Q₀ ha hg ρ
  refine ((tendsto_wassersteinTwo_switch_active Q₀ ha hA hG hg hg1 hW).if
    (tendsto_wassersteinTwo_switch_inactive Q₀ ha hA hG hg hg1)).congr' ?_
  filter_upwards [eventually_injective _] with p hp
  simp only [limitDistance, centred, HarmonicRule.predictiveMean, mem_ofPred_eq,
    switchRule_opinion_eq_polyaRule Q₀ ha hA hG _ _ hp]
  split_ifs with h
  exacts [ite_eq_left h, ite_eq_right h]

variable {P : Measure E} [IsProbabilityMeasure P] [NullSingletonClass P] (hP : ∫ z, g z ∂P = 0)

include hP

 
theorem vanishesInProbability_limitDistance_switch :
    VanishesInProbability P (limitDistance
      (switchRule A (polyaRule Q₀ ha) hA (measurableSet_centred Q₀ ha hg ρ)) g ν ρ) :=
  DistinctLimits.iid_transfer Q₀ ha _ (switchRule_opinion_eq_polyaRule Q₀ ha hA _) hg hg1 hP
    (tendsto_limitDistance_switch Q₀ ha hA hg hg1 ρ hW)

 
theorem ae_tendsto_limitDistance_switch :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => limitDistance
      (switchRule A (polyaRule Q₀ ha) hA (measurableSet_centred Q₀ ha hg ρ)) g ν ρ n
        (samplePrefix n ω)) atTop (𝓝 0) :=
  DistinctLimits.ae_transfer Q₀ ha _ (switchRule_opinion_eq_polyaRule Q₀ ha hA _) hg hg1 hP
    (tendsto_limitDistance_switch Q₀ ha hA hg hg1 ρ hW)

 
theorem tendsto_tilt_limitDistance_switch (h : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h) {x |
      ε ≤ limitDistance (switchRule A (polyaRule Q₀ ha) hA (measurableSet_centred Q₀ ha hg ρ)) g ν ρ
        n x}) atTop (𝓝 0) := by
  have h1 := tendsto_measure_of_eventually
    ((tendsto_limitDistance_switch Q₀ ha hA hg hg1 ρ hW).eventually_lt_const hε)
    (X := fun n (x : Fin n → E) => x)
    (μ := fun n => Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
    (fun n => ae_injective_pi _ n) fun η hη => DistinctLimits.mean_tilt Q₀ ha _
      (switchRule_opinion_eq_polyaRule Q₀ ha hA _) hg hg1 hP h hη
  simpa only [not_lt] using h1

end Switch

section Example

variable {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)




theorem limitDistance_boundedRangeRule :
    Tendsto (fun p : Σ n, Fin n → I =>
      limitDistance (boundedRangeRule ha hM) halfSign (clippedNormal (M + 2)) 1 p.1 p.2)
      (distinctHistories ((boundedRangeRule ha hM).predictiveMean halfSign)) (𝓝 0) ∧
    VanishesInProbability (volume : Measure I)
      (limitDistance (boundedRangeRule ha hM) halfSign (clippedNormal (M + 2)) 1) ∧
    ∀ (h : ℝ) (ε : ℝ≥0∞), 0 < ε → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => localTilt (volume : Measure I) (score volume halfSign) n h)
        {x | ε ≤ limitDistance (boundedRangeRule ha hM) halfSign (clippedNormal (M + 2)) 1 n x})
          atTop (𝓝 0) := by
  have hA := clippedPart_opinion ha hM
  have hW := tendsto_wassersteinTwo_clippedPart ha hM
  exact ⟨tendsto_limitDistance_switch volume ha hA measurable_halfSign halfSign_sq 1 hW,
    vanishesInProbability_limitDistance_switch volume ha hA measurable_halfSign halfSign_sq 1 hW
      integral_halfSign,
    fun h _ hε => tendsto_tilt_limitDistance_switch volume ha hA measurable_halfSign halfSign_sq 1
      hW integral_halfSign h hε⟩

end Example

end CovarianceLoss.BoundedShifts
