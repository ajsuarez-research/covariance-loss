import CovarianceLoss.BoundedLipschitz
import CovarianceLoss.GaussianInterval.TriggerStates
import CovarianceLoss.GaussianInterval.TriggerVector









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

 
theorem tendsto_boundedLipschitz_of_wassersteinTwo {H ι : Type*} [NormedAddCommGroup H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {l : Filter ι}
    {L : ι → Measure H} {ν : Measure H} (h : Tendsto (fun i => wassersteinTwo (L i) ν) l (𝓝 0)) :
    Tendsto (fun i => boundedLipschitz (L i) ν) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun i => boundedLipschitz_le_wassersteinTwo (L i) ν



theorem ThreeState.ae_tendsto_boundedLipschitz {a : ℝ} (Q₀ : Measure (Fin 3))
    [IsProbabilityMeasure Q₀] (ha : 0 < a) (hη : 0 < a * Q₀.real {2}) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => law), Tendsto (fun n => boundedLipschitz
      (centredErrorLaw ((rule Q₀ ha).terminalLaw contrast) n (samplePrefix n ω))
      (triggerLaw 1 (a * Q₀.real {2}) 1)) atTop (𝓝 0) :=
  (ThreeState.ae_tendsto_wassersteinTwo Q₀ ha hη).mono fun _ h =>
    tendsto_boundedLipschitz_of_wassersteinTwo h

end CovarianceLoss.GaussianInterval
