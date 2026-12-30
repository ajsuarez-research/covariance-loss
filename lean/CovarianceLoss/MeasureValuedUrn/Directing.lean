import CovarianceLoss.DirectPosterior.PolishLaws
import CovarianceLoss.GaussianInterval.DirichletPrediction













namespace CovarianceLoss.MeasureValuedUrn

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace E]
  [StandardBorelSpace E] [Nonempty E] {X : ℕ → Ω → E} {T : Ω → ProbabilityMeasure E}



structure IsDirectedBy (μ : Measure Ω) (X : ℕ → Ω → E) (T : Ω → ProbabilityMeasure E) : Prop where
  measurable : Measurable T
  hasCondDistrib : HasCondDistrib (fun ω k => X k ω) T (drawSequence E) μ

namespace IsDirectedBy

variable [IsProbabilityMeasure μ]

 
theorem map_sequence (h : IsDirectedBy μ X T) (hX : ∀ n, Measurable (X n)) :
    μ.map (fun ω k => X k ω) = drawSequence E ∘ₘ μ.map T := by
  have h1 : Measurable fun ω k => X k ω := measurable_pi_iff.2 hX
  have h2 := congrArg Measure.snd h.hasCondDistrib.map_eq
  rwa [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd
    (h.measurable.prodMk h1)] at h2

 
theorem isExchangeable (h : IsDirectedBy μ X T) (hX : ∀ n, Measurable (X n)) :
    IsExchangeable μ X := by
  intro n σ
  have h1 : Measurable fun ω k => X k ω := measurable_pi_iff.2 hX
  have h2 (τ : Fin n → ℕ) : Measurable fun (y : ℕ → E) (i : Fin n) => y (τ i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have h3 := isExchangeable_drawSequence (E := E) (μ.map T) n σ
  rw [← h.map_sequence hX, Measure.map_map (h2 fun i => σ i) h1,
    Measure.map_map (h2 fun i => i) h1] at h3
  exact h3

 
theorem map_observation (h : IsDirectedBy μ X T) (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    μ.map (X n) = Dirichlet.evaluation E ∘ₘ μ.map T := by
  have h1 : Measurable fun ω k => X k ω := measurable_pi_iff.2 hX
  have h2 := congrArg (Measure.map fun y : ℕ → E => y n) (h.map_sequence hX)
  rw [Measure.map_map (measurable_pi_apply n) h1, Measure.map_comp _ _ (measurable_pi_apply n)]
    at h2
  refine Eq.trans h2 (congrArg (fun κ : Kernel (ProbabilityMeasure E) E => κ ∘ₘ μ.map T) ?_)
  ext m : 1
  rw [Kernel.map_apply _ (measurable_pi_apply n), drawSequence_apply]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (m : Measure E)) n).map_eq



theorem ae_tendsto_empirical [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
    (h : IsDirectedBy μ X T) (hX : ∀ n, Measurable (X n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalProbability n fun k => X k ω) atTop (𝓝 (T ω)) := by
  have hb : BorelSpace (ProbabilityMeasure E) := DirectPosterior.borelSpace_probabilityMeasure
  have hs : SecondCountableTopology (ProbabilityMeasure E) :=
    DirectPosterior.secondCountableTopology_probabilityMeasure
  have hm : MeasurableSet {p : ProbabilityMeasure E × (ℕ → E) |
      Tendsto (fun n => empiricalProbability n p.2) atTop (𝓝 p.1)} :=
    measurableSet_tendsto_fun (fun n => (measurable_empiricalProbability n).comp measurable_snd)
      measurable_fst
  have h1 : ∀ᵐ p ∂(μ.map T ⊗ₘ drawSequence E),
      Tendsto (fun n => empiricalProbability n p.2) atTop (𝓝 p.1) :=
    (Measure.ae_compProd_iff hm).2 (ae_of_all _ fun m =>
      ae_empiricalProbability_iid (m : Measure E))
  have h2 : Measurable fun ω => (T ω, fun k => X k ω) :=
    h.measurable.prodMk (measurable_pi_iff.2 hX)
  rw [← h.hasCondDistrib.map_eq] at h1
  exact ae_of_ae_map h2.aemeasurable h1

end IsDirectedBy

end CovarianceLoss.MeasureValuedUrn
