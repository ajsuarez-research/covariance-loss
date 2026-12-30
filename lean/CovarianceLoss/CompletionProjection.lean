import CovarianceLoss.HorizonBalance

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {Φ : E → H}

noncomputable def latentMeasure (n k : ℕ) : Kernel (CoupledPath (Fin n → E) E) E :=
  (evaluation E).comap (latent k) (measurable_latent k)

instance latentMeasure_markov (n k : ℕ) :
    IsMarkovKernel (latentMeasure (E := E) n k) := by
  unfold latentMeasure
  infer_instance

abbrev completionSpace (n k : ℕ) : MeasurableSpace (CoupledPath (Fin n → E) E) :=
  MeasurableSpace.comap (fun ω ↦ (history k ω, latent k ω)) inferInstance

theorem completionSpace_le (n k : ℕ) :
    completionSpace (E := E) n k ≤ (inferInstance : MeasurableSpace (CoupledPath (Fin n → E) E)) :=
  measurable_iff_comap_le.mp ((measurable_history k).prodMk (measurable_latent k))

theorem measurable_latentMeasure (n k : ℕ) :
    Measurable[completionSpace n k] (fun ω ↦ latentMeasure (E := E) n k ω) := by
  have h : Measurable[completionSpace n k]
      (fun ω : CoupledPath (Fin n → E) E ↦ (history k ω, latent k ω)) :=
    Measurable.of_comap_le le_rfl
  have hl := measurable_snd.comp h
  exact (evaluation E).measurable.comp hl

variable [StandardBorelSpace E] [Nonempty E] {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)

theorem jointLaw_latent_mixture (n : ℕ) (x : Fin n → E) (k : ℕ) :
    latentMeasure n k ∘ₘ R.jointLaw ha n x = R.opinion n x := by
  have he := restricted_mixture_eq (M := initialMeasure (Fin n → E) E)
    (Q := latentMeasure n k) (μ := R.jointLaw ha n x) (completionSpace_le n k)
    (R.jointLaw_latent ha n x k).2 Set.univ .univ
  rw [Measure.restrict_univ] at he
  exact he.trans (mixture_of_rectangles (s := a + n) (by positivity)
    (rectangles_of_beta (by positivity) (R.jointLaw_initial_beta ha n x)))

theorem jointLaw_completion_projection (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let X := fun i ω ↦ ∫ y, Φ y ∂latentMeasure n i ω
    X k =ᵐ[μ] μ[X 0 | completionSpace n k] := by
  have hm : Integrable Φ (latentMeasure n 0 ∘ₘ R.jointLaw ha n x) := by
    rwa [R.jointLaw_latent_mixture ha]
  exact feature_condExp (M := latentMeasure n 0) (completionSpace_le n k)
    (measurable_latentMeasure n k) (R.jointLaw_latent ha n x k).2 hΦ hm

end CovarianceLoss.GaussianInterval.HarmonicRule
