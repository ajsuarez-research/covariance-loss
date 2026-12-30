import CovarianceLoss.OccupationPosterior
import CovarianceLoss.GaussianInterval.PosteriorLaw

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet
open CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)
  (ha : 0 < a) [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

include ha

theorem terminalLaw_occupation (n : ℕ) (x : Fin n → E) {f : E → ℝ}
    (hf : Measurable f) (hi : Integrable f (R.opinion n x)) :
    R.terminalLaw f n x =
      (R.occupationPosterior n x).map
        (fun p : ProbabilityMeasure E ↦ ∫ z, f z ∂(p : Measure E)) := by
  have hm : Measurable (joinedPath x) :=
    (measurable_joinedPath n).comp measurable_prodMk_left
  have hg : Measurable (fun p : ProbabilityMeasure E ↦ ∫ z, f z ∂(p : Measure E)) :=
    (hf.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable
  rw [R.terminalLaw_apply hf, R.occupationPosterior_apply,
    Measure.map_map hg (R.measurable_occupation.comp hm)]
  apply Measure.map_congr
  filter_upwards [R.occupation_eq_posteriorMean ha n x,
    R.posteriorMean_limits ha n x hf.stronglyMeasurable hi] with y he ht
  simp only [Function.comp_apply, he]
  exact ht.2.1.limsup_eq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

theorem terminalFeature_occupation (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ (R.opinion n x)) :
    (continuation (R.future n) x).map (R.terminalFeature Φ n x) =
      (R.occupationPosterior n x).map
        (fun p : ProbabilityMeasure E ↦ ∫ z, Φ z ∂(p : Measure E)) := by
  have hm : Measurable (joinedPath x) :=
    (measurable_joinedPath n).comp measurable_prodMk_left
  have hg : Measurable (fun p : ProbabilityMeasure E ↦ ∫ z, Φ z ∂(p : Measure E)) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  rw [R.occupationPosterior_apply, Measure.map_map hg (R.measurable_occupation.comp hm)]
  apply Measure.map_congr
  filter_upwards [R.occupation_eq_posteriorMean ha n x,
    R.posteriorMean_feature ha n x hΦ hi] with y he ht
  simp only [Function.comp_apply, he]
  exact ht.2

theorem terminalLaw_inner (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ (R.opinion n x)) (u : H) :
    R.terminalLaw (fun y ↦ ⟪u, Φ y⟫) n x =
      (continuation (R.future n) x).map (fun y ↦ ⟪u, R.terminalFeature Φ n x y⟫) := by
  have hf : Measurable (fun y ↦ ⟪u, Φ y⟫) := (stronglyMeasurable_const.inner hΦ).measurable
  have hq : Integrable Φ (evaluation E ∘ₘ R.occupationPosterior n x) := by
    rwa [R.occupationPosterior_barycenter ha]
  have hm := (R.stronglyMeasurable_terminalFeature hΦ n x).measurable
  have hu : Measurable (fun z : H ↦ ⟪u, z⟫) := by fun_prop
  have hv : Measurable (fun p : ProbabilityMeasure E ↦ ∫ z, Φ z ∂(p : Measure E)) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  change _ = (continuation (R.future n) x).map ((fun z ↦ ⟪u, z⟫) ∘ R.terminalFeature Φ n x)
  rw [R.terminalLaw_occupation ha n x hf (hi.const_inner u),
    ← Measure.map_map hu hm, R.terminalFeature_occupation ha n x hΦ hi, Measure.map_map hu hv]
  apply Measure.map_congr
  filter_upwards [Measure.ae_integrable_of_integrable_comp hq] with p hp
  exact integral_inner hp u

theorem equalTailed_inner (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ (R.opinion n x)) (u : H) (α : ℝ) :
    let ξ := fun p ↦ sInf {t : ℝ | p ≤ (continuation (R.future n) x).real
      {y | ⟪u, R.terminalFeature Φ n x y⟫ ≤ t}}
    equalTailed (R.terminalLaw (fun y ↦ ⟪u, Φ y⟫) n x) α =
      Set.Icc (ξ (α / 2)) (ξ (1 - α / 2)) := by
  intro ξ
  let g := fun y ↦ ⟪u, R.terminalFeature Φ n x y⟫
  have hg : Measurable g :=
    (stronglyMeasurable_const.inner (R.stronglyMeasurable_terminalFeature hΦ n x)).measurable
  have he (p : ℝ) : lawQuantile ((continuation (R.future n) x).map g) p = ξ p := by
    have he' (t : ℝ) : ((continuation (R.future n) x).map g).real (Set.Iic t) =
        (continuation (R.future n) x).real {y | g y ≤ t} := by
      rw [Measure.real, Measure.map_apply hg measurableSet_Iic]
      rfl
    unfold lawQuantile
    simp_rw [he']
    rfl
  rw [equalTailed, R.terminalLaw_inner ha n x hΦ hi u, he, he]

end CovarianceLoss.GaussianInterval.HarmonicRule
