import CovarianceLoss.RestartLaw

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet
open CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)
  (ha : 0 < a) [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

include ha

theorem occupation_mass_condExp {n m : ℕ} (h : n ≤ m) (x : Fin n → E)
    {A : Set E} (hA : MeasurableSet A) :
    let μ := R.specifiedContinuation n x
    let ℱ := MeasurableSpace.comap (samplePrefix (E := E) m) inferInstance
    (fun y ↦ (R.opinion m (samplePrefix m y) A).toReal) =ᵐ[μ]
      μ[fun y ↦ ((R.occupation y : Measure E) A).toReal | ℱ] := by
  intro μ ℱ
  let F := fun q : ProbabilityMeasure E ↦ (evaluation E q A).toReal
  have hF : StronglyMeasurable F :=
    ((evaluation E).measurable_coe hA).ennreal_toReal.stronglyMeasurable
  have hi : Integrable (fun y ↦ F (R.occupation y)) μ := by
    refine Integrable.of_bound (hF.comp_measurable R.measurable_occupation).aestronglyMeasurable
      1 (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact measureReal_le_one
  have hx := measurable_samplePrefix (E := E) m
  have hy := R.measurable_occupation.aemeasurable (μ := μ)
  have he := ae_of_ae_map hx.aemeasurable
    ((hasCondDistrib_iff_condDistrib_ae_eq hx.aemeasurable hy).mp (R.occupation_restart h x))
  have hc := condExp_ae_eq_integral_condDistrib hx hy hF hi
  filter_upwards [he, hc] with y hq ht
  refine Eq.trans ?_ ht.symm
  rw [hq, ← R.occupationPosterior_barycenter ha m (samplePrefix m y),
    Measure.bind_apply hA (evaluation E).aemeasurable, ← integral_toReal
      ((evaluation E).measurable_coe hA).aemeasurable
      (Eventually.of_forall fun q ↦ measure_lt_top (evaluation E q) A)]

theorem occupation_condExp {n m : ℕ} (h : n ≤ m) (x : Fin n → E)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {Φ : E → H} (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ (R.opinion n x)) :
    let μ := R.specifiedContinuation n x
    let ℱ := MeasurableSpace.comap (samplePrefix (E := E) m) inferInstance
    (fun y ↦ ∫ z, Φ z ∂R.opinion m (samplePrefix m y)) =ᵐ[μ]
      μ[fun y ↦ ∫ z, Φ z ∂(R.occupation y : Measure E) | ℱ] := by
  intro μ ℱ
  let M := (evaluation E).comap R.occupation R.measurable_occupation
  let Q := (R.opinion m).comap (samplePrefix m) (measurable_samplePrefix m)
  have he : M ∘ₘ μ = R.opinion n x := by
    rw [← R.occupationPosterior_barycenter ha n x, occupationPosterior,
      Kernel.map_apply _ R.measurable_occupation,
      Measure.bind_map R.measurable_occupation.aemeasurable (evaluation E).aemeasurable]
    rfl
  have hi' : Integrable Φ (M ∘ₘ μ) := he.symm ▸ hi
  have hm : Measurable[ℱ] (samplePrefix (E := E) m) := Measurable.of_comap_le le_rfl
  have hQ : Measurable[ℱ] (fun y ↦ Q y) := (R.opinion m).measurable.comp hm
  exact feature_condExp (M := M) (Q := Q) (measurable_samplePrefix m).comap_le
    hQ (fun _ hA ↦ R.occupation_mass_condExp ha h x hA) hΦ hi'

end CovarianceLoss.GaussianInterval.HarmonicRule
