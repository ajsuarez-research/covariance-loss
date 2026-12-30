import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.CDF

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal

namespace CovarianceLoss.Dirichlet

theorem borel_retract {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    [StandardBorelSpace S] {f : E → S} {g : S → E} (hf : Measurable f) (hg : Measurable g)
    (h : LeftInverse g f) : StandardBorelSpace E := by
  have hr : MeasurableSet (range f) := by
    have he : range f = {x | f (g x) = x} := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact congrArg f (h y), fun hx ↦ ⟨g x, hx⟩⟩
    rw [he]
    exact measurableSet_eq_fun (hf.comp hg) measurable_id
  have hem : MeasurableEmbedding f := MeasurableEmbedding.of_measurable_inverse_on_range
    hf hr (hg.comp measurable_subtypeVal) h
  let e := hem.equivRange
  let := hr.standardBorel
  let := upgradeStandardBorel (range f)
  let t : TopologicalSpace E := TopologicalSpace.induced e inferInstance
  refine ⟨⟨t, ⟨?_⟩, e.toEquiv.polishSpace_induced⟩⟩
  exact e.measurableEmbedding.comap_eq.symm.trans
    ((congrArg (MeasurableSpace.comap e) (eq_borel_upgradeStandardBorel (range f))).trans
      borel_comap.symm)

noncomputable def rationalCDF (μ : ProbabilityMeasure ℝ) (r : ℚ) : ℝ :=
  cdf (μ : Measure ℝ) r

theorem measurable_rationalCDF : Measurable rationalCDF := by
  refine Measurable.of_eval fun r ↦ ?_
  simp only [rationalCDF, cdf_eq_real, Measure.real]
  exact ((Measure.measurable_coe measurableSet_Iic).comp measurable_subtypeVal).ennreal_toReal

noncomputable def fromRationals (p : ℚ → ℝ) : ProbabilityMeasure ℝ :=
  ⟨(stieltjesOfMeasurableRat id measurable_id p).measure, inferInstance⟩

theorem measurable_fromRationals : Measurable fromRationals :=
  (measurable_measure_stieltjesOfMeasurableRat measurable_id).subtype_mk

theorem rational_right_limit (F : StieltjesFunction ℝ) (t : ℚ) :
    (⨅ r : Ioi t, F (r.val : ℝ)) = F (t : ℝ) := by
  let e : Ioi t ≃ {r : ℚ // (t : ℝ) < r} :=
    ⟨fun r ↦ ⟨r.val, Rat.cast_lt.mpr r.property⟩,
      fun r ↦ ⟨r.val, Rat.cast_lt.mp r.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h := e.iInf_comp (g := fun r ↦ F (r.val : ℝ))
  exact h.trans (F.iInf_rat_gt_eq (t : ℝ))

theorem rationalCDF_leftInverse : LeftInverse fromRationals rationalCDF := by
  intro μ
  let F := cdf (μ : Measure ℝ)
  have hp : IsRatStieltjesPoint id (rationalCDF μ) := by
    refine ⟨fun _ _ h ↦ F.mono (Rat.cast_le.mpr h), ?_, ?_, ?_⟩
    · exact (tendsto_cdf_atTop _).comp
        (tendsto_ratCast_atTop_iff (R := ℝ) (f := id) |>.mpr tendsto_id)
    · exact (tendsto_cdf_atBot _).comp
        (tendsto_ratCast_atBot_iff (R := ℝ) (f := id) |>.mpr tendsto_id)
    · exact rational_right_limit F
  have he : stieltjesOfMeasurableRat id measurable_id (rationalCDF μ) = F := by
    apply StieltjesFunction.ext
    intro x
    rw [← StieltjesFunction.iInf_rat_gt_eq, ← F.iInf_rat_gt_eq x]
    exact iInf_congr fun r ↦ (stieltjesOfMeasurableRat_eq measurable_id _ _).trans
      (toRatCDF_of_isRatStieltjesPoint hp _)
  apply Subtype.ext
  change (stieltjesOfMeasurableRat id measurable_id (rationalCDF μ)).measure = (μ : Measure ℝ)
  rw [he, show F = cdf (μ : Measure ℝ) from rfl, measure_cdf]

theorem probabilityMeasure_real_standardBorel : StandardBorelSpace (ProbabilityMeasure ℝ) :=
  borel_retract measurable_rationalCDF measurable_fromRationals rationalCDF_leftInverse

variable {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]

noncomputable def pushProbability {f : E → S} (hf : Measurable f)
    (q : ProbabilityMeasure E) : ProbabilityMeasure S :=
  ⟨(q : Measure E).map f, ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩

theorem measurable_pushProbability {f : E → S} (hf : Measurable f) :
    Measurable (pushProbability hf) :=
  ((Measure.measurable_map f hf).comp measurable_subtypeVal).subtype_mk

theorem pushProbability_leftInverse {f : E → S} {g : S → E} (hf : Measurable f)
    (hg : Measurable g) (h : LeftInverse g f) :
    LeftInverse (pushProbability hg) (pushProbability hf) := by
  intro q
  apply Subtype.ext
  change ((q : Measure E).map f).map g = (q : Measure E)
  rw [Measure.map_map hg hf, show g ∘ f = id from funext h, Measure.map_id]

theorem probabilityMeasure_standardBorel (E : Type*) [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] : StandardBorelSpace (ProbabilityMeasure E) := by
  let := probabilityMeasure_real_standardBorel
  have h := measurableEmbedding_embeddingReal E
  exact borel_retract (measurable_pushProbability h.measurable)
    (measurable_pushProbability h.measurable_invFun)
    (pushProbability_leftInverse _ _ h.leftInverse_invFun)

noncomputable def evaluation (E : Type*) [MeasurableSpace E] : Kernel (ProbabilityMeasure E) E :=
  ⟨fun q ↦ (q : Measure E), measurable_subtypeVal⟩

instance evaluation_markov : IsMarkovKernel (evaluation E) :=
  ⟨fun q ↦ show IsProbabilityMeasure (q : Measure E) from inferInstance⟩

theorem evaluation_apply (q : ProbabilityMeasure E) : evaluation E q = (q : Measure E) := rfl

end CovarianceLoss.Dirichlet
