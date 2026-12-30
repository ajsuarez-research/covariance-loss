import CovarianceLoss.JointPath.Continuation
import CovarianceLoss.ProbabilityState

open MeasureTheory ProbabilityTheory CovarianceLoss.Dirichlet
open scoped ENNReal

namespace CovarianceLoss.JointPath

section Tests

variable {Ω H : Type*} [MeasurableSpace Ω] [mH : MeasurableSpace H]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → H}

theorem expectation_eq_lintegral {U : Ω → ℝ≥0∞} (hu : Measurable U) (hb : ∀ ω, U ω ≤ 1)
    (s : Set Ω) :
    ENNReal.ofReal (∫ ω in s, (U ω).toReal ∂P) = ∫⁻ ω in s, U ω ∂P := by
  have hi : Integrable (fun ω ↦ (U ω).toReal) P := integrable_toReal hu hb
  rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
  exact lintegral_congr fun ω ↦ ENNReal.ofReal_toReal ((hb ω).trans_lt ENNReal.one_lt_top).ne

theorem projects_of_condExp {U V : Ω → ℝ≥0∞} (hX : Measurable X)
    (hu : Measurable U) (hv : Measurable V) (hb : ∀ ω, U ω ≤ 1) (hc : ∀ ω, V ω ≤ 1)
    (h : (fun ω ↦ (V ω).toReal) =ᵐ[P] P[fun ω ↦ (U ω).toReal | mH.comap X]) :
    Projects P X U V := by
  have he : (P.withDensity U).map X = (P.withDensity V).map X := by
    ext s hs
    rw [Measure.map_apply hX hs, Measure.map_apply hX hs, withDensity_apply _ (hX hs),
      withDensity_apply _ (hX hs), ← expectation_eq_lintegral hu hb, ← expectation_eq_lintegral hv hc]
    have hm : MeasurableSet[mH.comap X] (X ⁻¹' s) := ⟨s, hs, rfl⟩
    rw [integral_congr_ae (ae_restrict_of_ae h),
      setIntegral_condExp hX.comap_le (integrable_toReal hu hb) hm]
  intro f hf
  have ha := congrArg (fun μ ↦ ∫⁻ x, f x ∂μ) he
  rw [lintegral_map hf hX, lintegral_map hf hX] at ha
  have hm : Measurable (fun ω ↦ f (X ω)) := hf.comp hX
  rw [lintegral_withDensity_eq_lintegral_mul P hu hm,
    lintegral_withDensity_eq_lintegral_mul P hv hm] at ha
  simpa only [Pi.mul_apply, mul_comm] using ha

end Tests

variable {H E : Type*} [MeasurableSpace H] [MeasurableSpace E]

abbrev Triple (E : Type*) [MeasurableSpace E] := ProbabilityMeasure E × E × ProbabilityMeasure E

def OneStepMean (ρ : Kernel H (Triple E)) : Prop :=
  ∀ (x : H) (A : Set E), MeasurableSet A →
    (fun z ↦ ((z.2.2 : Measure E) A).toReal) =ᵐ[ρ x]
      (ρ x)[fun z ↦ ((z.1 : Measure E) A).toReal |
        MeasurableSpace.comap (Prod.snd : Triple E → E × ProbabilityMeasure E) inferInstance]

theorem OneStepMean.barycentric {ρ : Kernel H (Triple E)} [IsMarkovKernel ρ]
    (h : OneStepMean ρ) {A : Set E} (hA : MeasurableSet A) :
    Barycentric ρ (fun s ↦ evaluation E s A) := by
  intro x
  have hm := (evaluation E).measurable_coe hA
  exact projects_of_condExp measurable_snd (hm.comp measurable_fst)
    (hm.comp measurable_snd.snd) (fun z ↦ prob_le_one (evaluation E) A z.1)
    (fun z ↦ prob_le_one (evaluation E) A z.2.2) (h x A hA)

theorem mixture_mean {ν : Kernel H (ProbabilityMeasure E)} [IsMarkovKernel ν]
    {q : Kernel H E} [IsMarkovKernel q]
    (h : ∀ x A, MeasurableSet A →
      (∫ p, ((p : Measure E) A).toReal ∂ν x) = (q x A).toReal) :
    evaluation E ∘ₖ ν = q := by
  ext x A hA
  rw [Kernel.comp_apply' _ _ _ hA]
  have he := expectation_eq_lintegral (P := ν x) ((evaluation E).measurable_coe hA)
    (prob_le_one (evaluation E) A) Set.univ
  rw [Measure.restrict_univ] at he
  rw [← he]
  exact (congrArg ENNReal.ofReal (h x A hA)).trans (ENNReal.ofReal_toReal (measure_ne_top _ _))

end CovarianceLoss.JointPath
