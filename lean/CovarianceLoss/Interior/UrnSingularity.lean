import CovarianceLoss.GaussianInterval.BayesianBootstrap
import CovarianceLoss.GaussianInterval.FiniteCoverage
import CovarianceLoss.GaussianInterval.PolyaPosterior















namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {A : Set E}

 
noncomputable def frequency (A : Set E) (n : ℕ) (ω : ℕ → E) : ℝ :=
  empMean (A.indicator 1) n (samplePrefix n ω)

 
noncomputable def limitFrequency (A : Set E) (ω : ℕ → E) : ℝ :=
  limsup (fun n => frequency A n ω) atTop

theorem measurable_limitFrequency (hA : MeasurableSet A) :
    Measurable (limitFrequency A : (ℕ → E) → ℝ) := by
  refine Measurable.limsup fun n => ?_
  exact ((Finset.measurable_fun_sum _ fun i _ => (measurable_one.indicator hA).comp
    (measurable_pi_apply i)).const_mul _).comp (measurable_samplePrefix n)

 
theorem ae_tendsto_frequency (hA : MeasurableSet A) (P : Measure E) [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => frequency A n ω) atTop (𝓝 (P.real A)) := by
  have h := ae_tendsto_empMean (P := P) (measurable_one.indicator hA)
    ((integrable_const (1 : ℝ)).indicator hA)
  rwa [integral_indicator_one hA] at h

 
theorem sampling_frequency_eq_one (hA : MeasurableSet A) (P : Measure E) [IsProbabilityMeasure P] :
    (Measure.infinitePi fun _ : ℕ => P)
      {ω | Tendsto (fun n => frequency A n ω) atTop (𝓝 (P.real A))} = 1 :=
  (measure_congr (eventuallyEqSet_univ.2 (ae_tendsto_frequency hA P))).trans measure_univ

variable [StandardBorelSpace E] [Nonempty E] {a : ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
  (ha : 0 < a)

 
theorem map_limitFrequency_workingLaw (hA : MeasurableSet A) (h0 : 0 < Q₀.real A)
    (h1 : Q₀.real A < 1) : (HarmonicRule.polyaRule Q₀ ha).workingLaw.map (limitFrequency A) =
      betaMeasure (a * Q₀.real A) (a * (1 - Q₀.real A)) := by
  have hL := measurable_limitFrequency hA
  have hev : Measurable fun m : ProbabilityMeasure E => (evaluation E m).real A :=
    ((evaluation E).measurable_coe hA).ennreal_toReal
  have h2 := stickLaw_beta ha Q₀ A hA
  rw [ite_eq_right h0.ne', ite_eq_right h1.ne] at h2
  rw [HarmonicRule.workingLaw_polyaRule, ← h2]
  refine Measure.ext fun s hs => ?_
  have h3 (m : ProbabilityMeasure E) : drawSequence E m (limitFrequency A ⁻¹' s) =
      ((fun m : ProbabilityMeasure E => (evaluation E m).real A) ⁻¹' s).indicator 1 m := by
    have h4 : ∀ᵐ ω ∂(drawSequence E m), limitFrequency A ω = (evaluation E m).real A := by
      filter_upwards [ae_tendsto_frequency hA (m : Measure E)] with ω hω using hω.limsup_eq
    by_cases hm : (evaluation E m).real A ∈ s
    · rw [Set.indicator_of_mem (by exact hm), Pi.one_apply,
        ← measure_univ (μ := drawSequence E m)]
      refine measure_congr (eventuallyEqSet_univ.2 (h4.mono fun ω hω => ?_))
      rwa [hω]
    · rw [Set.indicator_of_notMem (by exact hm)]
      refine measure_eq_zero_iff_ae_notMem.2 (h4.mono fun ω hω => ?_)
      rwa [Set.mem_preimage, hω]
  rw [Measure.map_apply hL hs, Measure.map_apply hev hs,
    Measure.bind_apply (hL hs) (drawSequence E).aemeasurable]
  simp only [h3]
  exact lintegral_indicator_one (hev hs)



theorem working_frequency_eq_zero (hA : MeasurableSet A) (h0 : 0 < Q₀.real A)
    (h1 : Q₀.real A < 1) (p : ℝ) : (HarmonicRule.polyaRule Q₀ ha).workingLaw
      {ω | Tendsto (fun n => frequency A n ω) atTop (𝓝 p)} = 0 := by
  refine measure_mono_null (t := limitFrequency A ⁻¹' {p}) (fun ω hω => hω.limsup_eq) ?_
  rw [← Measure.map_apply (measurable_limitFrequency hA) (measurableSet_singleton p),
    map_limitFrequency_workingLaw Q₀ ha hA h0 h1]
  exact betaMeasure_absolutelyContinuous _ _ (measure_singleton p)



theorem mutuallySingular_workingLaw (hA : MeasurableSet A) (h0 : 0 < Q₀.real A)
    (h1 : Q₀.real A < 1) (P : Measure E) [IsProbabilityMeasure P] :
    (HarmonicRule.polyaRule Q₀ ha).workingLaw ⟂ₘ Measure.infinitePi fun _ : ℕ => P := by
  refine ⟨limitFrequency A ⁻¹' {P.real A},
    measurable_limitFrequency hA (measurableSet_singleton _), ?_, ?_⟩
  · rw [← Measure.map_apply (measurable_limitFrequency hA) (measurableSet_singleton _),
      map_limitFrequency_workingLaw Q₀ ha hA h0 h1]
    exact betaMeasure_absolutelyContinuous _ _ (measure_singleton _)
  · refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_tendsto_frequency hA P] with ω hω h
    exact h hω.limsup_eq

end CovarianceLoss.Interior
