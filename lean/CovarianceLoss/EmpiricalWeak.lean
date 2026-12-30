import CovarianceLoss.PosteriorBarycenter
import CovarianceLoss.WeakCriterion
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure

open MeasureTheory ProbabilityTheory Filter Topology Finset
open CovarianceLoss.JointPath

namespace CovarianceLoss.GaussianInterval

universe u

variable {E : Type u} [MeasurableSpace E]

noncomputable def empiricalProbability (n : ℕ) (y : ℕ → E) : ProbabilityMeasure E :=
  ⟨(empiricalMeasure Nat.succ 0 n).map y,
    ⟨by rw [Measure.map_apply (measurable_of_countable y) MeasurableSet.univ]; simp⟩⟩

theorem empiricalProbability_integral (n : ℕ) (y : ℕ → E)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {Φ : E → H} (hΦ : StronglyMeasurable Φ) :
    (∫ z, Φ z ∂(empiricalProbability n y : Measure E)) =
      ((↑(n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), Φ (y i)) := by
  change ∫ z, Φ z ∂(empiricalMeasure Nat.succ 0 n).map y = _
  rw [integral_map (measurable_of_countable y).aemeasurable hΦ.aestronglyMeasurable,
    integral_empiricalMeasure_eq_birkhoffaverage]
  simp [birkhoffAverage, birkhoffSum, NNReal.smul_def, Nat.succ_iterate]

theorem empiricalProbability_mass (n : ℕ) (y : ℕ → E) {A : Set E} (hA : MeasurableSet A) :
    (empiricalProbability n y : Measure E).real A =
      (↑(n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), A.indicator (fun _ ↦ (1 : ℝ)) (y i) := by
  rw [← integral_indicator_one hA]
  exact empiricalProbability_integral n y (stronglyMeasurable_const.indicator hA)

theorem measurable_empiricalProbability (n : ℕ) :
    Measurable (empiricalProbability (E := E) n) := by
  apply Measurable.subtype_mk
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  change Measurable (fun y : ℕ → E ↦ (empiricalProbability n y : Measure E) A)
  have he (y : ℕ → E) : (empiricalProbability n y : Measure E) A =
      ENNReal.ofReal ((empiricalProbability n y : Measure E).real A) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  simp_rw [he, empiricalProbability_mass n _ hA]
  exact (Measurable.const_smul (Finset.measurable_fun_sum _ (fun i _ ↦
    (measurable_const.indicator hA).comp (measurable_pi_apply i))) (↑(n + 1 : ℕ) : ℝ)⁻¹).ennreal_ofReal

variable [TopologicalSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]

theorem ae_empiricalProbability_iid (P : Measure E) [IsProbabilityMeasure P] :
    ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ ↦ P),
      Tendsto (fun k ↦ empiricalProbability k y) atTop (𝓝 (⟨P, inferInstance⟩ : ProbabilityMeasure E)) := by
  apply ae_weak_of_ae_mass
  intro A hA
  let g := A.indicator (fun _ ↦ (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator hA.measurableSet
  have hi : Integrable g P := (integrable_const _).indicator hA.measurableSet
  filter_upwards [empiricalFeature_iid P hg hi] with y h
  have ht := h.1.comp (tendsto_add_atTop_nat 1)
  rw [show (∫ z, g z ∂P) = P.real A from integral_indicator_one hA.measurableSet] at ht
  simp_rw [empiricalProbability_mass _ _ hA.measurableSet]
  exact ht

variable [StandardBorelSpace E] [Nonempty E] {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)

omit [TopologicalSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] in
theorem HarmonicRule.ae_posteriorMean_mass (n : ℕ) (x : Fin n → E) {A : Set E}
    (hA : MeasurableSet A) :
    ∀ᵐ y ∂continuation (R.future n) x,
      Tendsto (fun k ↦ (R.future n k (withStart x k y)).real A) atTop
        (𝓝 ((R.posteriorMean ha n x y).real A)) ∧
      Tendsto (fun k ↦ (empiricalProbability k (joinedPath x y) : Measure E).real A) atTop
        (𝓝 ((R.posteriorMean ha n x y).real A)) := by
  let g := A.indicator (fun _ ↦ (1 : ℝ))
  have hg : StronglyMeasurable g := stronglyMeasurable_const.indicator hA
  have hi : Integrable g (R.opinion n x) := (integrable_const _).indicator hA
  have hb (z : E) : ‖g z‖ ≤ 1 := by
    by_cases hz : z ∈ A <;> simp [g, hz]
  filter_upwards [R.posteriorMean_limits ha n x hg hi] with y hy
  have hf (q : Measure E) : (∫ z, g z ∂q) = q.real A := integral_indicator_one hA
  have hs := hy.2.1
  have ht := (hy.2.2 ⟨1, hb⟩).1.comp (tendsto_add_atTop_nat 1)
  simp_rw [hf] at hs ht
  refine ⟨hs, ?_⟩
  simp_rw [empiricalProbability_mass _ _ hA]
  exact ht

omit [TopologicalSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]
  [StandardBorelSpace E] [Nonempty E] in
noncomputable def HarmonicRule.futureProbability (n : ℕ) (x : Fin n → E) (k : ℕ)
    (y : ℕ → E) : ProbabilityMeasure E := ⟨R.future n k (withStart x k y), inferInstance⟩

theorem HarmonicRule.ae_weak_limits (n : ℕ) (x : Fin n → E) :
    ∀ᵐ y ∂continuation (R.future n) x,
      let p : ProbabilityMeasure E := ⟨R.posteriorMean ha n x y, inferInstance⟩
      Tendsto (fun k ↦ empiricalProbability k (joinedPath x y)) atTop (𝓝 p) ∧
      Tendsto (fun k ↦ R.futureProbability n x k y)
        atTop (𝓝 p) := by
  apply Filter.Eventually.and
  · apply ae_weak_of_ae_mass
    exact fun A hA ↦ (R.ae_posteriorMean_mass ha n x hA.measurableSet).mono fun _ hy ↦ hy.2
  · apply ae_weak_of_ae_mass
    exact fun A hA ↦ (R.ae_posteriorMean_mass ha n x hA.measurableSet).mono fun _ hy ↦ hy.1

end CovarianceLoss.GaussianInterval
