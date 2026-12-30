import CovarianceLoss.GaussianInterval.DistinctLimits
import CovarianceLoss.TransportWeak

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.DistinctLimits

open HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} {g : E → ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
  (ha : 0 < a) (A : HarmonicRule E a)
  (hA : ∀ n (x : Fin n → E), Function.Injective x → A.opinion n x = (polyaRule Q₀ ha).opinion n x)
  (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)
variable {P : Measure E} [IsProbabilityMeasure P] [NullSingletonClass P] (hP : ∫ z, g z ∂P = 0)
variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  (hW : Tendsto (fun p : Σ n, Fin n → E =>
    wassersteinTwo (centredErrorLaw (A.terminalLaw g) p.1 p.2) ν)
    (distinctHistories (A.predictiveMean g)) (𝓝 0))

include hA hg hg1 hP

omit [IsProbabilityMeasure ν] in
include hW in
theorem wasserstein_tilt (h : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h) {x |
      ε ≤ wassersteinTwo (centredErrorLaw (A.terminalLaw g) n x) ν})
        atTop (𝓝 0) := by
  have hW' := hW.eventually_lt_const hε
  have hT := tendsto_measure_of_eventually hW' (X := fun n (x : Fin n → E) => x)
    (μ := fun n => Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
    (fun n => ae_injective_pi _ n) fun η hη => mean_tilt Q₀ ha A hA hg hg1 hP h hη
  simpa only [not_lt] using hT

include hW in
theorem quantile_tilt (h : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hcont : ContinuousAt (lawQuantile ν) p) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h) {x |
      η ≤ |lawQuantile (centredErrorLaw (A.terminalLaw g) n x) p -
        lawQuantile ν p|}) atTop (𝓝 0) := by
  have := A.isMarkovKernel_terminalLaw hg
  have hw : Tendsto (fun p : Σ n, Fin n → E =>
      (centredErrorLaw (A.terminalLaw g) p.1 p.2).toProbabilityMeasure)
      (distinctHistories (A.predictiveMean g)) (𝓝 ν.toProbabilityMeasure) := by
    refine tendsto_of_seq_tendsto fun s hs => ?_
    exact tendsto_weak_of_wassersteinTwo (hW.comp hs)
  have hQ := tendsto_lawQuantile_of_continuousAt hw hp hcont
  have hT := tendsto_measure_of_eventually (hQ.eventually (Metric.ball_mem_nhds _ hη))
    (X := fun n (x : Fin n → E) => x)
    (μ := fun n => Measure.pi fun _ : Fin n => localTilt P (score P g) n h)
    (fun n => ae_injective_pi _ n) fun η hη => mean_tilt Q₀ ha A hA hg hg1 hP h hη
  refine hT.congr fun n => ?_
  congr 1
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, not_lt, Real.dist_eq]
  rfl

theorem sampling_tilt (h s t : ℝ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P g) n h) {x |
      √n * (∫ y, g y ∂(localTilt P (score P g) n h) -
        ∫ y, y ∂(A.terminalLaw g n x)) ∈ Icc s t}) atTop
      (𝓝 (gaussianReal 0 1 (Icc s t))) := by
  refine (tendsto_measure_sub_urnExitRule (P := P) Q₀ ha hg (z := 1) hg1 hP h s t).congr
    fun n => measure_congr ?_
  filter_upwards [ae_injective_pi (localTilt P (score P g) n h) n] with x hi
  have hb := abs_le_one_of_sq_eq_one hg1
  simp only [integral_terminalLaw _ ha hg hb, urnExitRule_opinion_of_injective Q₀ ha hg hi,
    hA n x hi]

include hW in
theorem coverage_tilt {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hL : ContinuousAt (lawQuantile ν) (α / 2)) (hU : ContinuousAt (lawQuantile ν) (1 - α / 2)) (h : ℝ) :
    Tendsto (fun n => coverageProb P g (A.terminalLaw g) n h α) atTop
      (𝓝 (gaussianReal 0 1 (Icc (lawQuantile ν (α / 2))
        (lawQuantile ν (1 - α / 2))))) := by
  have hl : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hu : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have := A.isMarkovKernel_terminalLaw hg
  have hN := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hr : ∀ᶠ n : ℕ in atTop, 0 < √(n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  exact tendsto_coverage_of_quantiles hr hα
    (fun η hη => quantile_tilt Q₀ ha A hA hg hg1 hP hW h hl hL hη)
    (fun η hη => quantile_tilt Q₀ ha A hA hg hg1 hP hW h hu hU hη)
    (sampling_tilt Q₀ ha A hA hg hg1 hP h)

omit [Nonempty E] in
theorem iid_transfer {X : ∀ n, (Fin n → E) → ℝ≥0∞}
    (hX : Tendsto (fun p : Σ n, Fin n → E => X p.1 p.2)
      (distinctHistories (A.predictiveMean g)) (𝓝 0)) :
    VanishesInProbability P X := by
  intro ε hε
  have hm : ConvergesInProbability P (A.predictiveMean g) 0 := by
    rw [convergesInProbability_iff]
    exact tendstoInMeasure_of_tendsto_ae (fun n =>
      ((A.measurable_predictiveMean hg n).comp
        (measurable_samplePrefix n)).aestronglyMeasurable)
      ((ae_mean_variance Q₀ ha A hA hg hg1 hP).mono fun _ hh => hh.1)
  have h := tendsto_measure_of_eventually (hX.eventually_lt_const hε)
    (X := fun n => samplePrefix (E := E) n) (μ := fun _ => Measure.infinitePi fun _ : ℕ => P)
    (fun n => (ae_injective_samplePrefix P).mono fun _ hw => hw n)
    fun η hη => hm.tendsto_measure_le_abs hη
  simpa only [not_lt] using h

omit [IsProbabilityMeasure ν] in
include hW in
theorem iid_wasserstein :
    VanishesInProbability P fun n x => wassersteinTwo
      (centredErrorLaw (A.terminalLaw g) n x) ν :=
  iid_transfer Q₀ ha A hA hg hg1 hP hW

include hW in
theorem iid_loss (hi : Integrable (fun z => z ^ 2) ν) :
    ConvergesInProbability P (A.futureLoss g) (1 - ∫ z, z ^ 2 ∂ν) := by
  apply iid_transfer Q₀ ha A hA hg hg1 hP
  have h := (A.tendsto_futureLoss_of_wassersteinTwo ha hg hg1 hi (tendsto_length _)
    (tendsto_statistic _) hW).sub_const (1 - ∫ z, z ^ 2 ∂ν)
  rw [sub_self] at h
  simpa only [abs_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h.abs

omit [Nonempty E] in
theorem ae_transfer {Y : Type*} [TopologicalSpace Y] {F : (Σ n, Fin n → E) → Y} {b : Y}
    (hF : Tendsto F (distinctHistories (A.predictiveMean g)) (𝓝 b)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => F ⟨n, samplePrefix n ω⟩) atTop (𝓝 b) := by
  filter_upwards [ae_distinct Q₀ ha A hA hg hg1 hP] with ω hw
  exact hF.comp hw

include hW in
theorem ae_wasserstein_loss (hi : Integrable (fun z => z ^ 2) ν) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => wassersteinTwo (centredErrorLaw (A.terminalLaw g) n (samplePrefix n ω)) ν)
        atTop (𝓝 0) ∧
      Tendsto (fun n => A.futureLoss g n (samplePrefix n ω)) atTop (𝓝 (1 - ∫ z, z ^ 2 ∂ν)) := by
  have hl := A.tendsto_futureLoss_of_wassersteinTwo ha hg hg1 hi (tendsto_length _)
    (tendsto_statistic _) hW
  exact (ae_transfer Q₀ ha A hA hg hg1 hP hW).and (ae_transfer Q₀ ha A hA hg hg1 hP hl)

end CovarianceLoss.GaussianInterval.DistinctLimits
