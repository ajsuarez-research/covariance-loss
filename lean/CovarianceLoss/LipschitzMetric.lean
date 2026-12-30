import CovarianceLoss.LipschitzLower
import CovarianceLoss.DirectPosterior.PolishLaws

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : ProbabilityMeasure E)

omit [BorelSpace E] in
noncomputable def boundedLipschitzDist : ℝ :=
  (boundedLipschitz (μ : Measure E) (ν : Measure E)).toReal

theorem boundedLipschitzDist_le_levy :
    boundedLipschitzDist μ ν ≤ 3 * dist (LevyProkhorov.ofMeasure μ) (LevyProkhorov.ofMeasure ν) := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num)
    (levyProkhorovEDist_ne_top (μ : Measure E) (ν : Measure E)))
      (boundedLipschitz_le_three_levy (μ : Measure E) (ν : Measure E))
  rw [ENNReal.toReal_mul] at h
  norm_num at h
  exact h

theorem levy_le_sqrt_boundedLipschitzDist :
    dist (LevyProkhorov.ofMeasure μ) (LevyProkhorov.ofMeasure ν) ≤
      Real.sqrt (boundedLipschitzDist μ ν) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (levy_le_sqrt_boundedLipschitz (μ : Measure E) (ν : Measure E))
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h
  exact h

variable [SecondCountableTopology E]

theorem isOpen_iff_boundedLipschitzDist (s : Set (ProbabilityMeasure E)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, boundedLipschitzDist x y < ε → y ∈ s := by
  let e : ProbabilityMeasure E ≃ₜ LevyProkhorov (ProbabilityMeasure E) :=
    LevyProkhorov.probabilityMeasureHomeomorph
  rw [← e.isOpen_image, Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨r, hr, hsub⟩ := h _ (mem_image_of_mem e hx)
    refine ⟨r ^ 2, by positivity, fun y hy => ?_⟩
    have hm : e y ∈ ball (e x) r := by
      rw [mem_ball, dist_comm]
      exact lt_of_le_of_lt (levy_le_sqrt_boundedLipschitzDist x y)
        ((Real.sqrt_lt ENNReal.toReal_nonneg hr.le).mpr hy)
    exact (e.injective.mem_set_image.mp (hsub hm))
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, hball⟩ := h _ hx
    refine ⟨r / 3, by positivity, ?_⟩
    intro p hp
    obtain ⟨y, rfl⟩ := e.surjective p
    rw [mem_ball, dist_comm] at hp
    refine mem_image_of_mem e (hball y ?_)
    exact lt_of_le_of_lt (boundedLipschitzDist_le_levy x y)
      (by change 3 * dist (e x) (e y) < r; linarith)

@[instance_reducible]
noncomputable def boundedLipschitzMetric : MetricSpace (ProbabilityMeasure E) :=
  MetricSpace.ofDistTopology boundedLipschitzDist
    (fun x => by simp [boundedLipschitzDist, boundedLipschitz])
    (fun x y => by rw [boundedLipschitzDist, boundedLipschitzDist, boundedLipschitz_comm])
    (fun x y z => by
      have h₁ := boundedLipschitz_ne_top (x : Measure E) (y : Measure E)
      have h₂ := boundedLipschitz_ne_top (y : Measure E) (z : Measure E)
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩)
        (boundedLipschitz_triangle (x : Measure E) (y : Measure E) (z : Measure E))
      rw [ENNReal.toReal_add h₁ h₂] at h
      exact h)
    isOpen_iff_boundedLipschitzDist
    (fun x y h => by
      have ht := levy_le_sqrt_boundedLipschitzDist x y
      rw [h, Real.sqrt_zero] at ht
      exact LevyProkhorov.probabilityMeasureHomeomorph.injective
        (dist_eq_zero.mp (le_antisymm ht dist_nonneg)))

theorem completeSpace_boundedLipschitz [CompleteSpace E] :
    letI := boundedLipschitzMetric (E := E)
    CompleteSpace (ProbabilityMeasure E) := by
  let e : ProbabilityMeasure E ≃ₜ LevyProkhorov (ProbabilityMeasure E) :=
    LevyProkhorov.probabilityMeasureHomeomorph
  have : CompleteSpace (LevyProkhorov (ProbabilityMeasure E)) :=
    DirectPosterior.completeSpace_levyProkhorov
  let := boundedLipschitzMetric (E := E)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc : CauchySeq (e ∘ u) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    exact lt_of_le_of_lt (levy_le_sqrt_boundedLipschitzDist (u m) (u n))
      ((Real.sqrt_lt ENNReal.toReal_nonneg hε.le).mpr (hN m hm n hn))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨e.symm a, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ha (ε / 3) (by positivity)] with n hn
  refine lt_of_le_of_lt (boundedLipschitzDist_le_levy (u n) (e.symm a)) ?_
  change 3 * dist (e (u n)) (e (e.symm a)) < ε
  rw [e.apply_symm_apply]
  exact (lt_div_iff₀' (by norm_num : (0 : ℝ) < 3)).mp hn

theorem secondCountable_boundedLipschitz :
    letI := boundedLipschitzMetric (E := E)
    SecondCountableTopology (ProbabilityMeasure E) :=
  DirectPosterior.secondCountableTopology_probabilityMeasure

theorem tendsto_iff_boundedLipschitz {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure E} {Q : ProbabilityMeasure E} :
    Tendsto P l (𝓝 Q) ↔
      Tendsto (fun i => boundedLipschitz (P i : Measure E) (Q : Measure E)) l (𝓝 0) := by
  let := boundedLipschitzMetric (E := E)
  have he (i : ι) : ENNReal.ofReal (dist (P i) Q) =
      boundedLipschitz (P i : Measure E) (Q : Measure E) :=
    ENNReal.ofReal_toReal (boundedLipschitz_ne_top _ _)
  constructor
  · intro h
    have ht := ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp h)
    simp only [he, ENNReal.ofReal_zero] at ht
    exact ht
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))] with i hi
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp ((he i).trans_lt hi)

end CovarianceLoss.GaussianInterval
