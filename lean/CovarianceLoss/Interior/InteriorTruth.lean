import CovarianceLoss.Interior.BallCoverage
import CovarianceLoss.Interior.Calibration
import CovarianceLoss.StationaryCovariance











namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.CovarianceOrder
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {P : Measure E} [IsProbabilityMeasure P]

 
theorem covariance_coordinate (i j : E) : cov[(coordinate E · i), (coordinate E · j); P] =
    probabilityCovariance (fun y => P.real {y}) i j := by
  have hm (k : E) : MemLp (coordinate E · k) 2 P := MemLp.of_discrete
  have h1 (k : E) : ∫ y, coordinate E y k ∂P = P.real {k} := by
    rw [integral_eq_sum_massVec]
    simp [coordinate_apply, Matrix.one_apply]
  rw [covariance_eq_sub (hm i) (hm j), h1, h1, probabilityCovariance, Matrix.sub_apply,
    Matrix.vecMulVec_apply, integral_eq_sum_massVec]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp [coordinate_apply, Matrix.one_apply]
  · rw [Matrix.diagonal_apply_ne _ hij]
    refine sum_eq_zero fun y _ => ?_
    simp only [Pi.mul_apply, coordinate_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hy : y = i
    · subst hy
      simp [hij]
    · simp [hy]

variable [Nontrivial E] [Nonempty E] {a : ℝ} {R : HarmonicRule E a}









theorem calibration_conclusions (ha : 0 < a) (hP : ∀ y, 0 < P.real {y})
    (h : ConvergesInProbability P (fun n x => √n * ‖R.stateVec n x - empiricalVec n x‖) 0) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n,
      ∫ ω, kernelGap R i (samplePrefix i ω) ∂(Measure.infinitePi fun _ : ℕ => P))
      atTop (𝓝 0) ∧
    ConvergesInProbability P (R.featureLoss (coordinate E)) 0 ∧
    (VanishesInProbability P fun n x =>
      wassersteinTwo (R.scaledFeatureLaw (coordinate E) n x : Measure (EuclideanSpace ℝ E))
        (multivariateGaussian 0 (probabilityCovariance fun y => P.real {y}))) ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
      {ω | massVec P ∈ R.credibleBall (coordinate E) α n (samplePrefix n ω)}) atTop
      (𝓝 (1 - α)) := by
  have ht := boundedInProbability_of_tracking (boundedInProbability_of_converges h)
  have hΩ := featureLoss_vanishes_of_tracking ha hP h
  obtain ⟨y, z, hyz⟩ := exists_pair_ne E
  have hv : 0 < Var[fun w => ⟪WithLp.toLp 2 (({y} : Set E).indicator fun _ => (1 : ℝ)),
      coordinate E w⟫; P] := by
    simp only [inner_coordinate]
    refine variance_pos_of_nonconstant hP ⟨y, z, ?_⟩
    simp [hyz.symm]
  obtain ⟨hW, hball⟩ := gaussian_limit_and_ball_coverage ha
    (.of_discrete : Measurable (coordinate E)) (fun y => (norm_coordinate y).le)
    covariance_coordinate hv
    (fun t => converges_opinion_variance ht _) hΩ (converges_tracking_iff.1 h)
  refine ⟨average_kernelGap_of_tracking ha hP h, hΩ, hW, fun α hα => ?_⟩
  have h1 := (hball α hα).2
  rwa [integral_coordinate] at h1

end CovarianceLoss.Interior
