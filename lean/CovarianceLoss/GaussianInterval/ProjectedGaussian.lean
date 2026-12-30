import Mathlib.Probability.Distributions.Gaussian.Multivariate
import StatLean.MultipleTesting.ForMathlib.ChiSquared









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open StatLean.MultipleTesting (chiSquared)
open scoped ENNReal NNReal Topology RealInnerProductSpace

variable {J : ℕ}

 
noncomputable def projectedGaussian (s : EuclideanSpace ℝ (Fin (J + 1))) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin (J + 1))) :=
  (stdGaussian (EuclideanSpace ℝ (Fin (J + 1)))).map fun w => σ • (w - ⟪s, w⟫ • s)

variable {s : EuclideanSpace ℝ (Fin (J + 1))}

theorem measurable_projectAway (s : EuclideanSpace ℝ (Fin (J + 1))) (σ : ℝ) :
    Measurable fun w : EuclideanSpace ℝ (Fin (J + 1)) => σ • (w - ⟪s, w⟫ • s) :=
  Continuous.measurable (by fun_prop)

instance isProbabilityMeasure_projectedGaussian (s : EuclideanSpace ℝ (Fin (J + 1))) (σ : ℝ) :
    IsProbabilityMeasure (projectedGaussian s σ) := by
  unfold projectedGaussian
  infer_instance

theorem norm_sq_sub_inner_smul (hs : ‖s‖ = 1) (u : EuclideanSpace ℝ (Fin (J + 1))) :
    ‖u - ⟪s, u⟫ • s‖ ^ 2 = ‖u‖ ^ 2 - ⟪s, u⟫ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, hs, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    real_inner_comm]
  ring

 
theorem charFun_projectedGaussian (hs : ‖s‖ = 1) (σ : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1))) :
    charFun (projectedGaussian s σ) u =
      (Real.exp (-(σ ^ 2 / 2 * (‖u‖ ^ 2 - ⟪s, u⟫ ^ 2))) : ℂ) := by
  have h1 (w : EuclideanSpace ℝ (Fin (J + 1))) :
      ⟪σ • (w - ⟪s, w⟫ • s), u⟫ = ⟪w, σ • (u - ⟪s, u⟫ • s)⟫ := by
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      RCLike.conj_to_real, real_inner_comm]
    ring
  have h2 : charFun (projectedGaussian s σ) u =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin (J + 1)))) (σ • (u - ⟪s, u⟫ • s)) := by
    rw [charFun_apply, charFun_apply, projectedGaussian,
      integral_map (measurable_projectAway s σ).aemeasurable (by fun_prop)]
    simp only [h1]
  have h3 : ‖σ • (u - ⟪s, u⟫ • s)‖ ^ 2 = σ ^ 2 * (‖u‖ ^ 2 - ⟪s, u⟫ ^ 2) := by
    rw [norm_smul, mul_pow, norm_sq_sub_inner_smul hs, Real.norm_eq_abs, sq_abs]
  rw [h2, charFun_stdGaussian, ← Complex.ofReal_pow, h3]
  push_cast
  congr 1
  ring

 
theorem map_norm_sq_projectedGaussian (hJ : 0 < J) (hs : ‖s‖ = 1) (σ : ℝ) :
    (projectedGaussian s σ).map (fun w => ‖w‖ ^ 2) =
      (chiSquared J).map fun t => σ ^ 2 * t := by
  have hv : Orthonormal ℝ (({0} : Set (Fin (J + 1))).domRestrict fun _ => s) := by
    refine ⟨fun i => hs, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace])
  have hb0 : b 0 = s := hb 0 rfl
  have hinner (x : Fin (J + 1) → ℝ) : ⟪s, ∑ i, x i • b i⟫ = x 0 := by
    rw [← hb0, b.orthonormal.inner_right_fintype]
  have hnorm (x : Fin (J + 1) → ℝ) :
      ‖σ • ((∑ i, x i • b i) - ⟪s, ∑ i, x i • b i⟫ • s)‖ ^ 2 =
        σ ^ 2 * ∑ i : Fin J, x i.succ ^ 2 := by
    rw [norm_smul, mul_pow, norm_sq_sub_inner_smul hs, hinner, Real.norm_eq_abs, sq_abs]
    congr 1
    have h1 : ‖∑ i, x i • b i‖ ^ 2 = ∑ i, x i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [pow_two]
    rw [h1, Fin.sum_univ_succ]
    ring
  have hchi := StatLean.MultipleTesting.map_sum_sq_eq_chiSquared hJ
    (Measure.pi fun _ : Fin (J + 1) => gaussianReal 0 1) (fun (i : Fin J) x => x i.succ)
    (fun i => measurable_pi_apply _) (fun i => by
      rw [Measure.pi_map_eval]
      simp) ((iIndepFun_pi (μ := fun _ : Fin (J + 1) => gaussianReal 0 1) (X := fun _ => id)
        fun _ => aemeasurable_id).precomp (Fin.succ_injective J))
  have hm : Measurable fun x : Fin (J + 1) → ℝ => ∑ i, x i • b i :=
    Continuous.measurable (by fun_prop)
  rw [projectedGaussian, stdGaussian_eq_map_pi_orthonormalBasis b,
    Measure.map_map (measurable_projectAway s σ) hm,
    Measure.map_map (by fun_prop) ((measurable_projectAway s σ).comp hm), ← hchi,
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (fun φ => Measure.map φ _) (funext fun x => ?_)
  simp only [Function.comp_apply]
  exact hnorm x

end CovarianceLoss.GaussianInterval
