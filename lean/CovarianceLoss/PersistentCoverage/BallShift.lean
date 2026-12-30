import CovarianceLoss.GaussianInterval.Mass
import CovarianceLoss.Interior.BallTransfer
import CovarianceLoss.PersistentCoverage.GaussianComparison
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Probability.Distributions.Gaussian.Multivariate












namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Matrix CovarianceLoss.Interior CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology RealInnerProductSpace MatrixOrder

section Coordinates



theorem gaussianReal_sq_add_le (a y c : ℝ) :
    gaussianReal 0 1 {t | (a * t + y) ^ 2 ≤ c} ≤ gaussianReal 0 1 {t | (a * t) ^ 2 ≤ c} := by
  rcases lt_or_ge c 0 with hc | hc
  · refine measure_mono fun t (ht : (a * t + y) ^ 2 ≤ c) => ?_
    exact absurd ht (not_le.2 (hc.trans_le (sq_nonneg _)))
  rcases eq_or_ne a 0 with ha | ha
  · refine measure_mono fun t _ => ?_
    rw [Set.mem_ofPred_eq, ha]
    simpa using hc
  · have ha' : 0 < |a| := abs_pos.2 ha
    have h1 (y : ℝ) : {t : ℝ | (a * t + y) ^ 2 ≤ c} =
        Set.Icc (-y / a - √c / |a|) (-y / a + √c / |a|) := by
      ext t
      have h2 : a * t + y = -((-y / a - t) * a) := by
        field_simp
        ring
      rw [Set.mem_ofPred_eq, ← Set.mem_Icc_iff_abs_le, le_div_iff₀ ha', ← abs_mul,
        ← Real.sqrt_le_sqrt_iff hc, Real.sqrt_sq_eq_abs, h2, abs_neg]
    have h2 : {t : ℝ | (a * t) ^ 2 ≤ c} = Set.Icc (0 - √c / |a|) (0 + √c / |a|) := by
      have h3 := h1 0
      simpa using h3
    rw [h1, h2, ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def,
      gaussianReal_real_Icc_centered 0 one_ne_zero (by positivity)]
    exact gaussianReal_real_Icc_le 0 _ one_ne_zero (by positivity)

variable {m : Type*} [Fintype m] [DecidableEq m]

 
theorem pi_gaussianReal_sq_add_update_le (a w : m → ℝ) (c : ℝ) (i : m) :
    (Measure.pi fun _ : m => gaussianReal 0 1) {x | ∑ j, (a j * x j + w j) ^ 2 ≤ c} ≤
      (Measure.pi fun _ : m => gaussianReal 0 1)
        {x | ∑ j, (a j * x j + Function.update w i 0 j) ^ 2 ≤ c} := by
  have hm (w : m → ℝ) : MeasurableSet {x : m → ℝ | ∑ j, (a j * x j + w j) ^ 2 ≤ c} :=
    measurableSet_le (by fun_prop) measurable_const
  have hs (w : m → ℝ) (x : m → ℝ) : ∑ j, (a j * x j + w j) ^ 2 =
      (a i * x i + w i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (a j * x j + w j) ^ 2 :=
    (Finset.add_sum_erase _ (fun j => (a j * x j + w j) ^ 2) (Finset.mem_univ i)).symm
  have hl (w : m → ℝ) (x : m → ℝ) :
      (∫⁻ t, {x : m → ℝ | ∑ j, (a j * x j + w j) ^ 2 ≤ c}.indicator 1 (Function.update x i t)
        ∂gaussianReal 0 1) = gaussianReal 0 1
          {t | (a i * t + w i) ^ 2 ≤ c - ∑ j ∈ Finset.univ.erase i, (a j * x j + w j) ^ 2} := by
    have hm' : MeasurableSet
        {t : ℝ | (a i * t + w i) ^ 2 ≤ c - ∑ j ∈ Finset.univ.erase i, (a j * x j + w j) ^ 2} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [← lintegral_indicator_one hm']
    refine lintegral_congr fun t => ?_
    have h1 : Function.update x i t ∈ {x : m → ℝ | ∑ j, (a j * x j + w j) ^ 2 ≤ c} ↔
        t ∈ {t : ℝ | (a i * t + w i) ^ 2 ≤
          c - ∑ j ∈ Finset.univ.erase i, (a j * x j + w j) ^ 2} := by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hs, Function.update_self, le_sub_iff_add_le]
      have h2 : ∑ j ∈ Finset.univ.erase i, (a j * Function.update x i t j + w j) ^ 2 =
          ∑ j ∈ Finset.univ.erase i, (a j * x j + w j) ^ 2 :=
        Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [h2]
    by_cases h : t ∈ {t : ℝ | (a i * t + w i) ^ 2 ≤
        c - ∑ j ∈ Finset.univ.erase i, (a j * x j + w j) ^ 2}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h1.2 h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h2 => h (h1.1 h2)]
  rw [← lintegral_indicator_one (hm _), ← lintegral_indicator_one (hm _)]
  refine lintegral_le_of_lmarginal_le {i} (measurable_one.indicator (hm _))
    (measurable_one.indicator (hm _)) fun x => ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  refine (hl w x).le.trans (le_trans ?_ (hl (Function.update w i 0) x).ge)
  have h3 : ∑ j ∈ Finset.univ.erase i, (a j * x j + Function.update w i 0 j) ^ 2 =
      ∑ j ∈ Finset.univ.erase i, (a j * x j + w j) ^ 2 :=
    Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h3, Function.update_self]
  simpa using gaussianReal_sq_add_le (a i) (w i)
    (c - ∑ j ∈ Finset.univ.erase i, (a j * x j + w j) ^ 2)



theorem pi_gaussianReal_sq_add_le (a w : m → ℝ) (c : ℝ) :
    (Measure.pi fun _ : m => gaussianReal 0 1) {x | ∑ j, (a j * x j + w j) ^ 2 ≤ c} ≤
      (Measure.pi fun _ : m => gaussianReal 0 1) {x | ∑ j, (a j * x j) ^ 2 ≤ c} := by
  have h1 (s : Finset m) :
      (Measure.pi fun _ : m => gaussianReal 0 1) {x | ∑ j, (a j * x j + w j) ^ 2 ≤ c} ≤
        (Measure.pi fun _ : m => gaussianReal 0 1)
          {x | ∑ j, (a j * x j + if j ∈ s then 0 else w j) ^ 2 ≤ c} := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine ih.trans ((pi_gaussianReal_sq_add_update_le a _ c i).trans (le_of_eq ?_))
      congr 1
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      have h2 : ∑ j, (a j * x j + Function.update (fun j => if j ∈ s then 0 else w j) i 0 j) ^ 2 =
          ∑ j, (a j * x j + if j ∈ insert i s then 0 else w j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst hj
          simp
        · rw [Function.update_of_ne hj]
          simp [Finset.mem_insert, hj]
      rw [h2]
  simpa using h1 Finset.univ

end Coordinates

section FiniteDimensional

variable {m : Type*} [Fintype m] [DecidableEq m] {S : Matrix m m ℝ}

 
theorem sqrt_eigenvectorBasis (hS : S.PosSemidef) (i : m) :
    toEuclideanCLM (n := m) (𝕜 := ℝ) (CFC.sqrt S) (hS.isHermitian.eigenvectorBasis i) =
      √(hS.isHermitian.eigenvalues i) • hS.isHermitian.eigenvectorBasis i := by
  set T := toEuclideanCLM (n := m) (𝕜 := ℝ) (CFC.sqrt S) with hT
  set b := hS.isHermitian.eigenvectorBasis i with hb
  set l := hS.isHermitian.eigenvalues i with hl
  have hl0 : 0 ≤ l := hS.eigenvalues_nonneg i
  have hsq : √l * √l = l := Real.mul_self_sqrt hl0
  have h1 : T (T b) = l • b := by
    have h2 : T (T b) = toEuclideanCLM (n := m) (𝕜 := ℝ) S b := by
      conv_rhs => rw [← CFC.sqrt_mul_sqrt_self S hS.nonneg, map_mul]
      rfl
    rw [h2]
    ext j
    exact congrFun (hS.isHermitian.mulVec_eigenvectorBasis i) j
  have hsymm (x y : EuclideanSpace ℝ m) : ⟪T x, y⟫ = ⟪x, T y⟫ := by
    have h2 : IsSelfAdjoint T := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h2 x y
  have hpos (x : EuclideanSpace ℝ m) : 0 ≤ ⟪x, T x⟫ := by
    have h2 : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)
    have h3 := h2.dotProduct_mulVec_nonneg x.ofLp
    rw [star_trivial] at h3
    rwa [hT, inner_toEuclideanCLM]
  have h2 : T (T b - √l • b) = -(√l • (T b - √l • b)) := by
    rw [map_sub, map_smul, h1, smul_sub, smul_smul, hsq]
    abel
  have h3 : √l * ‖T b - √l • b‖ ^ 2 ≤ 0 := by
    have h4 := hpos (T b - √l • b)
    rw [h2, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at h4
    linarith
  rcases hl0.eq_or_lt with h0 | h0
  · have h5 : ‖T b‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, hsymm, h1, ← h0, zero_smul, inner_zero_right]
    rw [← h0, Real.sqrt_zero, zero_smul]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  · have h5 : ‖T b - √l • b‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right h3 (Real.sqrt_pos.2 h0)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h5 (sq_nonneg _))))



theorem multivariateGaussian_eq_map_pi (hS : S.PosSemidef) :
    multivariateGaussian 0 S = (Measure.pi fun _ : m => gaussianReal 0 1).map fun x =>
      ∑ i, (√(hS.isHermitian.eigenvalues i) * x i) • hS.isHermitian.eigenvectorBasis i := by
  rw [multivariateGaussian,
    stdGaussian_eq_map_pi_orthonormalBasis hS.isHermitian.eigenvectorBasis,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  rw [Function.comp_apply, zero_add, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, sqrt_eigenvectorBasis hS, smul_smul, mul_comm]

 
theorem multivariateGaussian_norm_add_le (hS : S.PosSemidef) (y : EuclideanSpace ℝ m) (r : ℝ) :
    multivariateGaussian 0 S {u | ‖u + y‖ ≤ r} ≤ multivariateGaussian 0 S {u | ‖u‖ ≤ r} := by
  rcases lt_or_ge r 0 with hr | hr
  · refine measure_mono fun u (hu : ‖u + y‖ ≤ r) => ?_
    exact absurd hu (not_le.2 (hr.trans_le (norm_nonneg _)))
  set b := hS.isHermitian.eigenvectorBasis with hb
  have hn (x w : m → ℝ) : ‖∑ i, (√(hS.isHermitian.eigenvalues i) * x i) • b i +
      ∑ i, w i • b i‖ ^ 2 = ∑ i, (√(hS.isHermitian.eigenvalues i) * x i + w i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← add_smul]
    rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [conj_trivial, sq]
  have hm (y : EuclideanSpace ℝ m) : MeasurableSet {u : EuclideanSpace ℝ m | ‖u + y‖ ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  have h1 (y : EuclideanSpace ℝ m) : multivariateGaussian 0 S {u | ‖u + y‖ ≤ r} =
      (Measure.pi fun _ : m => gaussianReal 0 1)
        {x | ∑ i, (√(hS.isHermitian.eigenvalues i) * x i + ⟪b i, y⟫) ^ 2 ≤ r ^ 2} := by
    rw [multivariateGaussian_eq_map_pi hS, Measure.map_apply (by fun_prop) (hm y)]
    congr 1
    ext x
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hn, b.sum_repr',
      sq_le_sq₀ (norm_nonneg _) hr]
  have h2 := h1 0
  simp only [add_zero, inner_zero_right] at h2
  rw [h1, h2]
  exact pi_gaussianReal_sq_add_le _ _ _

omit [DecidableEq m] in
 
theorem exists_eq_multivariateGaussian {μ : Measure (EuclideanSpace ℝ m)} [IsGaussian μ]
    [DecidableEq m] (hμ : ∫ x, x ∂μ = 0) : ∃ S : Matrix m m ℝ, S.PosSemidef ∧
      μ = multivariateGaussian 0 S ∧
      ∀ u v : EuclideanSpace ℝ m, covarianceBilin μ u v = u.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := by
  set S : Matrix m m ℝ := Matrix.of fun i j =>
    covarianceBilin μ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) with hSd
  have h1 (u : EuclideanSpace ℝ m) : u = ∑ i, u.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  have h2 (u v : EuclideanSpace ℝ m) : covarianceBilin μ u v = u.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := by
    conv_lhs => rw [h1 u, h1 v]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      dotProduct, mulVec, hSd, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h3 : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      rw [conjTranspose_apply, star_trivial, hSd, Matrix.of_apply, Matrix.of_apply,
        covarianceBilin_comm]
    · rw [star_trivial]
      exact (covarianceBilin_self_nonneg (μ := μ) (WithLp.toLp 2 x)).trans
        (h2 (WithLp.toLp 2 x) (WithLp.toLp 2 x)).le
  refine ⟨S, h3, IsGaussian.ext ?_ ?_, h2⟩
  · rw [integral_id_multivariateGaussian']
    exact hμ
  · ext u v
    rw [h2, covarianceBilin_multivariateGaussian h3]

end FiniteDimensional

end CovarianceLoss.PersistentCoverage
