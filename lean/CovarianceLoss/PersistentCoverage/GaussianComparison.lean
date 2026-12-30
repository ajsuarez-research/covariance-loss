import CovarianceLoss.Interior.BallTransfer
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Multivariate












namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Matrix CovarianceLoss.Interior
open scoped Topology RealInnerProductSpace MatrixOrder

variable {m : Type*} [Fintype m] [DecidableEq m] {S G V : Matrix m m ℝ}

 
theorem norm_sqrt_sq (hS : S.PosSemidef) (z : EuclideanSpace ℝ m) :
    ‖toEuclideanCLM (n := m) (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 2 = z.ofLp ⬝ᵥ (S *ᵥ z.ofLp) := by
  have h1 : IsSelfAdjoint (toEuclideanCLM (n := m) (𝕜 := ℝ) (CFC.sqrt S)) :=
    (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  have h2 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h1
  have h3 : toEuclideanCLM (n := m) (𝕜 := ℝ) S z = toEuclideanCLM (n := m) (𝕜 := ℝ) (CFC.sqrt S)
      (toEuclideanCLM (n := m) (𝕜 := ℝ) (CFC.sqrt S) z) := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S hS.nonneg, map_mul]
    rfl
  rw [← real_inner_self_eq_norm_sq, ← inner_toEuclideanCLM S z z, h3]
  exact h2 z _



theorem normCDF_multivariateGaussian (hS : S.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    normCDF (multivariateGaussian 0 S) r =
      (stdGaussian (EuclideanSpace ℝ m)).real {z | z.ofLp ⬝ᵥ (S *ᵥ z.ofLp) ≤ r ^ 2} := by
  rw [normCDF, multivariateGaussian, map_measureReal_apply (by fun_prop)
    (measurableSet_le (by fun_prop) (by fun_prop))]
  congr 1
  ext z
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, zero_add, ← norm_sqrt_sq hS,
    sq_le_sq₀ (norm_nonneg _) hr]



theorem normCDF_eq_weighted (hS : S.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    normCDF (multivariateGaussian 0 S) r = (Measure.pi fun _ : m => gaussianReal 0 1).real
      {z | ∑ j, hS.isHermitian.eigenvalues j * z j ^ 2 ≤ r ^ 2} := by
  set b := hS.isHermitian.eigenvectorBasis with hb
  have h1 (x : m → ℝ) : (∑ i, x i • b i).ofLp ⬝ᵥ (S *ᵥ (∑ i, x i • b i).ofLp) =
      ∑ j, hS.isHermitian.eigenvalues j * x j ^ 2 := by
    have h2 : toEuclideanCLM (n := m) (𝕜 := ℝ) S (∑ i, x i • b i) =
        ∑ i, (hS.isHermitian.eigenvalues i * x i) • b i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      have h3 : toEuclideanCLM (n := m) (𝕜 := ℝ) S (b i) = hS.isHermitian.eigenvalues i • b i := by
        ext j
        exact congrFun (hS.isHermitian.mulVec_eigenvectorBasis i) j
      rw [h3, smul_smul, mul_comm]
    rw [← inner_toEuclideanCLM, h2, b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [conj_trivial]
    ring
  have hm : MeasurableSet {z : EuclideanSpace ℝ m | z.ofLp ⬝ᵥ (S *ᵥ z.ofLp) ≤ r ^ 2} := by
    refine measurableSet_le ?_ measurable_const
    have h2 : Continuous fun z : EuclideanSpace ℝ m => z.ofLp ⬝ᵥ (S *ᵥ z.ofLp) := by
      simp only [dotProduct, mulVec]
      fun_prop
    exact h2.measurable
  rw [normCDF_multivariateGaussian hS hr, stdGaussian_eq_map_pi_orthonormalBasis b,
    map_measureReal_apply (by fun_prop) hm]
  congr 1
  ext x
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, h1]

omit [DecidableEq m] in
 
theorem isOpenPosMeasure_stdGaussian :
    (stdGaussian (EuclideanSpace ℝ m)).IsOpenPosMeasure := by
  have _ : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  refine ⟨fun O hO hne h0 => ?_⟩
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) hO.measurableSet] at h0
  obtain ⟨x, hx⟩ := hne
  exact (hO.preimage (PiLp.continuous_toLp 2 _)).measure_ne_zero _ ⟨x.ofLp, hx⟩ h0



theorem normCDF_le_of_le (hG : G.PosSemidef) (h : (V - G).PosSemidef) (r : ℝ) :
    normCDF (multivariateGaussian 0 V) r ≤ normCDF (multivariateGaussian 0 G) r := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [normCDF_of_neg hr, normCDF_of_neg hr]
  have hV : V.PosSemidef := by
    have h1 := h.add hG
    rwa [sub_add_cancel] at h1
  rw [normCDF_multivariateGaussian hV hr, normCDF_multivariateGaussian hG hr]
  refine measureReal_mono fun z hz => ?_
  have h1 := h.dotProduct_mulVec_nonneg z.ofLp
  rw [star_trivial, sub_mulVec, dotProduct_sub] at h1
  rw [Set.mem_ofPred_eq] at hz ⊢
  linarith



theorem normCDF_lt_of_ne (hG : G.PosSemidef) (h : (V - G).PosSemidef) (hne : V ≠ G) {r : ℝ}
    (hr : 0 < r) : normCDF (multivariateGaussian 0 V) r < normCDF (multivariateGaussian 0 G) r := by
  have hV : V.PosSemidef := by
    have h1 := h.add hG
    rwa [sub_add_cancel] at h1
  have hquad (z : m → ℝ) : z ⬝ᵥ (G *ᵥ z) ≤ z ⬝ᵥ (V *ᵥ z) := by
    have h1 := h.dotProduct_mulVec_nonneg z
    rw [star_trivial, sub_mulVec, dotProduct_sub] at h1
    linarith
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : m → ℝ, z₀ ⬝ᵥ (G *ᵥ z₀) < z₀ ⬝ᵥ (V *ᵥ z₀) := by
    by_contra hcon
    push Not at hcon
    refine hne (sub_eq_zero.1 ?_)
    ext i j
    have h1 : (V - G) *ᵥ Pi.single j 1 = 0 := by
      refine h.dotProduct_mulVec_zero_iff.1 ?_
      rw [star_trivial, sub_mulVec, dotProduct_sub]
      linarith [hcon (Pi.single j 1), hquad (Pi.single j 1)]
    simpa using congrFun h1 i
  have hg0 : 0 ≤ z₀ ⬝ᵥ (G *ᵥ z₀) := by
    have h1 := hG.dotProduct_mulVec_nonneg z₀
    rwa [star_trivial] at h1
  have hc (M : Matrix m m ℝ) : Continuous fun z : EuclideanSpace ℝ m => z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) := by
    simp only [dotProduct, mulVec]
    fun_prop
  set O : Set (EuclideanSpace ℝ m) :=
    {z | z.ofLp ⬝ᵥ (G *ᵥ z.ofLp) < r ^ 2 ∧ r ^ 2 < z.ofLp ⬝ᵥ (V *ᵥ z.ofLp)} with hO
  have hOo : IsOpen O := (isOpen_lt (hc G) continuous_const).inter (isOpen_lt continuous_const (hc V))
  have hOne : O.Nonempty := by
    set g := z₀ ⬝ᵥ (G *ᵥ z₀) with hg
    set v := z₀ ⬝ᵥ (V *ᵥ z₀) with hv
    have hmid : 0 < (g + v) / 2 := by linarith
    set s := r / √((g + v) / 2) with hs
    have hs2 : s ^ 2 = r ^ 2 / ((g + v) / 2) := by rw [hs, div_pow, Real.sq_sqrt hmid.le]
    have hscale (M : Matrix m m ℝ) :
        (s • z₀) ⬝ᵥ (M *ᵥ (s • z₀)) = s ^ 2 * (z₀ ⬝ᵥ (M *ᵥ z₀)) := by
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hr2 : 0 < r ^ 2 := by positivity
    refine ⟨WithLp.toLp 2 (s • z₀), ?_, ?_⟩
    · change (s • z₀) ⬝ᵥ (G *ᵥ (s • z₀)) < r ^ 2
      rw [hscale, hs2, ← hg, div_mul_eq_mul_div, div_lt_iff₀ hmid]
      exact mul_lt_mul_of_pos_left (by linarith) hr2
    · change r ^ 2 < (s • z₀) ⬝ᵥ (V *ᵥ (s • z₀))
      rw [hscale, hs2, ← hv, div_mul_eq_mul_div, lt_div_iff₀ hmid]
      exact mul_lt_mul_of_pos_left (by linarith) hr2
  have hpos : 0 < (stdGaussian (EuclideanSpace ℝ m)).real O := by
    have _ := isOpenPosMeasure_stdGaussian (m := m)
    exact ENNReal.toReal_pos (hOo.measure_ne_zero _ hOne) (measure_ne_top _ _)
  rw [normCDF_multivariateGaussian hV hr.le, normCDF_multivariateGaussian hG hr.le]
  have hdisj : Disjoint {z : EuclideanSpace ℝ m | z.ofLp ⬝ᵥ (V *ᵥ z.ofLp) ≤ r ^ 2} O :=
    Set.disjoint_left.2 fun z hz hz' => absurd hz'.2 (not_lt.2 hz)
  calc (stdGaussian (EuclideanSpace ℝ m)).real {z | z.ofLp ⬝ᵥ (V *ᵥ z.ofLp) ≤ r ^ 2}
      < (stdGaussian (EuclideanSpace ℝ m)).real {z | z.ofLp ⬝ᵥ (V *ᵥ z.ofLp) ≤ r ^ 2} +
          (stdGaussian (EuclideanSpace ℝ m)).real O := lt_add_of_pos_right _ hpos
    _ = (stdGaussian (EuclideanSpace ℝ m)).real
          ({z | z.ofLp ⬝ᵥ (V *ᵥ z.ofLp) ≤ r ^ 2} ∪ O) :=
        (measureReal_union hdisj hOo.measurableSet).symm
    _ ≤ (stdGaussian (EuclideanSpace ℝ m)).real {z | z.ofLp ⬝ᵥ (G *ᵥ z.ofLp) ≤ r ^ 2} := by
        refine measureReal_mono (Set.union_subset (fun z hz => ?_) fun z hz => ?_)
        · exact (hquad z.ofLp).trans hz
        · exact hz.1.le

 
theorem multivariateGaussian_ne_dirac_of_posDef [Nonempty m] (hS : S.PosDef) :
    multivariateGaussian 0 S ≠ Measure.dirac 0 := by
  intro h0
  obtain ⟨i⟩ := ‹Nonempty m›
  have h1 := variance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ m)) hS.posSemidef i
  rw [h0, variance_dirac] at h1
  exact (hS.diag_pos (i := i)).ne h1

 
theorem one_le_eigenvalues (hS : S.IsHermitian) (h : (S - 1).PosSemidef) (j : m) :
    1 ≤ hS.eigenvalues j := by
  have h1 := h.dotProduct_mulVec_nonneg (hS.eigenvectorBasis j).ofLp
  have h2 : (hS.eigenvectorBasis j).ofLp ⬝ᵥ (hS.eigenvectorBasis j).ofLp = 1 := by
    have h3 := hS.eigenvectorBasis.orthonormal.1 j
    have h4 := real_inner_self_eq_norm_sq (hS.eigenvectorBasis j)
    rw [h3, one_pow, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h4
    exact h4
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, hS.mulVec_eigenvectorBasis,
    dotProduct_smul, h2, smul_eq_mul, mul_one] at h1
  linarith

end CovarianceLoss.PersistentCoverage
