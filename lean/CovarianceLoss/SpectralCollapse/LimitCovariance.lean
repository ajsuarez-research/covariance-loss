import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import CovarianceLoss.SpectralCollapse.FreshTerm












namespace CovarianceLoss.SpectralCollapse

open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

section Powers

theorem algPow_sub_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A : 𝔸)
    {x : ℝ} (hx : 0 < x) : algPow (A - 1) x = x⁻¹ • algPow A x := by
  have : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have h1 : Real.log x • (A - 1) = Real.log x • A + algebraMap ℝ 𝔸 (-Real.log x) := by
    rw [smul_sub, sub_eq_add_neg, map_neg, Algebra.algebraMap_eq_smul_one]
  have h2 : NormedSpace.exp (algebraMap ℝ 𝔸 (-Real.log x)) = algebraMap ℝ 𝔸 x⁻¹ := by
    rw [← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Real.exp_neg, Real.exp_log hx]
  rw [algPow, h1, NormedSpace.exp_add_of_commute (Algebra.commutes _ _).symm, h2, algPow,
    ← Algebra.commutes]
  exact (Algebra.smul_def _ _).symm

end Powers

variable {m : Type*} [Fintype m] [DecidableEq m]

theorem algPow_transpose (A : Matrix m m ℝ) (x : ℝ) : algPow Aᵀ x = (algPow A x)ᵀ := by
  rw [algPow, algPow, ← transpose_smul, exp_transpose]

theorem toEuclideanCLM_algPow (A : Matrix m m ℝ) (x : ℝ) :
    toEuclideanCLM (n := m) (𝕜 := ℝ) (algPow A x) =
      algPow (toEuclideanCLM (n := m) (𝕜 := ℝ) A) x := by
  have : NormedAlgebra ℚ (Matrix m m ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have : NormedAlgebra ℚ (EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have h1 : Continuous (toEuclideanCLM (n := m) (𝕜 := ℝ)) :=
    (toEuclideanCLM (n := m) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  rw [algPow, algPow, NormedSpace.map_exp _ h1, map_smul]

 
noncomputable def limitIntegrand (A S : Matrix m m ℝ) (x : ℝ) : Matrix m m ℝ :=
  algPow (A - 1) x * (A * S * Aᵀ) * algPow (Aᵀ - 1) x

 
noncomputable def limitCovariance (A S : Matrix m m ℝ) (L : ℝ) : Matrix m m ℝ :=
  ∫ x in L⁻¹..1, limitIntegrand A S x

variable {A S : Matrix m m ℝ} {L x : ℝ}

theorem continuousOn_limitIntegrand (A S : Matrix m m ℝ) :
    ContinuousOn (limitIntegrand A S) (Set.Ioi 0) :=
  ((continuousOn_algPow _).mul continuousOn_const).mul (continuousOn_algPow _)

theorem intervalIntegrable_limitIntegrand (A S : Matrix m m ℝ) (hL : 1 ≤ L) :
    IntervalIntegrable (limitIntegrand A S) volume L⁻¹ 1 := by
  refine ((continuousOn_limitIntegrand A S).mono fun x hx => ?_).intervalIntegrable
  rw [Set.uIcc_of_le (inv_le_one_of_one_le₀ hL)] at hx
  exact (inv_pos.2 (by linarith)).trans_le hx.1

 
theorem apply_limitCovariance (hL : 1 ≤ L) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : Matrix m m ℝ →L[ℝ] F) :
    φ (limitCovariance A S L) = ∫ x in L⁻¹..1, φ (limitIntegrand A S x) :=
  (φ.intervalIntegral_comp_comm (intervalIntegrable_limitIntegrand A S hL)).symm

 
noncomputable def quadForm (t : m → ℝ) : Matrix m m ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => t ⬝ᵥ M *ᵥ t
      map_add' := fun M N => by rw [add_mulVec, dotProduct_add]
      map_smul' := fun c M => by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply] }

omit [DecidableEq m] in
theorem quadForm_apply (t : m → ℝ) (M : Matrix m m ℝ) : quadForm t M = t ⬝ᵥ M *ᵥ t :=
  rfl

 
noncomputable def hermForm (w : m → ℂ) : Matrix m m ℝ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => star w ⬝ᵥ M.map ((↑) : ℝ → ℂ) *ᵥ w
      map_add' := fun M N => by
        rw [Matrix.map_add _ Complex.ofReal_add, add_mulVec, dotProduct_add]
      map_smul' := fun c M => by
        rw [Matrix.map_smul _ c fun a => by rw [smul_eq_mul, Complex.ofReal_mul]; rfl, smul_mulVec,
          dotProduct_smul, RingHom.id_apply] }

omit [DecidableEq m] in
theorem hermForm_apply (w : m → ℂ) (M : Matrix m m ℝ) :
    hermForm w M = star w ⬝ᵥ M.map ((↑) : ℝ → ℂ) *ᵥ w :=
  rfl

 
theorem quadForm_limitCovariance (hL : 1 ≤ L) (t : m → ℝ) :
    t ⬝ᵥ limitCovariance A S L *ᵥ t =
      ∫ x in L⁻¹..1, (x ^ 2)⁻¹ * (t ⬝ᵥ (algPow A x * A * S * (algPow A x * A)ᵀ) *ᵥ t) := by
  rw [← quadForm_apply, apply_limitCovariance hL]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le (inv_le_one_of_one_le₀ hL)] at hx
  have hx0 : 0 < x := (inv_pos.2 (by linarith)).trans_le hx.1
  rw [quadForm_apply, limitIntegrand, algPow_sub_one A hx0, algPow_sub_one Aᵀ hx0, algPow_transpose,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_mulVec, dotProduct_smul,
    smul_eq_mul, transpose_mul]
  congr 1
  · rw [sq, mul_inv]
  · simp only [Matrix.mul_assoc]

section Eigenvector

 
theorem vecMul_exp_of_vecMul_eq {B : Matrix m m ℂ} {z : m → ℂ} {μ : ℂ} (h : z ᵥ* B = μ • z) :
    z ᵥ* NormedSpace.exp B = Complex.exp μ • z := by
  have hpow (n : ℕ) : z ᵥ* B ^ n = μ ^ n • z := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, h, smul_smul, pow_succ]
  set φ : Matrix m m ℂ →L[ℂ] (m → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun M => z ᵥ* M
      map_add' := fun M N => vecMul_add _ _ _
      map_smul' := fun c M => by rw [vecMul_smul, RingHom.id_apply] } with hφ
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL φ
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ).smul_const z
  rw [← Complex.exp_eq_exp_ℂ] at h2
  refine h1.unique (h2.congr_fun fun n => ?_)
  rw [map_smul]
  change _ • z ᵥ* B ^ n = _
  rw [hpow, smul_smul, smul_eq_mul]

theorem map_algPow (A : Matrix m m ℝ) (x : ℝ) :
    (algPow A x).map ((↑) : ℝ → ℂ) =
      NormedSpace.exp ((Real.log x : ℂ) • A.map ((↑) : ℝ → ℂ)) := by
  have : NormedAlgebra ℚ (Matrix m m ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have : NormedAlgebra ℚ (Matrix m m ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h1 : Continuous (Complex.ofRealHom.mapMatrix : Matrix m m ℝ →+* Matrix m m ℂ) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have h2 := NormedSpace.map_exp (Complex.ofRealHom.mapMatrix : Matrix m m ℝ →+* Matrix m m ℂ) h1
    (Real.log x • A)
  refine h2.trans (congrArg _ ?_)
  ext i j
  simp [Matrix.map_apply]

variable {w : m → ℂ} {lam : ℂ}

 
theorem vecMul_map_algPow (h : star w ᵥ* A.map ((↑) : ℝ → ℂ) = lam • star w) (x : ℝ) :
    star w ᵥ* (algPow A x).map ((↑) : ℝ → ℂ) = Complex.exp (Real.log x * lam) • star w := by
  rw [map_algPow]
  refine vecMul_exp_of_vecMul_eq ?_
  rw [vecMul_smul, h, smul_smul]

omit [DecidableEq m] in
 
theorem hermForm_mul_mul_transpose {B : Matrix m m ℝ} {μ : ℂ}
    (h : star w ᵥ* B.map ((↑) : ℝ → ℂ) = μ • star w) (S : Matrix m m ℝ) :
    hermForm w (B * S * Bᵀ) = ((‖μ‖ ^ 2 : ℝ) : ℂ) * hermForm w S := by
  have hB : (B * S * Bᵀ).map ((↑) : ℝ → ℂ) =
      B.map ((↑) : ℝ → ℂ) * S.map ((↑) : ℝ → ℂ) * (B.map ((↑) : ℝ → ℂ))ᵀ := by
    have h1 := Matrix.map_mul (L := B * S) (M := Bᵀ) (f := Complex.ofRealHom)
    have h2 := Matrix.map_mul (L := B) (M := S) (f := Complex.ofRealHom)
    exact h1.trans (congrArg (· * _) h2)
  have hstar : (B.map ((↑) : ℝ → ℂ))ᵀ *ᵥ w = star μ • w := by
    have h1 := congrArg star h
    rw [star_vecMul, star_smul, star_star] at h1
    rw [← h1]
    congr 1
  rw [hermForm_apply, hB, ← mulVec_mulVec, ← mulVec_mulVec, hstar, dotProduct_mulVec, h,
    mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, hermForm_apply, smul_eq_mul]
  congr 1
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]



theorem hermForm_limitCovariance (h : star w ᵥ* A.map ((↑) : ℝ → ℂ) = lam • star w)
    (S : Matrix m m ℝ) (hL : 1 ≤ L) :
    star w ⬝ᵥ (limitCovariance A S L).map ((↑) : ℝ → ℂ) *ᵥ w =
      ((‖lam‖ ^ 2 * ∫ x in L⁻¹..1, x ^ (2 * lam.re - 2) : ℝ) : ℂ) *
        (star w ⬝ᵥ S.map ((↑) : ℝ → ℂ) *ᵥ w) := by
  rw [← hermForm_apply, ← hermForm_apply, apply_limitCovariance hL,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le (inv_le_one_of_one_le₀ hL)] at hx
  have hx0 : 0 < x := (inv_pos.2 (by linarith)).trans_le hx.1
  have h1 : limitIntegrand A S x =
      (x ^ 2)⁻¹ • ((algPow A x * A) * S * (algPow A x * A)ᵀ) := by
    rw [limitIntegrand, algPow_sub_one A hx0, algPow_sub_one Aᵀ hx0, algPow_transpose,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, transpose_mul, sq, mul_inv]
    simp only [Matrix.mul_assoc]
  have h2 : star w ᵥ* (algPow A x * A).map ((↑) : ℝ → ℂ) =
      (Complex.exp (Real.log x * lam) * lam) • star w := by
    have h3 := Matrix.map_mul (L := algPow A x) (M := A) (f := Complex.ofRealHom)
    refine (congrArg (star w ᵥ* ·) h3).trans ?_
    change star w ᵥ* ((algPow A x).map ((↑) : ℝ → ℂ) * A.map ((↑) : ℝ → ℂ)) = _
    rw [← vecMul_vecMul, vecMul_map_algPow h, smul_vecMul, h, smul_smul]
  have h4 : ‖Complex.exp (Real.log x * lam) * lam‖ ^ 2 = x ^ (2 * lam.re) * ‖lam‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_exp, Complex.re_ofReal_mul, ← Real.rpow_def_of_pos hx0,
      ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 2
    push_cast
    ring
  have h5 : x ^ (2 * lam.re - 2) = x ^ (2 * lam.re) * (x ^ 2)⁻¹ := by
    rw [Real.rpow_sub hx0, div_eq_mul_inv, Real.rpow_ofNat]
  rw [h1, map_smul, hermForm_mul_mul_transpose h2, h4, h5, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul]
  congr 2
  ring

end Eigenvector

section Integral

variable {ρ : ℝ}

theorem integral_window_eq_log (hL : 1 ≤ L) :
    ∫ x in L⁻¹..1, x ^ (2 * (1 / 2 : ℝ) - 2) = Real.log L := by
  have hL0 : 0 < L := by linarith
  have h1 : (2 * (1 / 2 : ℝ) - 2) = -1 := by norm_num
  simp only [h1, Real.rpow_neg_one]
  rw [integral_inv_of_pos (inv_pos.2 hL0) one_pos, one_div, inv_inv]

theorem integral_window_eq_rpow (hL : 1 ≤ L) (hρ : ρ ≠ 1 / 2) :
    ∫ x in L⁻¹..1, x ^ (2 * ρ - 2) = (L ^ (1 - 2 * ρ) - 1) / (1 - 2 * ρ) := by
  have hL0 : 0 < L := by linarith
  have h0 : 2 * ρ - 1 ≠ 0 := fun h => hρ (by linarith)
  have h0' : 1 - 2 * ρ ≠ 0 := fun h => hρ (by linarith)
  have h1 : (0 : ℝ) ∉ Set.uIcc L⁻¹ 1 := by
    rw [Set.uIcc_of_le (inv_le_one_of_one_le₀ hL)]
    exact fun h => absurd h.1 (not_le.2 (inv_pos.2 hL0))
  rw [integral_rpow (Or.inr ⟨fun h => h0 (by linarith), h1⟩), Real.one_rpow,
    Real.inv_rpow hL0.le, ← Real.rpow_neg hL0.le]
  have h2 : -(2 * ρ - 2 + 1) = 1 - 2 * ρ := by ring
  rw [h2, div_eq_div_iff (fun h => h0 (by linarith)) h0']
  ring

 
theorem tendsto_integral_window (hρ : ρ ≤ 1 / 2) :
    Tendsto (fun L : ℝ => ∫ x in L⁻¹..1, x ^ (2 * ρ - 2)) atTop atTop := by
  rcases hρ.eq_or_lt with rfl | hρ
  · refine Real.tendsto_log_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact (integral_window_eq_log hL).symm
  · have h1 : 0 < 1 - 2 * ρ := by linarith
    have h2 : Tendsto (fun L : ℝ => (L ^ (1 - 2 * ρ) - 1) / (1 - 2 * ρ)) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-1) (tendsto_rpow_atTop h1)).atTop_div_const h1
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact (integral_window_eq_rpow hL hρ.ne).symm

end Integral

section Eigenvalues

variable {w : m → ℂ} {lam : ℂ}

omit [DecidableEq m] in
 
theorem re_hermForm (w : m → ℂ) (M : Matrix m m ℝ) :
    (hermForm w M).re = quadForm (fun i => (w i).re) M + quadForm (fun i => (w i).im) M := by
  rw [hermForm_apply, quadForm_apply, quadForm_apply]
  simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, Complex.re_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

omit [DecidableEq m] in
theorem im_hermForm {M : Matrix m m ℝ} (hM : M.IsHermitian) (w : m → ℂ) :
    (hermForm w M).im = 0 := by
  rw [hermForm_apply]
  simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, Complex.im_sum]
  have h1 (i j : m) : (star w i * ((M i j : ℂ) * w j)).im =
      M i j * ((w i).re * (w j).im) - M i j * ((w j).re * (w i).im) := by
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re]
    ring
  simp only [h1, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h2 : M j i = M i j := by simpa using hM.apply i j
  rw [h2]

omit [DecidableEq m] in
 
theorem hermForm_pos {S : Matrix m m ℝ} (hS : S.PosDef) (hw : w ≠ 0) : 0 < hermForm w S := by
  rw [Complex.pos_iff]
  refine ⟨?_, (im_hermForm hS.isHermitian w).symm⟩
  rw [re_hermForm]
  have h0 (t : m → ℝ) : 0 ≤ quadForm t S := by
    have h := hS.posSemidef.dotProduct_mulVec_nonneg t
    rwa [star_trivial] at h
  have h1 {t : m → ℝ} (ht : t ≠ 0) : 0 < quadForm t S := by
    have h := hS.dotProduct_mulVec_pos ht
    rwa [star_trivial] at h
  by_cases hre : (fun i => (w i).re) = 0
  · have him : (fun i => (w i).im) ≠ 0 := by
      intro him
      refine hw (funext fun i => Complex.ext ?_ ?_)
      · exact congrFun hre i
      · exact congrFun him i
    exact add_pos_of_nonneg_of_pos (h0 _) (h1 him)
  · exact add_pos_of_pos_of_nonneg (h1 hre) (h0 _)

theorem isHermitian_limitCovariance (hS : S.IsHermitian) (hL : 1 ≤ L) :
    (limitCovariance A S L).IsHermitian := by
  have hS' : Sᵀ = S := (conjTranspose_eq_transpose_of_trivial S).symm.trans hS
  set φ : Matrix m m ℝ →L[ℝ] Matrix m m ℝ :=
    LinearMap.toContinuousLinearMap (transposeLinearEquiv m m ℝ ℝ).toLinearMap with hφ
  have h1 : φ (limitCovariance A S L) = limitCovariance A S L := by
    rw [apply_limitCovariance hL, limitCovariance]
    refine intervalIntegral.integral_congr fun x _ => ?_
    change (limitIntegrand A S x)ᵀ = limitIntegrand A S x
    rw [limitIntegrand, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
      ← algPow_transpose, ← algPow_transpose, transpose_sub, transpose_sub, transpose_one,
      transpose_transpose, hS']
    simp only [Matrix.mul_assoc]
  exact h1

theorem posSemidef_limitCovariance (hS : S.PosSemidef) (hL : 1 ≤ L) :
    (limitCovariance A S L).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_limitCovariance hS.isHermitian hL)
    fun t => ?_
  rw [star_trivial, quadForm_limitCovariance hL]
  refine intervalIntegral.integral_nonneg (inv_le_one_of_one_le₀ hL) fun x _ => ?_
  refine mul_nonneg (by positivity) ?_
  have h := (hS.mul_mul_conjTranspose_same (algPow A x * A)).dotProduct_mulVec_nonneg t
  rwa [star_trivial, conjTranspose_eq_transpose_of_trivial] at h

open Classical in
 
noncomputable def maxEigenvalue (V : Matrix m m ℝ) : ℝ :=
  if hV : V.IsHermitian then ⨆ i, hV.eigenvalues i else 0

theorem maxEigenvalue_eq {V : Matrix m m ℝ} (hV : V.IsHermitian) :
    maxEigenvalue V = ⨆ i, hV.eigenvalues i :=
  dite_eq_left hV

 
theorem exists_unit_eigenvector [Nonempty m] {V : Matrix m m ℝ} (hV : V.IsHermitian) :
    ∃ u : EuclideanSpace ℝ m, ‖u‖ = 1 ∧ V *ᵥ u.ofLp = maxEigenvalue V • u.ofLp ∧
      u.ofLp ⬝ᵥ V *ᵥ u.ofLp = maxEigenvalue V := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := hV.eigenvalues)
  have h1 : V *ᵥ (hV.eigenvectorBasis i).ofLp = maxEigenvalue V • (hV.eigenvectorBasis i).ofLp := by
    rw [hV.mulVec_eigenvectorBasis i, maxEigenvalue_eq hV, hi]
  have h2 := hV.eigenvectorBasis.orthonormal.1 i
  refine ⟨hV.eigenvectorBasis i, h2, h1, ?_⟩
  rw [h1, dotProduct_smul, smul_eq_mul]
  have h3 : (hV.eigenvectorBasis i).ofLp ⬝ᵥ (hV.eigenvectorBasis i).ofLp = 1 := by
    have h4 := real_inner_self_eq_norm_sq (hV.eigenvectorBasis i)
    rw [h2, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h4
    simpa using h4
  rw [h3, mul_one]

 
theorem quadForm_le_maxEigenvalue {V : Matrix m m ℝ} (hV : V.IsHermitian)
    (t : EuclideanSpace ℝ m) : t.ofLp ⬝ᵥ V *ᵥ t.ofLp ≤ maxEigenvalue V * ‖t‖ ^ 2 := by
  have h1 : t.ofLp ⬝ᵥ V *ᵥ t.ofLp =
      ∑ i, hV.eigenvalues i * inner ℝ (hV.eigenvectorBasis i) t ^ 2 := by
    rw [← inner_toEuclideanCLM, ← hV.eigenvectorBasis.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : inner ℝ (hV.eigenvectorBasis i) (toEuclideanCLM (n := m) (𝕜 := ℝ) V t) =
        hV.eigenvalues i * inner ℝ (hV.eigenvectorBasis i) t := by
      have hV' : Vᵀ = V := (conjTranspose_eq_transpose_of_trivial V).symm.trans hV
      rw [inner_toEuclideanCLM, dotProduct_mulVec, ← mulVec_transpose, hV',
        hV.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [h2, real_inner_comm]
    ring
  rw [h1, ← hV.eigenvectorBasis.sum_sq_inner_right t, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [maxEigenvalue_eq hV]
  exact le_ciSup (Set.finite_range _).bddAbove i



theorem tendsto_maxEigenvalue_limitCovariance (hS : S.PosDef) (hw : w ≠ 0)
    (h : star w ᵥ* A.map ((↑) : ℝ → ℂ) = lam • star w) (h0 : lam ≠ 0) (hre : lam.re ≤ 1 / 2) :
    Tendsto (fun L => maxEigenvalue (limitCovariance A S L)) atTop atTop := by
  set u : EuclideanSpace ℝ m := WithLp.toLp 2 fun i => (w i).re with hu
  set v : EuclideanSpace ℝ m := WithLp.toLp 2 fun i => (w i).im with hv
  have hpos := Complex.pos_iff.1 (hermForm_pos hS hw)
  have hB : 0 < ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    by_contra hcon
    have h1 : ‖u‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖v‖]) (sq_nonneg _)
    have h2 : ‖v‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖u‖]) (sq_nonneg _)
    have h3 : u = 0 := by simpa using h1
    have h4 : v = 0 := by simpa using h2
    refine hw (funext fun i => Complex.ext ?_ ?_)
    · exact congrArg (fun z : EuclideanSpace ℝ m => z i) h3
    · exact congrArg (fun z : EuclideanSpace ℝ m => z i) h4
  have h1 : Tendsto (fun L : ℝ => ‖lam‖ ^ 2 * (∫ x in L⁻¹..1, x ^ (2 * lam.re - 2)) *
      (hermForm w S).re / (‖u‖ ^ 2 + ‖v‖ ^ 2)) atTop atTop := by
    have h2 : 0 < ‖lam‖ ^ 2 := by positivity
    exact (((tendsto_integral_window hre).const_mul_atTop h2).atTop_mul_const hpos.1).atTop_div_const
      hB
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hV := isHermitian_limitCovariance (A := A) hS.isHermitian hL
  rw [div_le_iff₀ hB, mul_add]
  have h2 := congrArg Complex.re (hermForm_limitCovariance h S hL)
  rw [Complex.re_ofReal_mul, ← hermForm_apply, ← hermForm_apply, re_hermForm] at h2
  rw [← h2]
  exact add_le_add (quadForm_le_maxEigenvalue hV u) (quadForm_le_maxEigenvalue hV v)

 
theorem exists_left_eigenvector (hlam : lam ∈ spectrum ℂ (A.map Complex.ofRealHom)) :
    ∃ w : m → ℂ, w ≠ 0 ∧ star w ᵥ* A.map ((↑) : ℝ → ℂ) = lam • star w := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← exists_vecMul_eq_zero_iff] at hlam
  obtain ⟨v, hv, h⟩ := hlam
  refine ⟨star v, fun h0 => hv ?_, ?_⟩
  · simpa using h0
  · rw [Algebra.algebraMap_eq_smul_one, vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] at h
    rw [star_star]
    exact h.symm

end Eigenvalues

end CovarianceLoss.SpectralCollapse
