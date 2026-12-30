import CovarianceLoss.LyapunovIntegral
import CovarianceLoss.SimplexTangent





















namespace CovarianceLoss.PersistentCoverage

open Matrix CovarianceLoss.CovarianceOrder

section Lyapunov

variable {m : Type*} [Fintype m] [DecidableEq m] {A S V : Matrix m m ℝ} {u : m → ℝ}

 
theorem det_ne_zero_of_gain_stable
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) : A.det ≠ 0 := by
  have h1 : (0 : ℂ) ∉ spectrum ℂ (A.map Complex.ofRealHom) := fun h0 => by
    have h2 := hA 0 h0
    norm_num at h2
  rw [spectrum.zero_notMem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h1
  intro h0
  have h3 := (RingHom.map_det Complex.ofRealHom A).symm
  rw [h0, map_zero] at h3
  exact h1 h3

omit [DecidableEq m] in
theorem dotProduct_transpose_mulVec_mulVec {n : Type*} [Fintype n] (M : Matrix n m ℝ) (x : n → ℝ)
    (y : m → ℝ) :
    (Mᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [mulVec_transpose, dotProduct_mulVec]

 
theorem quadratic_excessCovariance (u : m → ℝ) :
    u ⬝ᵥ (excessCovariance A S *ᵥ u) = (Aᵀ *ᵥ u - u) ⬝ᵥ (S *ᵥ (Aᵀ *ᵥ u - u)) := by
  have h1 : Aᵀ *ᵥ u - u = (A - 1)ᵀ *ᵥ u := by
    rw [transpose_sub, transpose_one, sub_mulVec, one_mulVec]
  rw [h1, dotProduct_transpose_mulVec_mulVec, excessCovariance, ← mulVec_mulVec, ← mulVec_mulVec,
    transpose_sub, transpose_one]

theorem transpose_lyapunovShift_mulVec (u : m → ℝ) :
    (lyapunovShift A)ᵀ *ᵥ u = Aᵀ *ᵥ u - (2 : ℝ)⁻¹ • u := by
  rw [lyapunovShift, transpose_sub, transpose_smul, transpose_one, sub_mulVec, smul_mulVec,
    one_mulVec]

variable [Nonempty m]

 
theorem mulVec_excess_eq_zero_iff
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) (hS : S.PosDef)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = A * S * Aᵀ) :
    (V - S) *ᵥ u = 0 ↔ Aᵀ *ᵥ u = u := by
  have hD := excessCovariance_posSemidef_of_gain_stable hA hS.posSemidef hV
  have hL := lyapunov_excess_identity A S V hV
  have hDt : (V - S)ᵀ = V - S := by
    have h1 := hD.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have h0 : (lyapunovShift A) *ᵥ ((V - S) *ᵥ u) + (V - S) *ᵥ ((lyapunovShift A)ᵀ *ᵥ u) =
      excessCovariance A S *ᵥ u := by
    rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, hL]
  constructor
  · intro h
    rw [h, mulVec_zero, zero_add] at h0
    have h1 : u ⬝ᵥ (excessCovariance A S *ᵥ u) = 0 := by
      rw [← h0, ← dotProduct_transpose_mulVec_mulVec, hDt, h, zero_dotProduct]
    rw [quadratic_excessCovariance] at h1
    by_contra hne
    have h2 := hS.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
    rw [star_trivial, h1] at h2
    exact lt_irrefl _ h2
  · intro h
    have h1 : excessCovariance A S *ᵥ u = 0 := by
      rw [excessCovariance, ← mulVec_mulVec, sub_mulVec, one_mulVec, h, sub_self, mulVec_zero]
    have h2 : A *ᵥ ((V - S) *ᵥ u) = 0 := by
      rw [h1, transpose_lyapunovShift_mulVec, h, lyapunovShift, sub_mulVec, smul_mulVec, one_mulVec,
        mulVec_sub, mulVec_smul] at h0
      rw [← h0]
      module
    exact eq_zero_of_mulVec_eq_zero (det_ne_zero_of_gain_stable hA) h2



theorem mulVec_total_eq_zero_iff
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) (hS : S.PosDef)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = A * S * Aᵀ)
    (hSG : (S - A * S * Aᵀ).PosSemidef) :
    (V - A * S * Aᵀ) *ᵥ u = 0 ↔ Aᵀ *ᵥ u = u := by
  have hD := excessCovariance_posSemidef_of_gain_stable hA hS.posSemidef hV
  have h0 : (V - A * S * Aᵀ) *ᵥ u = (V - S) *ᵥ u + (S - A * S * Aᵀ) *ᵥ u := by
    rw [← add_mulVec, sub_add_sub_cancel]
  rw [← mulVec_excess_eq_zero_iff hA hS hV]
  constructor
  · intro h
    refine hD.dotProduct_mulVec_zero_iff.1 (le_antisymm ?_ (hD.dotProduct_mulVec_nonneg u))
    have h1 := congrArg (fun v => star u ⬝ᵥ v) (h0.symm.trans h)
    simp only [dotProduct_add, dotProduct_zero] at h1
    linarith [hSG.dotProduct_mulVec_nonneg u]
  · intro h
    rw [h0, h, zero_add]
    refine hSG.dotProduct_mulVec_zero_iff.1 ?_
    have h1 := (mulVec_excess_eq_zero_iff hA hS hV).1 h
    rw [star_trivial, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, h1,
      ← dotProduct_transpose_mulVec_mulVec A, h1, sub_self]



theorem ker_total_eq
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) (hS : S.PosDef)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = A * S * Aᵀ)
    (hSG : (S - A * S * Aᵀ).PosSemidef) :
    LinearMap.ker (V - A * S * Aᵀ).mulVecLin = LinearMap.ker (V - S).mulVecLin ∧
      LinearMap.ker (V - S).mulVecLin = LinearMap.ker (Aᵀ - 1).mulVecLin := by
  constructor <;>
  · ext u
    simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_total_eq_zero_iff hA hS hV hSG,
      mulVec_excess_eq_zero_iff hA hS hV, sub_mulVec Aᵀ, one_mulVec, sub_eq_zero]

end Lyapunov

section Integral

open NormedSpace MeasureTheory Filter
open scoped Matrix.Norms.Frobenius Topology

variable {m : Type*} [Fintype m] [DecidableEq m] {A S V : Matrix m m ℝ}



theorem quadratic_excess_integral
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) (hS : S.PosSemidef)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = A * S * Aᵀ) (u : m → ℝ) :
    u ⬝ᵥ ((V - S) *ᵥ u) = ∫ t in Set.Ioi (0 : ℝ),
      ((Aᵀ - 1) *ᵥ (exp (t • -(lyapunovShift A)ᵀ) *ᵥ u)) ⬝ᵥ
        (S *ᵥ ((Aᵀ - 1) *ᵥ (exp (t • -(lyapunovShift A)ᵀ) *ᵥ u))) := by
  set B := lyapunovShift A with hB
  set D := V - S with hD
  have hL : B * D + D * Bᵀ = excessCovariance A S := lyapunov_excess_identity A S V hV
  set F : ℝ → Matrix m m ℝ := fun t => exp (t • -Bᵀ) with hF
  have hFt (t : ℝ) : F t = (exp (t • -B))ᵀ := by
    rw [hF, ← Matrix.exp_transpose, transpose_smul, transpose_neg]
  obtain ⟨M, c, -, hc, hE⟩ := exp_decay B (lyapunovShift_spectrum_re hA)
  have hF0 : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => c * t) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg hc).mpr tendsto_id
    refine squeeze_zero_norm' (a := fun t => M * Real.exp (c * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      rw [hFt, Matrix.frobenius_norm_transpose]
      exact hE t ht
    · simpa using (Real.tendsto_exp_atBot.comp h0).const_mul M
  let L : Matrix m m ℝ →L[ℝ] (m → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun X => X *ᵥ u
      map_add' := fun X Y => add_mulVec X Y u
      map_smul' := fun r X => smul_mulVec r X u }
  have hz (t : ℝ) : HasDerivAt (fun t => F t *ᵥ u) (-(Bᵀ *ᵥ (F t *ᵥ u))) t := by
    have h1 := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (-Bᵀ) t)
    refine h1.congr_deriv ?_
    change (-Bᵀ * exp (t • -Bᵀ)) *ᵥ u = -(Bᵀ *ᵥ (exp (t • -Bᵀ) *ᵥ u))
    rw [neg_mul, neg_mulVec, mulVec_mulVec]
  have hdot {x y : ℝ → m → ℝ} {x' y' : m → ℝ} {t : ℝ} (hx : HasDerivAt x x' t)
      (hy : HasDerivAt y y' t) :
      HasDerivAt (fun t => x t ⬝ᵥ y t) (x' ⬝ᵥ y t + x t ⬝ᵥ y') t := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hx i).mul (hasDerivAt_pi.1 hy i)
  have hmul {y : ℝ → m → ℝ} {y' : m → ℝ} {t : ℝ} (hy : HasDerivAt y y' t) :
      HasDerivAt (fun t => D *ᵥ y t) (D *ᵥ y') t :=
    (LinearMap.toContinuousLinearMap D.mulVecLin).hasFDerivAt.comp_hasDerivAt t hy
  have hg (t : ℝ) : HasDerivAt (fun t => -((F t *ᵥ u) ⬝ᵥ (D *ᵥ (F t *ᵥ u))))
      (((Aᵀ - 1) *ᵥ (F t *ᵥ u)) ⬝ᵥ (S *ᵥ ((Aᵀ - 1) *ᵥ (F t *ᵥ u)))) t := by
    refine (hdot (hz t) (hmul (hz t))).neg.congr_deriv ?_
    have h1 : (F t *ᵥ u) ⬝ᵥ (excessCovariance A S *ᵥ (F t *ᵥ u)) =
        ((Aᵀ - 1) *ᵥ (F t *ᵥ u)) ⬝ᵥ (S *ᵥ ((Aᵀ - 1) *ᵥ (F t *ᵥ u))) := by
      rw [quadratic_excessCovariance, sub_mulVec Aᵀ, one_mulVec]
    rw [← h1, ← hL, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
      neg_dotProduct, mulVec_neg, dotProduct_neg, dotProduct_transpose_mulVec_mulVec]
    ring
  have hlim : Tendsto (fun t => -((F t *ᵥ u) ⬝ᵥ (D *ᵥ (F t *ᵥ u)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => F t *ᵥ u) atTop (𝓝 0) := by
      have h2 := (L.continuous.tendsto 0).comp hF0
      rwa [map_zero] at h2
    have h3 : Continuous fun x : m → ℝ => -(x ⬝ᵥ (D *ᵥ x)) := by
      simp only [dotProduct, mulVec]
      fun_prop
    have h4 := (h3.tendsto 0).comp h1
    rwa [zero_dotProduct, neg_zero] at h4
  have h1 := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ)) (fun t _ => hg t)
    (fun t _ => by
      have h2 := hS.dotProduct_mulVec_nonneg ((Aᵀ - 1) *ᵥ (F t *ᵥ u))
      rwa [star_trivial] at h2) hlim
  rw [h1]
  simp [hF]

end Integral

section Contrasts

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m]
  {p : n → ℝ} {K : Matrix n n ℝ} {U : Matrix n m ℝ} {V : Matrix m m ℝ} {f : n → ℝ}

 
theorem transpose_mulVec_eq_zero_iff (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector n)
    (f : n → ℝ) : Uᵀ *ᵥ f = 0 ↔ ∀ i j, f i = f j := by
  constructor
  · intro h i j
    have h1 : simplexProjector n *ᵥ f = 0 := by
      rw [← hP, ← mulVec_mulVec, h, mulVec_zero]
    rw [simplexProjector, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, sub_eq_zero] at h1
    rw [congrFun h1 i, congrFun h1 j]
    simp [simplexOnes]
  · intro h
    obtain ⟨i⟩ := ‹Nonempty n›
    have h1 : f = f i • simplexOnes n := by
      funext j
      simp [simplexOnes, h j i]
    rw [h1, mulVec_smul, tangent_transpose_mul_ones hU hP, smul_zero]

 
theorem transpose_tangentGain_mulVec (hrow : ∀ i, ∑ j, K i j = 1) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector n) (f : n → ℝ) :
    (tangentGain K U)ᵀ *ᵥ (Uᵀ *ᵥ f) = Uᵀ *ᵥ (K *ᵥ f) := by
  have h1 := congrArg transpose
    (tangent_gain_range_of_projector hrow (tangent_transpose_mul_ones hU hP) hP)
  rw [transpose_mul, transpose_transpose, transpose_mul] at h1
  rw [mulVec_mulVec, mulVec_mulVec, h1]
  rfl



theorem transpose_tangentGain_fixed_iff (hrow : ∀ i, ∑ j, K i j = 1) (hpsum : ∑ i, p i = 1)
    (hstat : Kᵀ *ᵥ p = p) (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector n) (f : n → ℝ) :
    (tangentGain K U)ᵀ *ᵥ (Uᵀ *ᵥ f) = Uᵀ *ᵥ f ↔ K *ᵥ f = f := by
  rw [transpose_tangentGain_mulVec hrow hU hP]
  constructor
  · intro h
    have h1 : Uᵀ *ᵥ (K *ᵥ f - f) = 0 := by rw [mulVec_sub, h, sub_self]
    have h2 := (transpose_mulVec_eq_zero_iff hU hP _).1 h1
    have h3 : p ⬝ᵥ (K *ᵥ f - f) = 0 := by
      rw [dotProduct_sub, ← dotProduct_transpose_mulVec_mulVec, hstat, sub_self]
    funext i
    have h4 : p ⬝ᵥ (K *ᵥ f - f) = (K *ᵥ f - f) i := by
      rw [dotProduct, Finset.sum_congr rfl fun j _ => by rw [h2 j i], ← Finset.sum_mul, hpsum,
        one_mul]
    rw [h3] at h4
    exact sub_eq_zero.1 h4.symm
  · intro h
    rw [h]

omit [Nonempty n] in
 
theorem quadratic_tangentCovariance (hpsum : ∑ i, p i = 1) (hP : U * Uᵀ = simplexProjector n)
    (f : n → ℝ) : (Uᵀ *ᵥ f) ⬝ᵥ (tangentCovariance p U *ᵥ (Uᵀ *ᵥ f)) =
      ∑ i, p i * (f i - ∑ j, p j * f j) ^ 2 := by
  have h1 := probabilityCovariance_quadratic p f hpsum
  rw [covariance_factorization_of_projector hpsum hP, star_trivial, ← mulVec_mulVec,
    ← mulVec_mulVec] at h1
  rw [← h1, mulVec_transpose, ← dotProduct_mulVec]
  rfl

 
theorem quadratic_tangentContinuationCovariance (hrow : ∀ i, ∑ j, K i j = 1)
    (hpsum : ∑ i, p i = 1) (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector n) (f : n → ℝ) :
    (Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance p K U *ᵥ (Uᵀ *ᵥ f)) =
      ∑ i, p i * ((K *ᵥ f) i - ∑ j, p j * (K *ᵥ f) j) ^ 2 := by
  rw [← quadratic_tangentCovariance hpsum hP, tangentContinuationCovariance, ← mulVec_mulVec,
    ← mulVec_mulVec, ← dotProduct_transpose_mulVec_mulVec, transpose_tangentGain_mulVec hrow hU hP]

variable [Nonempty m]





theorem scalar_calibration (hp : ∀ i, 0 < p i) (hpsum : ∑ i, p i = 1) (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j = 1) (hstat : Kᵀ *ᵥ p = p) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector n)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain K U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain K U) * V + V * (lyapunovShift (tangentGain K U))ᵀ =
      tangentContinuationCovariance p K U) (hf : ∃ i j, f i ≠ f j) :
    (0 < (Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance p K U *ᵥ (Uᵀ *ᵥ f)) ∧
      (Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance p K U *ᵥ (Uᵀ *ᵥ f)) ≤
        ∑ i, p i * (f i - ∑ j, p j * f j) ^ 2 ∧
      ∑ i, p i * (f i - ∑ j, p j * f j) ^ 2 ≤ (Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f))) ∧
    ((Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f)) =
        (Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance p K U *ᵥ (Uᵀ *ᵥ f)) ↔ K *ᵥ f = f) ∧
    ((Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f)) = ∑ i, p i * (f i - ∑ j, p j * f j) ^ 2 ↔ K *ᵥ f = f) := by
  have hUt := tangent_transpose_mul_ones hU hP
  have hS := tangentCovariance_posDef hp hpsum hU hUt
  obtain ⟨hVS, hSG, -⟩ :=
    sampling_resampling_covariance_order_simplex hp hpsum hK hrow hstat hU hP hA hV
  have hV' : lyapunovShift (tangentGain K U) * V + V * (lyapunovShift (tangentGain K U))ᵀ =
      tangentGain K U * tangentCovariance p U * (tangentGain K U)ᵀ := hV
  set u := Uᵀ *ᵥ f with hu
  have hu0 : u ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hf
    exact fun h => hij ((transpose_mulVec_eq_zero_iff hU hP f).1 h i j)
  have hVar : u ⬝ᵥ (tangentCovariance p U *ᵥ u) = ∑ i, p i * (f i - ∑ j, p j * f j) ^ 2 :=
    quadratic_tangentCovariance hpsum hP f
  have h1 := hVS.dotProduct_mulVec_nonneg u
  have h2 := hSG.dotProduct_mulVec_nonneg u
  have hfix := transpose_tangentGain_fixed_iff hrow hpsum hstat hU hP f
  rw [star_trivial, sub_mulVec, dotProduct_sub] at h1 h2
  rw [← hVar]
  refine ⟨⟨?_, by linarith, by linarith⟩, ?_, ?_⟩
  · have h3 : (tangentGain K U)ᵀ *ᵥ u ≠ 0 := by
      intro h0
      exact hu0 (eq_zero_of_mulVec_eq_zero
        (by rw [det_transpose]; exact det_ne_zero_of_gain_stable hA) h0)
    have h4 := hS.dotProduct_mulVec_pos h3
    rw [star_trivial, dotProduct_transpose_mulVec_mulVec, mulVec_mulVec, mulVec_mulVec] at h4
    exact h4
  · have h3 : (V - tangentContinuationCovariance p K U).PosSemidef := by
      have h4 := hVS.add hSG
      rwa [sub_add_sub_cancel] at h4
    rw [← hfix, ← mulVec_total_eq_zero_iff hA hS hV' hSG]
    refine Iff.trans ?_ h3.dotProduct_mulVec_zero_iff
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_eq_zero]
  · rw [← hfix, ← mulVec_excess_eq_zero_iff hA hS hV', ← hVS.dotProduct_mulVec_zero_iff,
      star_trivial, sub_mulVec, dotProduct_sub, sub_eq_zero]

omit [Nonempty m] in




theorem eigenfunction_variances (hpsum : ∑ i, p i = 1) (hrow : ∀ i, ∑ j, K i j = 1)
    (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector n)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain K U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain K U) * V + V * (lyapunovShift (tangentGain K U))ᵀ =
      tangentContinuationCovariance p K U) (hf : ∃ i j, f i ≠ f j) {β : ℝ}
    (hβ : K *ᵥ f = β • f) :
    1 / 2 < β ∧
    (Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance p K U *ᵥ (Uᵀ *ᵥ f)) =
      β ^ 2 * ∑ i, p i * (f i - ∑ j, p j * f j) ^ 2 ∧
    (Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f)) =
      β ^ 2 / (2 * β - 1) * ∑ i, p i * (f i - ∑ j, p j * f j) ^ 2 ∧
    (Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f)) - ∑ i, p i * (f i - ∑ j, p j * f j) ^ 2 =
      (1 - β) ^ 2 / (2 * β - 1) * ∑ i, p i * (f i - ∑ j, p j * f j) ^ 2 ∧
    (Uᵀ *ᵥ f) ⬝ᵥ (tangentContinuationCovariance p K U *ᵥ (Uᵀ *ᵥ f)) =
      (2 * β - 1) * (Uᵀ *ᵥ f) ⬝ᵥ (V *ᵥ (Uᵀ *ᵥ f)) := by
  have hVar : (Uᵀ *ᵥ f) ⬝ᵥ (tangentCovariance p U *ᵥ (Uᵀ *ᵥ f)) =
      ∑ i, p i * (f i - ∑ j, p j * f j) ^ 2 := quadratic_tangentCovariance hpsum hP f
  have hu0 : Uᵀ *ᵥ f ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hf
    exact fun h => hij ((transpose_mulVec_eq_zero_iff hU hP f).1 h i j)
  have hAu : (tangentGain K U)ᵀ *ᵥ (Uᵀ *ᵥ f) = β • (Uᵀ *ᵥ f) := by
    rw [transpose_tangentGain_mulVec hrow hU hP, hβ, mulVec_smul]
  rw [← hVar]
  set u := Uᵀ *ᵥ f with hu
  set A := tangentGain K U with hAdef
  have hβ1 : 1 / 2 < β := by
    have h1 : (β • (1 : Matrix m m ℝ) - A).det = 0 := by
      rw [← det_transpose]
      refine exists_mulVec_eq_zero_iff.1 ⟨u, hu0, ?_⟩
      rw [transpose_sub, transpose_smul, transpose_one, sub_mulVec, smul_mulVec, one_mulVec, hAu,
        sub_self]
    have h2 : (β : ℂ) ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
      have h3 := (RingHom.map_det Complex.ofRealHom (β • (1 : Matrix m m ℝ) - A)).symm
      rw [h1, map_zero] at h3
      rw [← h3]
      congr 1
      ext i j
      simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply, apply_ite]
    have h3 := hA _ h2
    rw [Complex.ofReal_re] at h3
    linarith
  have hG : u ⬝ᵥ (tangentContinuationCovariance p K U *ᵥ u) =
      β ^ 2 * (u ⬝ᵥ (tangentCovariance p U *ᵥ u)) := by
    rw [tangentContinuationCovariance, ← hAdef, ← mulVec_mulVec, ← mulVec_mulVec,
      ← dotProduct_transpose_mulVec_mulVec A, hAu, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hB : (lyapunovShift A)ᵀ *ᵥ u = (β - 1 / 2) • u := by
    rw [transpose_lyapunovShift_mulVec, hAu]
    module
  have hL : u ⬝ᵥ (tangentContinuationCovariance p K U *ᵥ u) = (2 * β - 1) * u ⬝ᵥ (V *ᵥ u) := by
    rw [← hV, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
      ← dotProduct_transpose_mulVec_mulVec (lyapunovShift A), hB, mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  have h0 : 2 * β - 1 ≠ 0 := by linarith
  have hVf : u ⬝ᵥ (V *ᵥ u) = β ^ 2 / (2 * β - 1) * (u ⬝ᵥ (tangentCovariance p U *ᵥ u)) := by
    rw [hG] at hL
    rw [div_mul_eq_mul_div, eq_div_iff h0, hL, mul_comm]
  refine ⟨hβ1, hG, hVf, ?_, hL⟩
  have h1 : β ^ 2 / (2 * β - 1) - 1 = (1 - β) ^ 2 / (2 * β - 1) := by
    rw [div_sub_one h0]
    congr 1
    ring
  rw [hVf, ← h1, sub_mul, one_mul]

end Contrasts

end CovarianceLoss.PersistentCoverage
