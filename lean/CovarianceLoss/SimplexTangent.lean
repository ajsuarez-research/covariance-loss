import CovarianceLoss.SamplingCovarianceOrder

namespace CovarianceLoss.CovarianceOrder

open Matrix

def simplexOnes (n : Type*) : n → ℝ := fun _ => 1

noncomputable def simplexProjector (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℝ :=
  1 - (Fintype.card n : ℝ)⁻¹ • vecMulVec (simplexOnes n) (simplexOnes n)

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma probabilityCovariance_mul_ones {p : n → ℝ} (hp : ∑ i, p i = 1) :
    probabilityCovariance p *ᵥ simplexOnes n = 0 := by
  have hdiag : diagonal p *ᵥ simplexOnes n = p := by
    ext i
    simp [Matrix.mulVec_diagonal, simplexOnes]
  have hdot : p ⬝ᵥ simplexOnes n = 1 := by simpa [simplexOnes, dotProduct] using hp
  have hvv : vecMulVec p p *ᵥ simplexOnes n = p := by
    rw [Matrix.vecMulVec_mulVec, hdot]
    simp
  rw [probabilityCovariance, Matrix.sub_mulVec, hdiag, hvv, sub_self]

lemma ones_vecMul_probabilityCovariance {p : n → ℝ} (hp : ∑ i, p i = 1) :
    simplexOnes n ᵥ* probabilityCovariance p = 0 := by
  have hdiag : simplexOnes n ᵥ* diagonal p = p := by
    ext i
    simp [Matrix.vecMul_diagonal, simplexOnes]
  have hdot : simplexOnes n ⬝ᵥ p = 1 := by simpa [simplexOnes, dotProduct] using hp
  have hvv : simplexOnes n ᵥ* vecMulVec p p = p := by
    rw [Matrix.vecMul_vecMulVec, hdot]
    simp
  rw [probabilityCovariance, Matrix.vecMul_sub, hdiag, hvv, sub_self]

lemma simplexProjector_mul_of_vecMul_ones_eq_zero {m : Type*} {C : Matrix n m ℝ}
    (hC : simplexOnes n ᵥ* C = 0) : simplexProjector n * C = C := by
  simp [simplexProjector, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.vecMulVec_mul, hC]

lemma mul_simplexProjector_of_mulVec_ones_eq_zero {m : Type*} {C : Matrix m n ℝ}
    (hC : C *ᵥ simplexOnes n = 0) : C * simplexProjector n = C := by
  simp [simplexProjector, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_vecMulVec, hC]

lemma covariance_factorization_of_projector {m : Type*} [Fintype m] [DecidableEq m]
    {p : n → ℝ} {U : Matrix n m ℝ} (hp : ∑ i, p i = 1)
    (hP : U * Uᵀ = simplexProjector n) :
    probabilityCovariance p = U * (Uᵀ * probabilityCovariance p * U) * Uᵀ := by
  have hPCP : simplexProjector n * probabilityCovariance p * simplexProjector n =
      probabilityCovariance p := by
    rw [simplexProjector_mul_of_vecMul_ones_eq_zero (ones_vecMul_probabilityCovariance hp),
      mul_simplexProjector_of_mulVec_ones_eq_zero (probabilityCovariance_mul_ones hp)]
  calc
    probabilityCovariance p = simplexProjector n * probabilityCovariance p * simplexProjector n :=
      hPCP.symm
    _ = U * (Uᵀ * probabilityCovariance p * U) * Uᵀ := by
      rw [← hP]
      simp only [Matrix.mul_assoc]

lemma simplexProjector_mul_ones [Nonempty n] : simplexProjector n *ᵥ simplexOnes n = 0 := by
  rw [simplexProjector, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec]
  have hcard : simplexOnes n ⬝ᵥ simplexOnes n = (Fintype.card n : ℝ) := by
    simp [simplexOnes, dotProduct]
  rw [hcard]
  have hc : (Fintype.card n : ℝ) ≠ 0 := by positivity
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, simplexOnes, op_smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma tangent_transpose_mul_ones {m : Type*} [Fintype m] [DecidableEq m] [Nonempty n]
    {U : Matrix n m ℝ} (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector n) :
    Uᵀ *ᵥ simplexOnes n = 0 := by
  have hUP : Uᵀ * simplexProjector n = Uᵀ := by
    rw [← hP, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have h := congrArg (fun M : Matrix m n ℝ => M *ᵥ simplexOnes n) hUP
  simp only [← Matrix.mulVec_mulVec, simplexProjector_mul_ones, Matrix.mulVec_zero] at h
  exact h.symm

lemma tangent_gain_range_of_projector {m : Type*} [Fintype m] [DecidableEq m] [Nonempty n]
    {K : Matrix n n ℝ} {U : Matrix n m ℝ} (hrow : ∀ i, ∑ j, K i j = 1)
    (hUt : Uᵀ *ᵥ simplexOnes n = 0) (hP : U * Uᵀ = simplexProjector n) :
    Kᵀ * U = U * (Uᵀ * Kᵀ * U) := by
  have hKones : K *ᵥ simplexOnes n = simplexOnes n := by
    ext i
    simp [Matrix.mulVec, dotProduct, simplexOnes, hrow i]
  have hKUones : simplexOnes n ᵥ* (Kᵀ * U) = 0 := by
    calc
      simplexOnes n ᵥ* (Kᵀ * U) = (simplexOnes n ᵥ* Kᵀ) ᵥ* U :=
        (Matrix.vecMul_vecMul _ _ _).symm
      _ = (K *ᵥ simplexOnes n) ᵥ* U := by rw [Matrix.vecMul_transpose]
      _ = simplexOnes n ᵥ* U := by rw [hKones]
      _ = Uᵀ *ᵥ simplexOnes n := Matrix.vecMul_transpose Uᵀ _
      _ = 0 := hUt
  have hPgain : simplexProjector n * (Kᵀ * U) = Kᵀ * U :=
    simplexProjector_mul_of_vecMul_ones_eq_zero hKUones
  calc
    Kᵀ * U = simplexProjector n * (Kᵀ * U) := hPgain.symm
    _ = (U * Uᵀ) * (Kᵀ * U) := by rw [hP]
    _ = U * (Uᵀ * Kᵀ * U) := by simp only [Matrix.mul_assoc]

lemma tangent_decomposition_of_projector {m : Type*} [Fintype m] [DecidableEq m]
    {p : n → ℝ} {U : Matrix n m ℝ} (hp : ∑ i, p i = 1)
    (hP : U * Uᵀ = simplexProjector n) (x : n → ℝ) :
    ∃ a : m → ℝ, ∃ c : ℝ, x = U *ᵥ a + c • p := by
  let c := ∑ i, x i
  let y := x - c • p
  have hsumcp : ∑ i, c * p i = c := by rw [← Finset.mul_sum, hp, mul_one]
  have hysum : ∑ i, y i = 0 := by
    change ∑ i, (x i - c * p i) = 0
    rw [Finset.sum_sub_distrib, hsumcp]
    simp [c]
  have hyP : simplexProjector n *ᵥ y = y := by
    rw [simplexProjector, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec]
    have hdot : simplexOnes n ⬝ᵥ y = 0 := by simpa [simplexOnes, dotProduct] using hysum
    rw [hdot]
    simp
  have hy : y = U *ᵥ (Uᵀ *ᵥ y) := by
    calc
      y = simplexProjector n *ᵥ y := hyP.symm
      _ = (U * Uᵀ) *ᵥ y := by rw [hP]
      _ = U *ᵥ (Uᵀ *ᵥ y) := by rw [Matrix.mulVec_mulVec]
  refine ⟨Uᵀ *ᵥ y, c, ?_⟩
  rw [← hy]
  dsimp [y]
  abel

lemma tangentCovariance_posDef {m : Type*} [Fintype m] [DecidableEq m] [Nonempty n]
    {p : n → ℝ} {U : Matrix n m ℝ} (hp : ∀ i, 0 < p i) (hpsum : ∑ i, p i = 1)
    (hU : Uᵀ * U = 1) (hUt : Uᵀ *ᵥ simplexOnes n = 0) :
    (tangentCovariance p U).PosDef := by
  have hS : (tangentCovariance p U).PosSemidef := by
    have h := (probabilityCovariance_posSemidef (fun i => (hp i).le) hpsum).conjTranspose_mul_mul_same U
    have hUstar : Uᵀ.map (starRingEnd ℝ) = Uᵀ := by ext i j; simp
    simpa [tangentCovariance, Matrix.conjTranspose, hUstar] using h
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hS.isHermitian
  intro u hu
  let f := U *ᵥ u
  let μ := ∑ j, p j * f j
  have hquad : star u ⬝ᵥ tangentCovariance p U *ᵥ u =
      star f ⬝ᵥ probabilityCovariance p *ᵥ f := by
    symm
    simp [tangentCovariance, f, dotProduct_mulVec, ← Matrix.vecMul_vecMul,
      Matrix.vecMul_transpose]
  rw [hquad, probabilityCovariance_quadratic _ _ hpsum]
  change 0 < ∑ i, p i * (f i - μ) ^ 2
  have hsumf : ∑ i, f i = 0 := by
    calc
      ∑ i, f i = ∑ i, ∑ j, U i j * u j := by simp [f, Matrix.mulVec, dotProduct]
      _ = ∑ j, ∑ i, U i j * u j := Finset.sum_comm
      _ = ∑ j, (Uᵀ *ᵥ simplexOnes n) j * u j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [Matrix.mulVec, dotProduct, simplexOnes, Finset.sum_mul]
      _ = 0 := by rw [hUt]; simp
  have hu_of_f0 (hf : f = 0) : u = 0 := by
    have h := congrArg (fun v => Uᵀ *ᵥ v) hf
    simpa [f, Matrix.mulVec_mulVec, hU] using h
  have hex : ∃ i, f i ≠ μ := by
    by_contra h
    push Not at h
    have hm : μ = 0 := by
      have hcard : (Fintype.card n : ℝ) * μ = 0 := by
        calc
          (Fintype.card n : ℝ) * μ = ∑ _i : n, μ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ∑ i, f i := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (h i).symm
          _ = 0 := hsumf
      have hc : (Fintype.card n : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hcard).resolve_left hc
    have hf0 : f = 0 := by
      funext i
      exact (h i).trans hm
    exact hu (hu_of_f0 hf0)
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hp i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩

theorem sampling_resampling_covariance_order_simplex {n m : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m] [Nonempty m] {p : n → ℝ} {K : Matrix n n ℝ}
    {U : Matrix n m ℝ} {V : Matrix m m ℝ}
    (hp : ∀ i, 0 < p i) (hpsum : ∑ i, p i = 1) (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i, ∑ j, K i j = 1) (hstationary : Kᵀ *ᵥ p = p)
    (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector n)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain K U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain K U) * V + V * (lyapunovShift (tangentGain K U))ᵀ =
      tangentContinuationCovariance p K U) :
    (V - tangentCovariance p U).PosSemidef ∧
      (tangentCovariance p U - tangentContinuationCovariance p K U).PosSemidef ∧
      (V = tangentContinuationCovariance p K U ↔ V = tangentCovariance p U) ∧
      (V = tangentCovariance p U ↔ tangentGain K U = 1) ∧
      (tangentGain K U = 1 ↔ K = 1) := by
  have hUt := tangent_transpose_mul_ones hU hP
  have hbase := sampling_resampling_covariance_order (fun i => (hp i).le) hK hrow hstationary
    (covariance_factorization_of_projector hpsum hP)
    (tangentCovariance_posDef hp hpsum hU hUt) hA hV
  have hKI : tangentGain K U = 1 ↔ K = 1 := by
    constructor
    · intro hAeq
      exact kernel_eq_one_of_tangent_gain_eq_one hstationary
        (tangent_gain_range_of_projector hrow hUt hP) hAeq
        (fun x => tangent_decomposition_of_projector hpsum hP x)
    · intro hK1
      subst K
      simp [tangentGain, hU]
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, hKI⟩

end CovarianceLoss.CovarianceOrder
