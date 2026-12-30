import CovarianceLoss.ExternalLimit.SamplingLimit
import CovarianceLoss.SpectralCollapse.TangentSpectrum

















namespace CovarianceLoss.PersistentCoverage

open Matrix ContinuousLinearMap
open CovarianceLoss.CovarianceOrder CovarianceLoss.SpectralCollapse CovarianceLoss.ExternalLimit
open scoped RealInnerProductSpace InnerProduct

universe u

variable {E : Type u} [Fintype E]

 
def tangentSpace (E : Type u) [Fintype E] : Submodule ℝ (EuclideanSpace ℝ E) where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w (hv : ∑ i, v i = 0) (hw : ∑ i, w i = 0)
    change ∑ i, (v + w) i = 0
    simp only [PiLp.add_apply, Finset.sum_add_distrib, hv, hw, add_zero]
  smul_mem' := by
    intro c v (hv : ∑ i, v i = 0)
    change ∑ i, (c • v) i = 0
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv, mul_zero]

theorem mem_tangentSpace {v : EuclideanSpace ℝ E} : v ∈ tangentSpace E ↔ ∑ i, v i = 0 :=
  Iff.rfl

variable [DecidableEq E]

 
theorem starProjection_tangentSpace [Nonempty E] (v : EuclideanSpace ℝ E) :
    (tangentSpace E).starProjection v = toEuclideanCLM (n := E) (𝕜 := ℝ) (simplexProjector E) v := by
  have h1 (i : E) : (toEuclideanCLM (n := E) (𝕜 := ℝ) (simplexProjector E) v) i =
      v i - (Fintype.card E : ℝ)⁻¹ * ∑ j, v j := by
    change (simplexProjector E *ᵥ v.ofLp) i = _
    rw [simplexProjector, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
    simp [simplexOnes, dotProduct]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := tangentSpace E) ?_ fun w hw => ?_
  · rw [mem_tangentSpace]
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_inv_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero), sub_self]
  · rw [mem_tangentSpace] at hw
    rw [PiLp.inner_apply]
    simp only [PiLp.sub_apply, h1, sub_sub_cancel, RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_mul, hw, zero_mul]

 
noncomputable def tangentOp (M : Matrix E E ℝ) : tangentSpace E →L[ℝ] tangentSpace E :=
  (tangentSpace E).orthogonalProjectionOnto ∘L toEuclideanCLM (n := E) (𝕜 := ℝ) M ∘L
    (tangentSpace E).subtypeL

theorem coe_tangentOp (M : Matrix E E ℝ) (v : tangentSpace E) :
    (tangentOp M v : EuclideanSpace ℝ E) =
      (tangentSpace E).starProjection (toEuclideanCLM (n := E) (𝕜 := ℝ) M v) :=
  rfl

 
theorem coe_tangentOp_of_mem {M : Matrix E E ℝ} {v : tangentSpace E}
    (h : toEuclideanCLM (n := E) (𝕜 := ℝ) M v ∈ tangentSpace E) :
    (tangentOp M v : EuclideanSpace ℝ E) = toEuclideanCLM (n := E) (𝕜 := ℝ) M v := by
  rw [coe_tangentOp, Submodule.starProjection_eq_self_iff.2 h]

 
theorem coe_tangentOp_transpose {K : Matrix E E ℝ} (hK : K ∈ rowStochastic ℝ E)
    (v : tangentSpace E) :
    (tangentOp Kᵀ v : EuclideanSpace ℝ E) = toEuclideanCLM (n := E) (𝕜 := ℝ) Kᵀ v :=
  coe_tangentOp_of_mem ((sum_transpose_mulVec_real hK _).trans v.2)

 
theorem coe_tangentOp_probabilityCovariance {p : E → ℝ} (hp : ∑ i, p i = 1) (v : tangentSpace E) :
    (tangentOp (probabilityCovariance p) v : EuclideanSpace ℝ E) =
      toEuclideanCLM (n := E) (𝕜 := ℝ) (probabilityCovariance p) v := by
  refine coe_tangentOp_of_mem ?_
  have h1 : simplexOnes E ⬝ᵥ (probabilityCovariance p *ᵥ (v : EuclideanSpace ℝ E).ofLp) = 0 := by
    rw [dotProduct_mulVec, ones_vecMul_probabilityCovariance hp, zero_dotProduct]
  simpa [simplexOnes, dotProduct, mem_tangentSpace] using h1



theorem adjoint_tangentOp (M : Matrix E E ℝ) : (tangentOp M)† = tangentOp Mᵀ := by
  rw [tangentOp, adjoint_comp, adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto, tangentOp, toEuclideanCLM_transpose, star_eq_adjoint]
  rfl

section Coordinates

variable {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix E m ℝ}



theorem of_orthonormalBasis [Nonempty E] (b : OrthonormalBasis m ℝ (tangentSpace E))
    (hU : ∀ i j, U i j = (b j : EuclideanSpace ℝ E) i) :
    Uᵀ * U = 1 ∧ U * Uᵀ = simplexProjector E := by
  constructor
  · ext i j
    have h1 := b.inner_eq_ite j i
    rw [Submodule.coe_inner, PiLp.inner_apply] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply, hU]
    simp only [RCLike.inner_apply, conj_trivial] at h1
    rw [h1]
    simp only [eq_comm]
  · ext i j
    have h2 : (tangentSpace E).starProjection (EuclideanSpace.single j (1 : ℝ)) =
        ∑ k, (b k : EuclideanSpace ℝ E) j • (b k : EuclideanSpace ℝ E) := by
      rw [b.starProjection_eq_sum_rankOne, _root_.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_right]
      simp
    rw [starProjection_tangentSpace] at h2
    have h3 := congrArg (fun w : EuclideanSpace ℝ E => w i) h2
    have h4 : (toEuclideanCLM (n := E) (𝕜 := ℝ) (simplexProjector E)
        (EuclideanSpace.single j (1 : ℝ))) i = simplexProjector E i j := by
      change (simplexProjector E *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = _
      simp
    simp only [h4, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h3
    rw [Matrix.mul_apply, h3]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [transpose_apply, hU, hU, mul_comm]

 
noncomputable def tangentIso [Nonempty E] (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E) :
    tangentSpace E ≃ₗᵢ[ℝ] EuclideanSpace ℝ m where
  toFun v := tangentCoord U v
  invFun z := ⟨tangentLift U z, sum_mulVec_eq_zero hU hP z.ofLp⟩
  map_add' v w := by rw [Submodule.coe_add, map_add]
  map_smul' c v := by rw [Submodule.coe_smul, map_smul, RingHom.id_apply]
  left_inv v := Subtype.ext (tangentLift_tangentCoord hP v.2)
  right_inv z := by
    refine WithLp.ofLp_injective 2 ?_
    change Uᵀ *ᵥ (U *ᵥ z.ofLp) = z.ofLp
    rw [mulVec_mulVec, hU, one_mulVec]
  norm_map' v := norm_tangentCoord hP v.2

variable [Nonempty E] (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)

theorem tangentIso_apply (v : tangentSpace E) : tangentIso hU hP v = tangentCoord U v := rfl

theorem coe_tangentIso_symm (z : EuclideanSpace ℝ m) :
    ((tangentIso hU hP).symm z : EuclideanSpace ℝ E) = tangentLift U z := rfl

 
noncomputable def tangentBasis : OrthonormalBasis m ℝ (tangentSpace E) :=
  (EuclideanSpace.basisFun m ℝ).map (tangentIso hU hP).symm

theorem tangentBasis_apply (i : E) (j : m) :
    (tangentBasis hU hP j : EuclideanSpace ℝ E) i = U i j := by
  rw [tangentBasis, OrthonormalBasis.map_apply, coe_tangentIso_symm, EuclideanSpace.basisFun_apply]
  change (U *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = _
  simp

omit hU hP in


theorem exists_orthonormalBasis_iff :
    (∃ b : OrthonormalBasis m ℝ (tangentSpace E),
      ∀ i j, U i j = (b j : EuclideanSpace ℝ E) i) ↔
        Uᵀ * U = 1 ∧ U * Uᵀ = simplexProjector E :=
  ⟨fun ⟨b, hb⟩ => of_orthonormalBasis b hb,
    fun h => ⟨tangentBasis h.1 h.2, fun i j => (tangentBasis_apply h.1 h.2 i j).symm⟩⟩

 
noncomputable def coordOp : Matrix m m ℝ ≃⋆ₐ[ℝ] (tangentSpace E →L[ℝ] tangentSpace E) :=
  (toEuclideanCLM (n := m) (𝕜 := ℝ)).trans (tangentIso hU hP).symm.conjStarAlgEquiv

theorem coordOp_apply (M : Matrix m m ℝ) (v : tangentSpace E) :
    coordOp hU hP M v = (tangentIso hU hP).symm
      (toEuclideanCLM (n := m) (𝕜 := ℝ) M (tangentIso hU hP v)) :=
  rfl

 
theorem coordOp_compress (M : Matrix E E ℝ) : coordOp hU hP (Uᵀ * M * U) = tangentOp M := by
  ext1 v
  refine Subtype.ext ?_
  rw [coordOp_apply, coe_tangentIso_symm, coe_tangentOp, starProjection_tangentSpace]
  refine WithLp.ofLp_injective 2 ?_
  change U *ᵥ ((Uᵀ * M * U) *ᵥ (Uᵀ *ᵥ (v : EuclideanSpace ℝ E).ofLp)) =
    simplexProjector E *ᵥ (M *ᵥ (v : EuclideanSpace ℝ E).ofLp)
  rw [← mulVec_mulVec, mulVec_transpose_mulVec hP v.2, ← mulVec_mulVec, mulVec_mulVec, hP]

theorem coordOp_transpose (M : Matrix m m ℝ) : coordOp hU hP Mᵀ = (coordOp hU hP M)† := by
  rw [← star_eq_adjoint, ← map_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

 
theorem coordOp_tangentGain (K : Matrix E E ℝ) :
    coordOp hU hP (tangentGain K U) = tangentOp Kᵀ :=
  coordOp_compress hU hP Kᵀ

 
theorem coordOp_tangentCovariance (p : E → ℝ) :
    coordOp hU hP (tangentCovariance p U) = tangentOp (probabilityCovariance p) :=
  coordOp_compress hU hP _

 
theorem coordOp_tangentContinuationCovariance (p : E → ℝ) (K : Matrix E E ℝ) :
    coordOp hU hP (tangentContinuationCovariance p K U) =
      tangentOp Kᵀ * tangentOp (probabilityCovariance p) * (tangentOp Kᵀ)† := by
  rw [tangentContinuationCovariance, map_mul, map_mul, coordOp_transpose, coordOp_tangentGain,
    coordOp_tangentCovariance]

 
theorem isPositive_coordOp_iff {M : Matrix m m ℝ} :
    (coordOp hU hP M).IsPositive ↔ M.PosSemidef := by
  rw [← isPositive_toLinearMap_iff, ← Matrix.isPositive_toEuclideanLin_iff,
    ← LinearMap.isPositive_linearIsometryEquiv_conj_iff (tangentIso hU hP).symm]
  rfl

 
theorem coordOp_le_iff {M N : Matrix m m ℝ} :
    coordOp hU hP M ≤ coordOp hU hP N ↔ (N - M).PosSemidef := by
  rw [ContinuousLinearMap.le_def, ← map_sub, isPositive_coordOp_iff]

theorem inner_coordOp (M : Matrix m m ℝ) (v w : tangentSpace E) :
    ⟪v, coordOp hU hP M w⟫ = ⟪tangentIso hU hP v,
      toEuclideanCLM (n := m) (𝕜 := ℝ) M (tangentIso hU hP w)⟫ := by
  rw [coordOp_apply, LinearIsometryEquiv.inner_map_eq_flip]

end Coordinates

end CovarianceLoss.PersistentCoverage
