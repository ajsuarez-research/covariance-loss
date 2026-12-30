import CovarianceLoss.PersistentCoverage.PluginShape
import CovarianceLoss.PersistentCoverage.TangentTheorem


















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix ContinuousLinearMap
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit CovarianceLoss.Interior
open CovarianceLoss.ExternalLimit
open scoped Topology ENNReal NNReal RealInnerProductSpace InnerProduct Ring

universe u

section Weights

variable {m m' : Type*} [Fintype m] [Fintype m']



theorem exists_equiv_of_map_eq {β : Type*} {f : m → β} {g : m' → β}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ σ : m ≃ m', ∀ i, g (σ i) = f i := by
  classical
  have h1 (c : β) : Nonempty ({i // f i = c} ≃ {j // g j = c}) := by
    refine Fintype.card_eq.1 ?_
    have h2 := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at h2
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [Finset.card, Finset.filter, eq_comm] using h2
  exact ⟨Equiv.ofFiberEquiv fun c => (h1 c).some, fun i => Equiv.ofFiberEquiv_map _ i⟩

 
theorem weightedChiSq_congr {f : m → ℝ} {g : m' → ℝ}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : weightedChiSq f = weightedChiSq g := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_eq h
  have h1 := (measurePreserving_piCongrLeft (fun _ : m' => gaussianReal 0 1) σ).map_eq
  rw [weightedChiSq, weightedChiSq, ← h1,
    Measure.map_map (measurable_weightedSum g) (MeasurableEquiv.measurable _)]
  refine congrArg (fun F => Measure.map F _) (funext fun z => ?_)
  rw [Function.comp_apply, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hσ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

end Weights

variable {E : Type u} [Fintype E]

section Eigenvalues

theorem finrank_tangentSpace [Nonempty E] :
    Module.finrank ℝ (tangentSpace E) = Fintype.card E - 1 := by
  classical
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  rw [(tangentIso hU hP).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

 
noncomputable def tangentEigenvalues [Nonempty E] {C : tangentSpace E →L[ℝ] tangentSpace E}
    (hC : (C : tangentSpace E →ₗ[ℝ] tangentSpace E).IsSymmetric) : Fin (Fintype.card E - 1) → ℝ :=
  hC.eigenvalues finrank_tangentSpace

theorem tangentEigenvalues_antitone [Nonempty E] {C : tangentSpace E →L[ℝ] tangentSpace E}
    (hC : (C : tangentSpace E →ₗ[ℝ] tangentSpace E).IsSymmetric) :
    Antitone (tangentEigenvalues hC) :=
  hC.eigenvalues_antitone finrank_tangentSpace

variable [DecidableEq E] {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix E m ℝ} [Nonempty E]
  (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)

theorem exists_coordOp (C : tangentSpace E →L[ℝ] tangentSpace E) :
    ∃ M : Matrix m m ℝ, coordOp hU hP M = C :=
  ⟨(coordOp hU hP).symm C, StarAlgEquiv.apply_symm_apply _ C⟩

theorem toMatrix_coordOp (M : Matrix m m ℝ) :
    LinearMap.toMatrix (tangentBasis hU hP).toBasis (tangentBasis hU hP).toBasis
      (coordOp hU hP M : tangentSpace E →ₗ[ℝ] tangentSpace E) = M := by
  ext i j
  have h1 (k : m) : tangentIso hU hP (tangentBasis hU hP k) = EuclideanSpace.single k 1 := by
    rw [tangentBasis, OrthonormalBasis.map_apply, LinearIsometryEquiv.apply_symm_apply,
      EuclideanSpace.basisFun_apply]
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  change ⟪tangentBasis hU hP i, coordOp hU hP M (tangentBasis hU hP j)⟫ = _
  rw [inner_coordOp, h1, h1, inner_toEuclideanCLM]
  simp

 
theorem map_tangentEigenvalues {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {C : tangentSpace E →L[ℝ] tangentSpace E} (hMC : coordOp hU hP M = C)
    (hC : (C : tangentSpace E →ₗ[ℝ] tangentSpace E).IsSymmetric) :
    Finset.univ.val.map hM.eigenvalues = Finset.univ.val.map (tangentEigenvalues hC) := by
  have h1 := hM.roots_charpoly_eq_eigenvalues
  have h2 := hC.roots_charpoly_eq_eigenvalues finrank_tangentSpace
  subst hMC
  rw [← LinearMap.charpoly_toMatrix _ (tangentBasis hU hP).toBasis, toMatrix_coordOp, h1] at h2
  exact h2

theorem one_le_tangentEigenvalues {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {C : tangentSpace E →L[ℝ] tangentSpace E} (hMC : coordOp hU hP M = C)
    (hC : (C : tangentSpace E →ₗ[ℝ] tangentSpace E).IsSymmetric) (h : ∀ j, 1 ≤ hM.eigenvalues j)
    (j : Fin (Fintype.card E - 1)) : 1 ≤ tangentEigenvalues hC j := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_eq (map_tangentEigenvalues hU hP hM hMC hC)
  have h1 := h (σ.symm j)
  rwa [← hσ, Equiv.apply_symm_apply] at h1

theorem weightedChiSq_tangentEigenvalues {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {C : tangentSpace E →L[ℝ] tangentSpace E} (hMC : coordOp hU hP M = C)
    (hC : (C : tangentSpace E →ₗ[ℝ] tangentSpace E).IsSymmetric) :
    weightedChiSq hM.eigenvalues = weightedChiSq (tangentEigenvalues hC) :=
  weightedChiSq_congr (map_tangentEigenvalues hU hP hM hMC hC)

end Eigenvalues

section Contrast

variable [DecidableEq E]

 
noncomputable def contrastVec (f : E → ℝ) : tangentSpace E :=
  (tangentSpace E).orthogonalProjectionOnto (WithLp.toLp 2 f)

 
noncomputable def contrastVariance (W : tangentSpace E →L[ℝ] tangentSpace E) (f : E → ℝ) : ℝ :=
  ⟪contrastVec f, W (contrastVec f)⟫

variable {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix E m ℝ} [Nonempty E]
  (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)

theorem contrastVariance_coordOp (M : Matrix m m ℝ) (f : E → ℝ) :
    contrastVariance (coordOp hU hP M) f = (Uᵀ *ᵥ f) ⬝ᵥ (M *ᵥ (Uᵀ *ᵥ f)) := by
  rw [contrastVariance, inner_coordOp, contrastVec, tangentIso_orthogonalProjectionOnto,
    inner_toEuclideanCLM]
  rfl

end Contrast

section Definite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
def IsPosDef (C : H →L[ℝ] H) : Prop :=
  C.IsPositive ∧ ∀ v, v ≠ 0 → 0 < ⟪v, C v⟫

variable [DecidableEq E] {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix E m ℝ} [Nonempty E]
  (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)

 
theorem isPosDef_coordOp_iff {M : Matrix m m ℝ} : IsPosDef (coordOp hU hP M) ↔ M.PosDef := by
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos ((isPositive_coordOp_iff hU hP).1 h.1).isHermitian
      fun x hx => ?_
    have h1 : (tangentIso hU hP).symm (WithLp.toLp 2 x) ≠ 0 := fun h0 => hx <| by
      have h2 := (LinearIsometryEquiv.map_eq_zero_iff _).1 h0
      exact congrArg WithLp.ofLp h2
    have h2 := h.2 _ h1
    rw [inner_coordOp, LinearIsometryEquiv.apply_symm_apply, inner_toEuclideanCLM] at h2
    rwa [star_trivial]
  · intro h
    refine ⟨(isPositive_coordOp_iff hU hP).2 h.posSemidef, fun v hv => ?_⟩
    have h1 : (tangentIso hU hP v).ofLp ≠ 0 := fun h0 => hv <|
      (LinearIsometryEquiv.map_eq_zero_iff (tangentIso hU hP)).1 (WithLp.ofLp_injective 2 h0)
    have h2 := h.dotProduct_mulVec_pos h1
    rw [star_trivial] at h2
    rw [inner_coordOp, inner_toEuclideanCLM]
    exact h2

theorem posDef_symm {C : tangentSpace E →L[ℝ] tangentSpace E} (hC : IsPosDef C) :
    ((coordOp hU hP).symm C).PosDef := by
  rw [← isPosDef_coordOp_iff hU hP, StarAlgEquiv.apply_symm_apply]
  exact hC

theorem coordOp_inv (M : Matrix m m ℝ) : coordOp hU hP M⁻¹ = (coordOp hU hP M)⁻¹ʳ := by
  rw [nonsing_inv_eq_ringInverse]
  exact map_ringInverse (coordOp hU hP) M

open scoped MatrixOrder in
theorem sqrt_inv_eq {G R : Matrix m m ℝ} (hR : R.PosSemidef) (h : R * R * G = 1) :
    CFC.sqrt G⁻¹ = R := by
  have h1 : R * R = G⁻¹ := (Matrix.inv_eq_left_inv h).symm
  exact CFC.sqrt_unique h1 hR.nonneg

open scoped MatrixOrder in
 
theorem existsUnique_invSqrt {C : tangentSpace E →L[ℝ] tangentSpace E} (hC : IsPosDef C) :
    ∃! R : tangentSpace E →L[ℝ] tangentSpace E, R.IsPositive ∧ R * R * C = 1 := by
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  obtain ⟨M, rfl⟩ := exists_coordOp hU hP C
  have hM := (isPosDef_coordOp_iff hU hP).1 hC
  refine ⟨coordOp hU hP (CFC.sqrt M⁻¹), ⟨(isPositive_coordOp_iff hU hP).2
    (CFC.sqrt_nonneg _).posSemidef, ?_⟩, fun R hR => ?_⟩
  · rw [← map_mul, ← map_mul, Matrix.mul_assoc, sqrt_inv_mul_sqrt_inv_mul hM, map_one]
  · obtain ⟨N, rfl⟩ := exists_coordOp hU hP R
    refine congrArg _ (sqrt_inv_eq ((isPositive_coordOp_iff hU hP).1 hR.1) ?_).symm
    refine (coordOp hU hP).injective ?_
    rw [map_mul, map_mul, map_one]
    exact hR.2

 
theorem coordOp_normalizedCovariance {G V : Matrix m m ℝ}
    {R : tangentSpace E →L[ℝ] tangentSpace E} (hR : R.IsPositive)
    (h : R * R * coordOp hU hP G = 1) :
    coordOp hU hP (normalizedCovariance G V) = R * coordOp hU hP V * R := by
  obtain ⟨N, rfl⟩ := exists_coordOp hU hP R
  have h1 : N * N * G = 1 := by
    refine (coordOp hU hP).injective ?_
    rw [map_mul, map_mul, map_one]
    exact h
  rw [normalizedCovariance, sqrt_inv_eq ((isPositive_coordOp_iff hU hP).1 hR) h1, map_mul, map_mul]

end Definite

section Ellipsoid

variable [DecidableEq E]

 
noncomputable def tangentForm (G : tangentSpace E →L[ℝ] tangentSpace E) (v : EuclideanSpace ℝ E) :
    ℝ :=
  ⟪(tangentSpace E).orthogonalProjectionOnto v, G⁻¹ʳ ((tangentSpace E).orthogonalProjectionOnto v)⟫

omit [DecidableEq E] in
 
theorem tangentForm_coe (G : tangentSpace E →L[ℝ] tangentSpace E) (v : tangentSpace E) :
    tangentForm G v = ⟪v, G⁻¹ʳ v⟫ := by
  rw [tangentForm, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

variable [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ}

 
noncomputable def tangentQuantile (R : HarmonicRule E a)
    (G : ∀ n, (Fin n → E) → tangentSpace E →L[ℝ] tangentSpace E) (α : ℝ) (n : ℕ)
    (x : Fin n → E) : ℝ :=
  lawQuantile ((continuation (R.future n) x).map fun y =>
    n * tangentForm (G n x) (terminalVec R n x y - R.stateVec n x)) (1 - α)



def tangentEllipsoid (R : HarmonicRule E a)
    (G : ∀ n, (Fin n → E) → tangentSpace E →L[ℝ] tangentSpace E) (α : ℝ) (n : ℕ)
    (x : Fin n → E) : Set (EuclideanSpace ℝ E) :=
  {q | ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) ∧
    n * tangentForm (G n x) (q - R.stateVec n x) ≤ tangentQuantile R G α n x}

variable {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix E m ℝ} [Nonempty E]
  (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem tangentForm_coordOp (M : Matrix m m ℝ) (v : EuclideanSpace ℝ E) :
    tangentForm (coordOp hU hP M) v = shapeForm U M v := by
  rw [tangentForm, ← coordOp_inv, inner_coordOp, tangentIso_orthogonalProjectionOnto,
    inner_toEuclideanCLM, shapeForm]

omit [MeasurableSingletonClass E] in
theorem tangentQuantile_coordOp (R : HarmonicRule E a) (M : ∀ n, (Fin n → E) → Matrix m m ℝ)
    (α : ℝ) (n : ℕ) (x : Fin n → E) :
    tangentQuantile R (fun n x => coordOp hU hP (M n x)) α n x = ellipsoidQuantile R U M α n x := by
  simp only [tangentQuantile, ellipsoidQuantile, tangentForm_coordOp]

omit [MeasurableSingletonClass E] in
theorem tangentEllipsoid_coordOp (R : HarmonicRule E a) (M : ∀ n, (Fin n → E) → Matrix m m ℝ)
    (α : ℝ) (n : ℕ) (x : Fin n → E) :
    tangentEllipsoid R (fun n x => coordOp hU hP (M n x)) α n x =
      continuationEllipsoid R U M α n x := by
  simp only [tangentEllipsoid, continuationEllipsoid, tangentQuantile_coordOp, tangentForm_coordOp]

omit [MeasurableSingletonClass E] in
theorem tangentQuantile_eq (R : HarmonicRule E a)
    (G : ∀ n, (Fin n → E) → tangentSpace E →L[ℝ] tangentSpace E) (α : ℝ) :
    ellipsoidQuantile R U (fun n x => (coordOp hU hP).symm (G n x)) α = tangentQuantile R G α := by
  funext n x
  rw [← tangentQuantile_coordOp hU hP]
  simp only [StarAlgEquiv.apply_symm_apply]

omit [MeasurableSingletonClass E] in
theorem tangentEllipsoid_eq (R : HarmonicRule E a)
    (G : ∀ n, (Fin n → E) → tangentSpace E →L[ℝ] tangentSpace E) (α : ℝ) (n : ℕ) (x : Fin n → E) :
    continuationEllipsoid R U (fun n x => (coordOp hU hP).symm (G n x)) α n x =
      tangentEllipsoid R G α n x := by
  rw [← tangentEllipsoid_coordOp hU hP]
  simp only [StarAlgEquiv.apply_symm_apply]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem abs_entry_sub_le (M G : Matrix m m ℝ) (i j : m) :
    |M i j - G i j| ≤ ‖coordOp hU hP M - coordOp hU hP G‖ := by
  have h1 : (M - G) i j = ⟪tangentBasis hU hP i,
      coordOp hU hP (M - G) (tangentBasis hU hP j)⟫ := by
    have h2 := congrFun (congrFun (toMatrix_coordOp hU hP (M - G)) i) j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis] at h2
    exact h2.symm
  rw [← map_sub, ← Matrix.sub_apply, h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(tangentBasis hU hP).norm_eq_one, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [(tangentBasis hU hP).norm_eq_one, mul_one]

omit [MeasurableSingletonClass E] in
 
theorem convergesInProbability_entry {P : Measure E} {M : ∀ n, (Fin n → E) → Matrix m m ℝ}
    {G : Matrix m m ℝ}
    (h : VanishesInProbability P fun n x => ‖coordOp hU hP (M n x) - coordOp hU hP G‖ₑ) (i j : m) :
    ConvergesInProbability P (fun n x => M n x i j) (G i j) := by
  refine h.of_le_const_mul ENNReal.one_ne_top (Eventually.of_forall fun n x => ?_)
  rw [one_mul, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (abs_entry_sub_le hU hP _ _ i j)

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
 
theorem tendsto_of_coordOp {M : ℕ → Matrix m m ℝ} {G : Matrix m m ℝ}
    (h : Tendsto (fun n => ‖coordOp hU hP (M n) - coordOp hU hP G‖ₑ) atTop (𝓝 0)) :
    Tendsto M atTop (𝓝 G) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h (fun _ => zero_le) fun n => ?_)
  rw [edist_dist, Real.dist_eq, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (abs_entry_sub_le hU hP _ _ i j)

end Ellipsoid

end CovarianceLoss.PersistentCoverage
