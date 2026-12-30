import CovarianceLoss.SimplexTangent
import CovarianceLoss.SpectralCollapse.Collapse











namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
open CovarianceLoss.CovarianceOrder
open scoped Topology

universe u

 
theorem mem_spectrum_iff_exists_mulVec {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    {lam : ℂ} : lam ∈ spectrum ℂ A ↔ ∃ w : m → ℂ, w ≠ 0 ∧ A *ᵥ w = lam • w := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

section Coordinates

variable {E m : Type*} [Fintype E] [DecidableEq E] [Fintype m] [DecidableEq m] {K : Matrix E E ℝ}
  {U : Matrix E m ℝ} {lam : ℂ}

 
theorem map_simplexProjector_mulVec {v : E → ℂ} (hv : ∑ i, v i = 0) :
    (simplexProjector E).map ((↑) : ℝ → ℂ) *ᵥ v = v := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, simplexProjector, Matrix.sub_apply,
    Matrix.smul_apply, vecMulVec_apply, simplexOnes, smul_eq_mul, mul_one, Complex.ofReal_sub,
    sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hv, mul_zero, sub_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

 
theorem sum_transpose_mulVec (hK : K ∈ rowStochastic ℝ E) (v : E → ℂ) :
    ∑ j, ((K.map ((↑) : ℝ → ℂ))ᵀ *ᵥ v) j = ∑ i, v i := by
  simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∑ j, (K i j : ℂ) = 1 := by exact_mod_cast sum_row_of_mem_rowStochastic hK i
  rw [← Finset.sum_mul, h, one_mul]

 
theorem isTangentEigenvalue_iff_mem_spectrum (hK : K ∈ rowStochastic ℝ E) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E) :
    IsTangentEigenvalue K lam ↔ lam ∈ spectrum ℂ ((tangentGain K U).map Complex.ofRealHom) := by
  set K' := K.map ((↑) : ℝ → ℂ) with hK'
  set U' := U.map ((↑) : ℝ → ℂ) with hU'
  have hgain : (tangentGain K U).map Complex.ofRealHom = U'ᵀ * K'ᵀ * U' := by
    rw [tangentGain, Matrix.map_mul, Matrix.map_mul]
    rfl
  have hUU : U'ᵀ * U' = 1 := by
    have h := congrArg (fun M : Matrix m m ℝ => M.map Complex.ofRealHom) hU
    simp only [Matrix.map_mul] at h
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  have hUP : U' * U'ᵀ = (simplexProjector E).map ((↑) : ℝ → ℂ) := by
    have h := congrArg (fun M : Matrix E E ℝ => M.map Complex.ofRealHom) hP
    simp only [Matrix.map_mul] at h
    exact h
  rw [mem_spectrum_iff_exists_mulVec, hgain]
  constructor
  · rintro ⟨v, hv, hsum, hKv⟩
    have hback : U' *ᵥ (U'ᵀ *ᵥ v) = v := by
      rw [mulVec_mulVec, hUP, map_simplexProjector_mulVec hsum]
    refine ⟨U'ᵀ *ᵥ v, fun h => hv ?_, ?_⟩
    · rw [← hback, h, mulVec_zero]
    · rw [← mulVec_mulVec, hback, ← mulVec_mulVec, hKv, mulVec_smul]
  · rintro ⟨w, hw, hAw⟩
    have hback : U'ᵀ *ᵥ (U' *ᵥ w) = w := by rw [mulVec_mulVec, hUU, one_mulVec]
    have hsum : ∑ i, (U' *ᵥ w) i = 0 := by
      have : Nonempty E := by
        by_contra hcon
        rw [not_nonempty_iff] at hcon
        refine hw ?_
        rw [← hback]
        funext i
        simp [mulVec, dotProduct]
      have h1 := tangent_transpose_mul_ones hU hP
      have h2 (j : m) : ∑ i, (U i j : ℂ) = 0 := by
        have h := congrFun h1 j
        simp only [mulVec, dotProduct, transpose_apply, simplexOnes, mul_one, Pi.zero_apply] at h
        exact_mod_cast h
      simp only [mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul]
      simp only [hU', Matrix.map_apply, h2, zero_mul]
    refine ⟨U' *ᵥ w, fun h => hw ?_, hsum, ?_⟩
    · rw [← hback, h, mulVec_zero]
    · have h1 : ∑ i, (K'ᵀ *ᵥ (U' *ᵥ w)) i = 0 := by rw [sum_transpose_mulVec hK, hsum]
      have h2 := map_simplexProjector_mulVec h1
      have h3 : (U' * U'ᵀ) *ᵥ (K'ᵀ *ᵥ (U' *ᵥ w)) = U' *ᵥ ((U'ᵀ * K'ᵀ * U') *ᵥ w) := by
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [← h2, ← hUP, h3, hAw, mulVec_smul]

end Coordinates

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {m : Type*} [Fintype m] [DecidableEq m] {a : ℝ}




theorem spectral_threshold_collapse_of_mem_spectrum (S : PersistentSmoother E) (ha : 0 < a)
    (q₀ p : openSimplex E) (hcont : ContinuousAt S.kernel p) {U : Matrix E m ℝ} (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom)) (h0 : lam ≠ 0)
    (hre : lam.re ≤ 1 / 2) :
    (∀ r : ℝ, Tendsto
      (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | √n * ‖(S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p‖ ≤ r})
      atTop (𝓝 0)) ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, Tendsto
      (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | (p : EuclideanSpace ℝ E) ∈ (S.rule ha q₀).credibleBall
          (fun x => EuclideanSpace.single x (1 : ℝ)) α n (samplePrefix n ω)})
      atTop (𝓝 0) :=
  spectral_threshold_collapse S ha q₀ p hcont
    ((isTangentEigenvalue_iff_mem_spectrum (S.rowStochastic p) hU hP).2 hlam) h0 hre

end CovarianceLoss.SpectralCollapse
