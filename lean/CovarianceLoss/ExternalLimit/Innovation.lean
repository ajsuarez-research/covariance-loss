import CovarianceLoss.ExternalLimit.SamplingLimit















namespace CovarianceLoss.ExternalLimit

open MeasureTheory Matrix CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
  CovarianceLoss.CovarianceOrder

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {m : Type*} [Fintype m] [DecidableEq m]
  {U : Matrix E m ℝ}



theorem integral_innovation [MeasurableSpace E] [MeasurableSingletonClass E]
    (S : PersistentSmoother E) (hP : U * Uᵀ = simplexProjector E) (p q : openSimplex E) :
    ∫ y, innovation U S p q y ∂(vecLaw (p : EuclideanSpace ℝ E)) = 0 := by
  simp_rw [← toEuclideanCLM_tangentGain_noise S p hP q]
  rw [ContinuousLinearMap.integral_comp_comm _ Integrable.of_finite,
    (tangentCoord U).integral_comp_comm Integrable.of_finite, integral_single_sub, map_zero,
    map_zero]

omit [DecidableEq m] in


theorem norm_innovation_le (S : PersistentSmoother E) (hP : U * Uᵀ = simplexProjector E)
    (p q : openSimplex E) (y : E) : ‖innovation U S p q y‖ ≤ 2 := by
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ E,
      v = EuclideanSpace.single y (1 : ℝ) - (p : EuclideanSpace ℝ E) := ⟨_, rfl⟩
  have hK := S.rowStochastic q
  have hsum : ∑ i, (WithLp.toLp 2 ((S.kernel q)ᵀ *ᵥ v.ofLp) : EuclideanSpace ℝ E) i = 0 := by
    rw [hv]
    exact (sum_transpose_mulVec_real hK _).trans (sum_single_sub_openSimplex y p)
  have h1 : l1 (EuclideanSpace.single y (1 : ℝ) : EuclideanSpace ℝ E) = 1 := by
    rw [l1_apply]
    simp [PiLp.single_apply, apply_ite abs]
  have h2 : l1 (p : EuclideanSpace ℝ E) = 1 := by
    rw [l1_apply, ← p.2.2]
    exact Finset.sum_congr rfl fun i _ => abs_of_pos (p.2.1 i)
  have h3 : l1 v ≤ 2 := by
    rw [hv]
    refine (map_sub_le_add l1 _ _).trans (le_of_eq ?_)
    rw [h1, h2]
    norm_num
  calc ‖innovation U S p q y‖
      = ‖(WithLp.toLp 2 ((S.kernel q)ᵀ *ᵥ v.ofLp) : EuclideanSpace ℝ E)‖ := by
        rw [innovation, ← hv, norm_tangentCoord hP hsum]
    _ ≤ l1 v := (norm_le_l1 _).trans (l1_transpose_mulVec_le hK v)
    _ ≤ 2 := h3

end CovarianceLoss.ExternalLimit
