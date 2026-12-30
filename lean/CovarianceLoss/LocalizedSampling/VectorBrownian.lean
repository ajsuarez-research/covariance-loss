import BrownianMotion.Gaussian.BrownianMotion
import CovarianceLoss.LocalizedSampling.BergerLaw














namespace CovarianceLoss.LocalizedSampling

open MeasureTheory ProbabilityTheory Filter Function Set Matrix
open scoped Topology RealInnerProductSpace NNReal

variable {ι : Type*} [Fintype ι]

 
noncomputable def brownianLaw (ι : Type*) [Fintype ι] : Measure (ι → ℝ≥0 → ℝ) :=
  Measure.pi fun _ => gaussianLimit

noncomputable instance : IsProbabilityMeasure (brownianLaw ι) := by
  unfold brownianLaw
  infer_instance

theorem measurePreserving_brownianLaw (j : ι) :
    MeasurePreserving (fun ω : ι → ℝ≥0 → ℝ => ω j) (brownianLaw ι) gaussianLimit :=
  measurePreserving_eval (fun _ : ι => gaussianLimit) j

 
theorem integral_brownianLaw_eval (j : ι) {f : (ℝ≥0 → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ω, f (ω j) ∂brownianLaw ι = ∫ x, f x ∂gaussianLimit := by
  rw [← (measurePreserving_brownianLaw j).map_eq,
    integral_map (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable]

theorem memLp_brownian_eval (s : ℝ≥0) (j : ι) :
    MemLp (fun ω : ι → ℝ≥0 → ℝ => brownian s (ω j)) 2 (brownianLaw ι) :=
  ((isGaussianProcess_brownian.hasGaussianLaw_eval s).memLp_two).comp_measurePreserving
    (measurePreserving_brownianLaw j)

theorem integral_brownian_eval (s : ℝ≥0) (j : ι) :
    ∫ ω, brownian s (ω j) ∂brownianLaw ι = 0 := by
  rw [integral_brownianLaw_eval j (measurable_brownian s)]
  exact isBrownianReal_brownian.toIsPreBrownianReal.integral_eval s

 
theorem integral_brownian_mul [DecidableEq ι] (s t : ℝ≥0) (j k : ι) :
    ∫ ω, brownian s (ω j) * brownian t (ω k) ∂brownianLaw ι =
      if j = k then ((min s t : ℝ≥0) : ℝ) else 0 := by
  have hB := isBrownianReal_brownian.toIsPreBrownianReal
  split_ifs with h
  · subst h
    rw [integral_brownianLaw_eval j (f := fun x => brownian s x * brownian t x)
      ((measurable_brownian s).mul (measurable_brownian t))]
    have h1 := hB.covariance_eval s t
    rw [covariance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two, hB.integral_eval s, zero_mul,
      sub_zero] at h1
    simpa using h1
  · have hind : iIndepFun (fun (i : ι) (ω : ι → ℝ≥0 → ℝ) => ω i) (brownianLaw ι) :=
      iIndepFun_pi (X := fun _ : ι => id) fun _ => aemeasurable_id
    have h2 := (hind.indepFun h).comp (measurable_brownian s) (measurable_brownian t)
    have h3 := h2.integral_fun_mul_eq_mul_integral (memLp_brownian_eval s j).aestronglyMeasurable
      (memLp_brownian_eval t k).aestronglyMeasurable
    simp only [comp_def] at h3
    rw [h3, integral_brownian_eval, zero_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
noncomputable def vectorBrownian (v : ι → H) (s : ℝ) (ω : ι → ℝ≥0 → ℝ) : H :=
  ∑ j, brownian s.toNNReal (ω j) • v j

theorem continuous_vectorBrownian (v : ι → H) (ω : ι → ℝ≥0 → ℝ) :
    Continuous fun s => vectorBrownian v s ω :=
  continuous_finsetSum _ fun j _ =>
    ((continuous_brownian (ω j)).comp continuous_real_toNNReal).smul continuous_const

theorem stronglyMeasurable_vectorBrownian (v : ι → H) :
    StronglyMeasurable (uncurry (vectorBrownian v)) := by
  refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (continuous_vectorBrownian v) fun s => ?_
  refine Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
  exact (((measurable_brownian _).comp (measurable_pi_apply j)).stronglyMeasurable).smul_const _

theorem inner_vectorBrownian (v : ι → H) (s : ℝ) (ω : ι → ℝ≥0 → ℝ) (x : H) :
    ⟪x, vectorBrownian v s ω⟫ = ∑ j, ⟪x, v j⟫ * brownian s.toNNReal (ω j) := by
  simp only [vectorBrownian, inner_sum, real_inner_smul_right]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

 
theorem brownianMoments_vectorBrownian (v : ι → H) {Γ : H →L[ℝ] H}
    (hΓ : ∀ x y, ⟪x, Γ y⟫ = ∑ j, ⟪x, v j⟫ * ⟪y, v j⟫) :
    BrownianMoments (brownianLaw ι) Γ (vectorBrownian v) where
  measurable := stronglyMeasurable_vectorBrownian v
  memLp s _ x := by
    simp only [inner_vectorBrownian]
    exact memLp_finsetSum _ fun j _ => (memLp_brownian_eval _ j).const_mul _
  centred s _ x := by
    simp only [inner_vectorBrownian]
    rw [integral_finsetSum _ fun j _ =>
      ((memLp_brownian_eval _ j).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_brownian_eval, mul_zero]
  moment s hs t ht x y := by
    classical
    have e (ω : ι → ℝ≥0 → ℝ) : ⟪x, vectorBrownian v s ω⟫ * ⟪y, vectorBrownian v t ω⟫ =
        ∑ j, ∑ k, (⟪x, v j⟫ * ⟪y, v k⟫) *
          (brownian s.toNNReal (ω j) * brownian t.toNNReal (ω k)) := by
      rw [inner_vectorBrownian, inner_vectorBrownian, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hi (j k : ι) : Integrable (fun ω : ι → ℝ≥0 → ℝ => (⟪x, v j⟫ * ⟪y, v k⟫) *
        (brownian s.toNNReal (ω j) * brownian t.toNNReal (ω k))) (brownianLaw ι) :=
      ((memLp_brownian_eval _ j).integrable_mul (memLp_brownian_eval _ k)).const_mul _
    simp only [e]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k, hΓ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hi j k, Finset.sum_eq_single j]
    · rw [integral_const_mul, integral_brownian_mul, ite_eq_left rfl, NNReal.coe_min,
        Real.coe_toNNReal _ hs.1.le, Real.coe_toNNReal _ ht.1.le]
      ring
    · intro k _ hk
      rw [integral_const_mul, integral_brownian_mul, ite_eq_right (Ne.symm hk), mul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h

 
theorem isGaussianProcess_vectorBrownian [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (v : ι → H) :
    IsGaussianProcess (fun s : Ioc (0 : ℝ) 1 => vectorBrownian v s) (brownianLaw ι) where
  hasGaussianLaw I := by
    set X : ι → (ℝ≥0 → ℝ) → I → H := fun j x i => brownian (i.1 : ℝ).toNNReal x • v j with hX
    have h1 (j : ι) : HasGaussianLaw (X j) gaussianLimit :=
      ((isGaussianProcess_brownian.comp_right fun s : Ioc (0 : ℝ) 1 => (s : ℝ).toNNReal).comp_left
        fun _ => (ContinuousLinearMap.id ℝ ℝ).smulRight (v j)).hasGaussianLaw I
    have h2 (j : ι) : HasGaussianLaw (fun ω : ι → ℝ≥0 → ℝ => X j (ω j)) (brownianLaw ι) := by
      have h3 := (h1 j).isGaussian_map
      rw [← (measurePreserving_brownianLaw j).map_eq] at h3
      have hm : AEMeasurable (X j) ((brownianLaw ι).map fun ω => ω j) := by
        rw [(measurePreserving_brownianLaw j).map_eq]
        exact (h1 j).aemeasurable
      rw [AEMeasurable.map_map_of_aemeasurable hm (measurable_pi_apply j).aemeasurable] at h3
      exact h3.hasGaussianLaw (hm.comp_aemeasurable (measurable_pi_apply j).aemeasurable)
    have h4 : iIndepFun (fun (j : ι) (ω : ι → ℝ≥0 → ℝ) => X j (ω j)) (brownianLaw ι) :=
      iIndepFun_pi fun j => (h1 j).aemeasurable
    have h5 := iIndepFun.hasGaussianLaw_fun_sum h2 h4
    refine h5.congr (.of_forall fun ω => ?_)
    funext i
    simp only [hX, Finset.sum_apply]
    rfl



theorem exists_vectorBrownian {m : Type*} [Fintype m] [DecidableEq m] {Γ : Matrix m m ℝ}
    (hΓ : Γ.PosSemidef) :
    ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ m),
      BrownianMoments (brownianLaw (Fin k)) (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)
        (vectorBrownian v) ∧
      IsGaussianProcess (fun s : Ioc (0 : ℝ) 1 => vectorBrownian v s) (brownianLaw (Fin k)) ∧
      ∀ ω, Continuous fun s => vectorBrownian v s ω := by
  obtain ⟨k, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.1 hΓ
  refine ⟨k, fun j => WithLp.toLp 2 (v j), brownianMoments_vectorBrownian _ fun x y => ?_,
    isGaussianProcess_vectorBrownian _, continuous_vectorBrownian _⟩
  have h1 (z : EuclideanSpace ℝ m) (j : Fin k) :
      ⟪z, (WithLp.toLp 2 (v j) : EuclideanSpace ℝ m)⟫ = v j ⬝ᵥ z.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have h2 : ⟪x, toEuclideanCLM (n := m) (𝕜 := ℝ) Γ y⟫ = (Γ *ᵥ y.ofLp) ⬝ᵥ x.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  rw [h2, hv, sum_mulVec, sum_dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1, h1, star_trivial, vecMulVec_mulVec]
  simp [mul_comm]

end CovarianceLoss.LocalizedSampling
