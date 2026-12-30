import CovarianceLoss.FixedPartition.BinaryEndpoint
import CovarianceLoss.GaussianInterval.MatrixGainDivergence
import CovarianceLoss.GaussianInterval.PrefixMartingale





















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.AveragedLimit (MatrixGainRecursion secondMoment)
open CovarianceLoss.FixedPartition (signFeature fairCoin signFeature_sq abs_signFeature_le
  integral_signFeature)
open scoped Topology RealInnerProductSpace

 
def tiltedDrift (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-r, r - 1; 0, -1]

 
theorem tiltedDrift_mulVec_first (r : ℝ) : tiltedDrift r *ᵥ ![1, 0] = (-r) • ![1, 0] := by
  ext i
  fin_cases i <;> simp [tiltedDrift, mulVec, dotProduct, Fin.sum_univ_two]

 
theorem tiltedDrift_mulVec_ones (r : ℝ) : tiltedDrift r *ᵥ ![1, 1] = -![1, 1] := by
  ext i
  fin_cases i
  · simp [tiltedDrift, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [tiltedDrift, mulVec, dotProduct, Fin.sum_univ_two]

 
theorem eq_of_mem_spectrum_tiltedDrift {r : ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ ((tiltedDrift r).map Complex.ofRealHom)) : z = -(r : ℂ) ∨ z = -1 := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, det_fin_two] at hz
  have h1 : (z + r) * (z + 1) = 0 := by
    rw [← hz]
    simp [tiltedDrift, algebraMap_matrix_apply]
  rcases mul_eq_zero.1 h1 with h | h
  · exact Or.inl (eq_neg_of_add_eq_zero_left h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

 
noncomputable def signMean (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ range n, signFeature (ω i)

theorem signMean_zero (ω : ℕ → Bool) : signMean 0 ω = 0 := by simp [signMean]

theorem signMean_succ (n : ℕ) (ω : ℕ → Bool) :
    signMean (n + 1) ω =
      signMean n ω + ((n : ℝ) + 1)⁻¹ * (signFeature (ω n) - signMean n ω) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [signMean]
  · have h1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [signMean, signMean, sum_range_succ]
    push_cast
    field_simp
    ring

 
noncomputable def onesVector : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

theorem onesVector_apply (i : Fin 2) : onesVector i = 1 := by
  fin_cases i <;> rfl

theorem toEuclideanCLM_tiltedDrift (r : ℝ) :
    toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (tiltedDrift r) onesVector = -onesVector := by
  ext i
  have h1 := congrFun (ofLp_toEuclideanCLM (tiltedDrift r) onesVector) i
  rw [h1]
  exact congrFun (tiltedDrift_mulVec_ones r) i




theorem printedGainRecursion_signMean (r : ℝ) :
    PrintedGainRecursion (Measure.infinitePi fun _ : ℕ => fairCoin) (prefixFiltration Bool) 1
      (tiltedDrift r) 0 (fun n ω => signMean n ω • onesVector)
      fun n ω => signFeature (ω (n - 1)) • onesVector where
  measurable_start := by
    simp only [signMean_zero, zero_smul]
    exact stronglyMeasurable_const
  memLp_start := by
    simp only [signMean_zero, zero_smul]
    exact memLp_const _
  measurable_noise n := by
    have h1 : Measurable[prefixFiltration Bool (n + 1)] fun ω : ℕ → Bool => signFeature (ω n) :=
      (measurable_of_countable signFeature).comp
        (measurable_snd.comp (measurable_prefix_next n.lt_succ_self))
    exact h1.stronglyMeasurable.smul_const _
  memLp_noise n := by
    have h1 : Measurable fun ω : ℕ → Bool => signFeature (ω n) :=
      (measurable_of_countable signFeature).comp (measurable_pi_apply n)
    refine MemLp.of_bound (h1.stronglyMeasurable.smul_const _).aestronglyMeasurable ‖onesVector‖
      (.of_forall fun ω => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_signFeature_le _)
  centred n := by
    have h1 := condExp_prefix_next fairCoin (n := n)
      (g := fun (_ : Fin n → Bool) (y : Bool) => signFeature y • onesVector) (C := ‖onesVector‖)
      (((measurable_of_countable signFeature).comp
        measurable_snd).stronglyMeasurable.smul_const _) fun _ y => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_signFeature_le _)
    refine h1.trans (.of_forall fun ω => ?_)
    change ∫ y, signFeature y • onesVector ∂fairCoin = 0
    rw [integral_smul_const, integral_signFeature, zero_smul]
  step n ω := by
    have h1 : toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (tiltedDrift r) (signMean n ω • onesVector) =
        -(signMean n ω • onesVector) := by
      rw [map_smul, toEuclideanCLM_tiltedDrift, smul_neg]
    have h2 (y : EuclideanSpace ℝ (Fin 2)) : toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) 1 y = y := by
      rw [map_one]
      rfl
    change signMean (n + 1) ω • onesVector = _
    rw [h2, h1, Nat.add_sub_cancel, sub_zero, signMean_succ]
    module

 
theorem secondMoment_smul_onesVector {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    (f : Ω → ℝ) : secondMoment μ (fun ω => f ω • onesVector) =
      (∫ ω, f ω ^ 2 ∂μ) • !![1, 1; 1, 1] := by
  have h1 (ω : Ω) (i : Fin 2) : (f ω • onesVector) i = f ω := by
    rw [PiLp.smul_apply, onesVector_apply, smul_eq_mul, mul_one]
  ext i j
  have h2 : secondMoment μ (fun ω => f ω • onesVector) i j = ∫ ω, f ω ^ 2 ∂μ := by
    change ∫ ω, (f ω • onesVector) i * (f ω • onesVector) j ∂μ = _
    simp only [h1, sq]
  rw [h2]
  fin_cases i <;> fin_cases j <;> simp

theorem secondMoment_sign_noise (n : ℕ) :
    secondMoment (Measure.infinitePi fun _ : ℕ => fairCoin)
      (fun ω : ℕ → Bool => signFeature (ω n) • onesVector) = !![1, 1; 1, 1] := by
  rw [secondMoment_smul_onesVector]
  simp [signFeature_sq]

 
theorem mul_integral_signMean_sq {n : ℕ} (hn : 1 ≤ n) :
    n * ∫ ω, signMean n ω ^ 2 ∂(Measure.infinitePi fun _ : ℕ => fairCoin) = 1 := by
  have h0 : toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (tiltedDrift 1) 0 = 0 := map_zero _
  have h := (printedGainRecursion_signMean 1).error h0
  simp only [sub_zero] at h
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ, p = fun n =>
    ∫ ω, signMean n ω ^ 2 ∂(Measure.infinitePi fun _ : ℕ => fairCoin) := ⟨_, rfl⟩
  have h1 (k : ℕ) : p (k + 1) = (1 - ((k : ℝ) + 1)⁻¹) ^ 2 * p k + (((k : ℝ) + 1)⁻¹) ^ 2 := by
    have h2 := congrFun (congrFun (h.secondMoment_succ k) 1) 1
    simp only [Nat.add_sub_cancel, secondMoment_smul_onesVector, signFeature_sq] at h2
    simp [tiltedDrift, Matrix.mul_apply, Fin.sum_univ_two] at h2
    rw [← inv_pow] at h2
    rw [hp]
    refine h2.trans ?_
    ring
  have h3 (k : ℕ) : ((k + 1 : ℕ) : ℝ) * p (k + 1) = 1 := by
    induction k with
    | zero => rw [h1, hp]; simp
    | succ k ih =>
      have h4 : p (k + 1) = ((k + 1 : ℕ) : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right ih
      rw [h1, h4]
      have h5 : (0 : ℝ) < k + 1 := by positivity
      push_cast
      field_simp
      ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h6 := h3 k
  rwa [hp] at h6





theorem exists_right_eigenvector_const_secondMoment {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    ∃ (μ : Measure (ℕ → Bool)) (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (G A Γ : Matrix (Fin 2) (Fin 2) ℝ) (θ Δ : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2))
      (v : Fin 2 → ℝ) (lam : ℝ),
      IsProbabilityMeasure μ ∧ PrintedGainRecursion μ 𝒢 G A 0 θ Δ ∧
        (∀ n, secondMoment μ (Δ (n + 1)) = Γ) ∧
        (∀ z ∈ spectrum ℂ ((G * A).map Complex.ofRealHom), z.re < 0) ∧
        v ≠ 0 ∧ (G * A) *ᵥ v = lam • v ∧ -(1 / 2) ≤ lam ∧ 0 < v ⬝ᵥ (G * Γ * Gᵀ) *ᵥ v ∧
          ∀ n : ℕ, 1 ≤ n → n * ∫ ω, (v ⬝ᵥ (θ n ω).ofLp) ^ 2 ∂μ = 1 := by
  refine ⟨_, _, 1, tiltedDrift r, !![1, 1; 1, 1], _, _, ![1, 0], -r, inferInstance,
    printedGainRecursion_signMean r, fun n => ?_, fun z hz => ?_, ?_, ?_, by linarith, ?_,
    fun n hn => ?_⟩
  · exact secondMoment_sign_noise n
  · rw [Matrix.one_mul] at hz
    rcases eq_of_mem_spectrum_tiltedDrift hz with h | h <;> rw [h]
    · simpa using hr0
    · simp
  · intro h
    simpa using congrFun h 0
  · rw [Matrix.one_mul]
    exact tiltedDrift_mulVec_first r
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · refine Eq.trans ?_ (mul_integral_signMean_sq hn)
    congr 1
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp [dotProduct, Fin.sum_univ_two, onesVector]

end CovarianceLoss.GaussianInterval
