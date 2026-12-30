import CovarianceLoss.ExternalLimit.KernelRecursion
import CovarianceLoss.LocalizedSampling.FortHypotheses
import CovarianceLoss.LocalizedSampling.HarmonicShift














































namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset Matrix CovarianceLoss.CovarianceOrder
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Steps

variable {γ : ℕ → ℝ} {α : ℝ}

 
theorem rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]




theorem tendsto_ratio_of_tendsto_sqrt_steps (hγpos : ∀ k, 0 < γ (k + 1))
    (hγ0 : Tendsto γ atTop (𝓝 0))
    (hα : Tendsto (fun n => (√(γ n) - √(γ (n + 1))) / γ (n + 1) ^ (3 / 2 : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun n => (γ n / γ (n + 1) - 1) / γ (n + 1)) atTop (𝓝 (2 * α)) := by
  have hγ1 : Tendsto (fun n => γ (n + 1)) atTop (𝓝 0) := hγ0.comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun n => 1 + (√(γ n) - √(γ (n + 1))) / γ (n + 1) ^ (3 / 2 : ℝ) *
      γ (n + 1)) atTop (𝓝 1) := by
    have h := (hα.mul hγ1).const_add 1
    rwa [mul_zero, add_zero] at h
  have h2 : Tendsto (fun n => (√(γ n) - √(γ (n + 1))) / γ (n + 1) ^ (3 / 2 : ℝ) *
      (1 + (√(γ n) - √(γ (n + 1))) / γ (n + 1) ^ (3 / 2 : ℝ) * γ (n + 1) + 1)) atTop
      (𝓝 (2 * α)) := by
    have h := hα.mul (h1.add_const 1)
    rwa [one_add_one_eq_two, mul_comm] at h
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hx := hγpos k
  have hy := hγpos (k + 1)
  obtain ⟨x, hx0, hxk⟩ : ∃ x : ℝ, 0 < x ∧ x ^ 2 = γ (k + 1) :=
    ⟨√(γ (k + 1)), Real.sqrt_pos.2 hx, Real.sq_sqrt hx.le⟩
  obtain ⟨y, hy0, hyk⟩ : ∃ y : ℝ, 0 < y ∧ y ^ 2 = γ (k + 1 + 1) :=
    ⟨√(γ (k + 1 + 1)), Real.sqrt_pos.2 hy, Real.sq_sqrt hy.le⟩
  have hsx : √(γ (k + 1)) = x := by rw [← hxk, Real.sqrt_sq hx0.le]
  have hsy : √(γ (k + 1 + 1)) = y := by rw [← hyk, Real.sqrt_sq hy0.le]
  rw [rpow_three_halves hy, hsx, hsy, ← hxk, ← hyk]
  field_simp
  ring



theorem nonneg_of_tendsto_sqrt_steps (hγpos : ∀ k, 0 < γ (k + 1))
    (hγ0 : Tendsto γ atTop (𝓝 0))
    (hα : Tendsto (fun n => (√(γ n) - √(γ (n + 1))) / γ (n + 1) ^ (3 / 2 : ℝ)) atTop (𝓝 α)) :
    0 ≤ α := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hα.eventually (gt_mem_nhds hneg))
  have h2 (n : ℕ) (hn : N ≤ n) : γ n < γ (n + 1) := by
    have hpos : 0 < γ (n + 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (hγpos n) _
    have h3 : √(γ n) - √(γ (n + 1)) < 0 := by
      by_contra h4
      exact absurd (hN n hn) (not_lt.2 (div_nonneg (not_lt.1 h4) hpos.le))
    exact (Real.sqrt_lt_sqrt_iff_of_pos (hγpos n)).1 (sub_neg.1 h3)
  have h3 (n : ℕ) (hn : N + 1 ≤ n) : γ (N + 1) ≤ γ n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (h2 n (by omega)).le
  have h4 : γ (N + 1) ≤ 0 := ge_of_tendsto hγ0 (eventually_atTop.2 ⟨N + 1, h3⟩)
  exact absurd (hγpos N) (not_lt.2 h4)

end Steps

section Spectrum

variable {m : Type*} [Fintype m] [DecidableEq m] {α : ℝ} {J : Matrix m m ℝ}

 
theorem map_smul_one_add (α : ℝ) (J : Matrix m m ℝ) :
    (α • (1 : Matrix m m ℝ) + J).map Complex.ofRealHom =
      algebraMap ℂ (Matrix m m ℂ) (α : ℂ) + J.map Complex.ofRealHom := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.algebraMap_matrix_apply]
  · simp [Matrix.algebraMap_matrix_apply, h]



theorem neg_spectrum_re_pos {B : Matrix m m ℝ}
    (hs : ∀ z ∈ spectrum ℂ (B.map Complex.ofRealHom), z.re < 0) :
    ∀ z ∈ spectrum ℂ ((-B).map Complex.ofRealHom), 0 < z.re := by
  intro z hz
  have e : (-B).map Complex.ofRealHom = -(B.map Complex.ofRealHom) := by
    ext i j
    simp
  rw [e, ← spectrum.neg_eq, Set.mem_neg] at hz
  have h := hs _ hz
  rw [Complex.neg_re] at h
  linarith




theorem exists_isGreatest_of_shift [Nonempty m]
    (hs : ∀ z ∈ spectrum ℂ ((α • (1 : Matrix m m ℝ) + J).map Complex.ofRealHom), z.re < 0) :
    ∃ L : ℝ, α < L ∧ IsGreatest (Complex.re '' spectrum ℂ (J.map Complex.ofRealHom)) (-L) := by
  have hne : (spectrum ℂ (J.map Complex.ofRealHom)).Nonempty :=
    spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (J.map Complex.ofRealHom)
  obtain ⟨z₀, hz₀, hmax⟩ := (Matrix.finite_spectrum (J.map Complex.ofRealHom)).exists_maximalFor
    Complex.re _ hne
  have hmax' (z : ℂ) (hz : z ∈ spectrum ℂ (J.map Complex.ofRealHom)) : z.re ≤ z₀.re := by
    rcases le_total z.re z₀.re with h | h
    · exact h
    · exact hmax hz h
  refine ⟨-z₀.re, ?_, ⟨z₀, hz₀, (neg_neg _).symm⟩, ?_⟩
  · have h := (spectrum.add_mem_add_iff (R := ℂ) (a := J.map Complex.ofRealHom) (r := z₀)
      (s := (α : ℂ))).mpr hz₀
    rw [← map_smul_one_add] at h
    have h2 := hs _ h
    rw [Complex.add_re, Complex.ofReal_re] at h2
    linarith
  · rintro _ ⟨z, hz, rfl⟩
    rw [neg_neg]
    exact hmax' z hz

end Spectrum

section Covariance

open scoped Matrix.Norms.Frobenius

variable {m : Type*} [Fintype m] [DecidableEq m] {α : ℝ} {J U X : Matrix m m ℝ}

 
noncomputable def limitCovariance (α : ℝ) (J U : Matrix m m ℝ) : Matrix m m ℝ :=
  ∫ s : ℝ in Set.Ioi (0 : ℝ), NormedSpace.exp (s • (α • (1 : Matrix m m ℝ) + J)) * U *
    NormedSpace.exp (s • (α • (1 : Matrix m m ℝ) + J)ᵀ)



theorem eq_limitCovariance_of_lyapunov
    (hs : ∀ z ∈ spectrum ℂ ((α • (1 : Matrix m m ℝ) + J).map Complex.ofRealHom), z.re < 0)
    (hX : (α • (1 : Matrix m m ℝ) + J) * X + X * (α • (1 : Matrix m m ℝ) + J)ᵀ + U = 0) :
    X = limitCovariance α J U := by
  have h1 : -(α • (1 : Matrix m m ℝ) + J) * X + X * (-(α • (1 : Matrix m m ℝ) + J))ᵀ = U := by
    rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, ← neg_add]
    exact neg_eq_of_add_eq_zero_right hX
  have h2 := stable_integral _ _ _ (neg_spectrum_re_pos hs) h1
  simp only [neg_neg, transpose_neg] at h2
  exact h2



theorem limitCovariance_lyapunov
    (hs : ∀ z ∈ spectrum ℂ ((α • (1 : Matrix m m ℝ) + J).map Complex.ofRealHom), z.re < 0) :
    (α • (1 : Matrix m m ℝ) + J) * limitCovariance α J U +
      limitCovariance α J U * (α • (1 : Matrix m m ℝ) + J)ᵀ + U = 0 := by
  obtain ⟨X, hX, -⟩ := stable_unique (-(α • (1 : Matrix m m ℝ) + J)) U (neg_spectrum_re_pos hs)
  have hX' : (α • (1 : Matrix m m ℝ) + J) * X + X * (α • (1 : Matrix m m ℝ) + J)ᵀ + U = 0 := by
    rw [← hX, transpose_neg, Matrix.neg_mul, Matrix.mul_neg]
    abel
  rw [← eq_limitCovariance_of_lyapunov hs hX']
  exact hX'



theorem limitCovariance_fort
    (hs : ∀ z ∈ spectrum ℂ ((α • (1 : Matrix m m ℝ) + J).map Complex.ofRealHom), z.re < 0) :
    limitCovariance α J U * Jᵀ + J * limitCovariance α J U + (2 * α) • limitCovariance α J U =
      -U := by
  have h := limitCovariance_lyapunov (U := U) hs
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, transpose_add, transpose_smul,
    transpose_one, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h
  rw [eq_neg_iff_add_eq_zero, ← h, two_mul, add_smul]
  abel

 
theorem limitCovariance_posSemidef
    (hs : ∀ z ∈ spectrum ℂ ((α • (1 : Matrix m m ℝ) + J).map Complex.ofRealHom), z.re < 0)
    (hU : U.PosSemidef) : (limitCovariance α J U).PosSemidef := by
  have h := limitCovariance_lyapunov (U := U) hs
  refine stable_pos (-(α • (1 : Matrix m m ℝ) + J)) _ U (neg_spectrum_re_pos hs) ?_ hU
  rw [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, ← neg_add]
  exact neg_eq_of_add_eq_zero_right h



theorem limitCovariance_harmonic {A Γ V : Matrix m m ℝ}
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = Γ) :
    limitCovariance (1 / 2) (-A) Γ = V :=
  (LocalizedSampling.covariance_of_harmonicShift hA hV).2.1.symm

end Covariance

section Theorem

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {m : Type*} [Fintype m] [DecidableEq m]
  [Nonempty m] {𝒳 : Type*} [MeasurableSpace 𝒳] {κ : Kernel (EuclideanSpace ℝ m) 𝒳}
  [IsMarkovKernel κ] {H : EuclideanSpace ℝ m × 𝒳 → EuclideanSpace ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {γ : ℕ → ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ m} {X : ℕ → Ω → 𝒳}
  {ϑ : EuclideanSpace ℝ m} {J : Matrix m m ℝ} {α τ : ℝ} {M : ℝ≥0}

 
theorem cond_eq_self_of_ae_mem {s : Set Ω} (hs : ∀ᵐ ω ∂μ, ω ∈ s) : cond μ s = μ := by
  have h2 : μ.restrict s = μ := Measure.restrict_eq_self_of_ae_mem hs
  have h3 : μ s = 1 := by rw [← Measure.restrict_apply_univ, h2, measure_univ]
  rw [ProbabilityTheory.cond, h3, h2, inv_one, one_smul]










theorem tendstoInDistribution_kernelRecursion
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (hθ : ∀ n, Measurable (θ n)) (hH : Measurable H)
    (hrec : ∀ n ω, θ (n + 1) ω = θ n ω + γ (n + 1) • H (θ n ω, X n ω))
    (hlaw : ∀ n, HasCondDistrib (X n) (fun ω (i : Fin (n + 1)) => θ i ω)
      (κ.comap (fun p => p (Fin.last n)) (measurable_pi_apply _)) μ)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hγsum : Tendsto (fun n => ∑ k ∈ range n, γ (k + 1)) atTop atTop)
    (hα : Tendsto (fun n => (√(γ n) - √(γ (n + 1))) / γ (n + 1) ^ (3 / 2 : ℝ)) atTop (𝓝 α))
    (hτ : 0 < τ) (hmom : ∀ᶠ x in 𝓝 ϑ, ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤ M)
    (h0 : meanField κ H ϑ = 0)
    (hJ : HasFDerivAt (meanField κ H) (toEuclideanCLM (n := m) (𝕜 := ℝ) J) ϑ)
    (hs : ∀ z ∈ spectrum ℂ ((α • (1 : Matrix m m ℝ) + J).map Complex.ofRealHom), z.re < 0)
    (hR : ContinuousAt (covField κ H) ϑ) (hpos : (covField κ H ϑ).PosDef) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√(γ n))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})
      (multivariateGaussian 0 (limitCovariance α J (covField κ H ϑ))) := by
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hmom
  obtain ⟨L, hαL, hgr⟩ := exists_isGreatest_of_shift hs
  have hα0 := nonneg_of_tendsto_sqrt_steps hγpos hγ0 hα
  have hF := weakFortConditions_kernelRecursion (N := Metric.closedBall ϑ ε) hθ hH hrec hlaw
    (fun n => (hγpos n).ne') Metric.isClosed_closedBall.measurableSet
    (Metric.closedBall_mem_nhds ϑ hε) hτ (fun x hx => hball hx) h0 hJ
    ⟨hα0.trans_lt hαL, hgr⟩ hR hpos
  exact tendstoInDistribution_of_weakFortConditions_of_ratio hF hγpos hγ0 hγsum
    (tendsto_ratio_of_tendsto_sqrt_steps hγpos hγ0 hα) (by linarith) (limitCovariance_fort hs)



theorem tendstoInDistribution_kernelRecursion_of_ae
    (hθ : ∀ n, Measurable (θ n)) (hH : Measurable H)
    (hrec : ∀ n ω, θ (n + 1) ω = θ n ω + γ (n + 1) • H (θ n ω, X n ω))
    (hlaw : ∀ n, HasCondDistrib (X n) (fun ω (i : Fin (n + 1)) => θ i ω)
      (κ.comap (fun p => p (Fin.last n)) (measurable_pi_apply _)) μ)
    (hγpos : ∀ k, 0 < γ (k + 1)) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hγsum : Tendsto (fun n => ∑ k ∈ range n, γ (k + 1)) atTop atTop)
    (hα : Tendsto (fun n => (√(γ n) - √(γ (n + 1))) / γ (n + 1) ^ (3 / 2 : ℝ)) atTop (𝓝 α))
    (hτ : 0 < τ) (hmom : ∀ᶠ x in 𝓝 ϑ, ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤ M)
    (h0 : meanField κ H ϑ = 0)
    (hJ : HasFDerivAt (meanField κ H) (toEuclideanCLM (n := m) (𝕜 := ℝ) J) ϑ)
    (hs : ∀ z ∈ spectrum ℂ ((α • (1 : Matrix m m ℝ) + J).map Complex.ofRealHom), z.re < 0)
    (hR : ContinuousAt (covField κ H) ϑ) (hpos : (covField κ H ϑ).PosDef)
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√(γ n))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => μ) (multivariateGaussian 0 (limitCovariance α J (covField κ H ϑ))) := by
  have hcond : cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)} = μ :=
    cond_eq_self_of_ae_mem hconv
  have hprob : IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) := by
    rw [hcond]
    infer_instance
  exact tendstoInDistribution_congr_measure hcond
    (tendstoInDistribution_kernelRecursion hθ hH hrec hlaw hγpos hγ0 hγsum hα hτ hmom h0 hJ hs
      hR hpos)






theorem tendstoInDistribution_kernelRecursion_harmonic {a : ℝ} {A V : Matrix m m ℝ}
    [IsProbabilityMeasure (cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})]
    (ha : 0 ≤ a) (hθ : ∀ n, Measurable (θ n)) (hH : Measurable H)
    (hrec : ∀ n ω, θ (n + 1) ω = θ n ω + (a + ((n + 1 : ℕ) : ℝ))⁻¹ • H (θ n ω, X n ω))
    (hlaw : ∀ n, HasCondDistrib (X n) (fun ω (i : Fin (n + 1)) => θ i ω)
      (κ.comap (fun p => p (Fin.last n)) (measurable_pi_apply _)) μ)
    (hτ : 0 < τ) (hmom : ∀ᶠ x in 𝓝 ϑ, ∫⁻ y, ‖H (x, y)‖ₑ ^ (2 + τ) ∂κ x ≤ M)
    (h0 : meanField κ H ϑ = 0)
    (hJ : HasFDerivAt (meanField κ H) (toEuclideanCLM (n := m) (𝕜 := ℝ) (-A)) ϑ)
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hR : ContinuousAt (covField κ H) ϑ) (hpos : (covField κ H ϑ).PosDef)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = covField κ H ϑ) :
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) => (√((a + (n : ℝ))⁻¹))⁻¹ • (θ n ω - ϑ)) atTop id
      (fun _ => cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)})
      (multivariateGaussian 0 V) := by
  have hpos' (k : ℕ) : 0 < (a + ((k + 1 : ℕ) : ℝ))⁻¹ := by positivity
  have hγ0 : Tendsto (fun n : ℕ => (a + (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have hsum : Tendsto (fun n => ∑ k ∈ range n, (a + ((k + 1 : ℕ) : ℝ))⁻¹) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k => (hpos' k).le).1
      (LocalizedSampling.not_summable_step ha)
  have h := tendstoInDistribution_kernelRecursion (γ := fun n : ℕ => (a + (n : ℝ))⁻¹) hθ hH hrec
    hlaw hpos' hγ0 hsum (LocalizedSampling.tendsto_harmonic_shift ha) hτ hmom h0 hJ
    (LocalizedSampling.covariance_of_harmonicShift hA hV).1 hR hpos
  rwa [limitCovariance_harmonic hA hV] at h

end Theorem

end CovarianceLoss.ExternalLimit
