import CovarianceLoss.LocalizedSampling.ShiftedIndex




















namespace CovarianceLoss.LocalizedSampling

open Finset Filter MeasureTheory ProbabilityTheory SpectralCollapse ExternalLimit
open scoped Topology RealInnerProductSpace

section Semigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A : H →L[ℝ] H} {ρ' : ℝ}

 
theorem norm_exp_neg_le (hA : ∀ x, ρ' * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {u : ℝ} (hu : 0 ≤ u) :
    ‖NormedSpace.exp (u • (-A))‖ ≤ Real.exp (-(ρ' * u)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun x => ?_
  set f : ℝ → H := fun t => NormedSpace.exp (t • (-A)) x with hf
  have hd (t : ℝ) : HasDerivAt f (-(A (f t))) t := by
    have h := (ContinuousLinearMap.apply ℝ H x).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (-A) t)
    exact h
  have hg (t : ℝ) : HasDerivAt (fun s => Real.exp (2 * ρ' * s) * ‖f s‖ ^ 2)
      (Real.exp (2 * ρ' * t) * (2 * (ρ' * ‖f t‖ ^ 2 - ⟪f t, A (f t)⟫))) t := by
    have h1 : HasDerivAt (fun s => Real.exp (2 * ρ' * s)) (Real.exp (2 * ρ' * t) * (2 * ρ')) t := by
      have h := ((hasDerivAt_id t).const_mul (2 * ρ')).exp
      rwa [mul_one] at h
    have h2 := h1.mul (hd t).norm_sq
    refine h2.congr_deriv ?_
    rw [inner_neg_right]
    ring
  have hanti : Antitone fun s => Real.exp (2 * ρ' * s) * ‖f s‖ ^ 2 :=
    antitone_of_deriv_nonpos (fun t => (hg t).differentiableAt) fun t => by
      rw [(hg t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hA (f t)])
  have hf0 : f 0 = x := by
    rw [hf]
    simp only [zero_smul, NormedSpace.exp_zero]
    rfl
  have h0 : Real.exp (2 * ρ' * u) * ‖f u‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := hanti hu
    simpa only [mul_zero, Real.exp_zero, one_mul, hf0] using h
  have h2 : Real.exp (-(ρ' * u)) ^ 2 * Real.exp (2 * ρ' * u) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    ring
  have h1 : ‖f u‖ ^ 2 ≤ (Real.exp (-(ρ' * u)) * ‖x‖) ^ 2 := by
    calc ‖f u‖ ^ 2 = Real.exp (-(ρ' * u)) ^ 2 * (Real.exp (2 * ρ' * u) * ‖f u‖ ^ 2) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ Real.exp (-(ρ' * u)) ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h0 (sq_nonneg _)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

 
theorem norm_exp_neg_lt (hA : ∀ x, ρ' * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {ρ : ℝ} (hρ : ρ < ρ') {u : ℝ}
    (hu : 0 < u) : ‖NormedSpace.exp (u • (-A))‖ < Real.exp (-(ρ * u)) :=
  (norm_exp_neg_le hA hu.le).trans_lt
    (Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_right hρ hu)))

end Semigroup

section Averages

 
theorem tendsto_average_floor {z : ℕ → ℝ} {l : ℝ} (hz : Tendsto z atTop (𝓝 l)) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range ⌊(n : ℝ) * t⌋₊, z i) atTop (𝓝 (t * l)) := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp only [mul_zero, Nat.floor_zero, range_zero, sum_empty, zero_mul]
    exact tendsto_const_nhds
  have h1 : Tendsto (fun n : ℕ => (⌊(n : ℝ) * t⌋₊ : ℝ) / n) atTop (𝓝 t) := by
    have h := (tendsto_nat_floor_mul_div_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, mul_comm t]
  have h2 : Tendsto (fun n : ℕ => ⌊(n : ℝ) * t⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const ht0)
  refine (h1.mul (hz.cesaro.comp h2)).congr fun n => ?_
  simp only [Function.comp_apply]
  rcases Nat.eq_zero_or_pos ⌊(n : ℝ) * t⌋₊ with h0 | h0
  · rw [h0, range_zero, sum_empty, mul_zero, mul_zero, mul_zero]
  · have h3 : (⌊(n : ℝ) * t⌋₊ : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    rw [← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ h3, one_div]

end Averages

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]



structure BergerModel (μ : Measure Ω) (β δ γ : ℝ) (U V T : ℕ → Ω → H) (D : ℕ → Ω → H →L[ℝ] H)
    (Γ : H →L[ℝ] H) : Prop where
  beta_nonneg : 0 ≤ β
  delta_nonneg : 0 ≤ δ
  gamma_pos : 0 < γ
  measurable_state : ∀ n, StronglyMeasurable (U n)
   
  recursion : ∀ n, 1 ≤ n → ∀ ω, U (n + 1) ω = U n ω - (n : ℝ)⁻¹ • D n ω (U n ω) +
    (n : ℝ) ^ (-(1 + β) / 2) • V n ω + (n : ℝ) ^ (-1 - β / 2) • T n ω
   
  rate : β < 2 * γ
   
  semigroup : ∀ u : ℝ, 0 < u → ‖NormedSpace.exp (u • (-Γ))‖ < Real.exp (-(γ * u))
   
  drift : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ) ^ δ * ‖D n ω - Γ‖) atTop (𝓝 0)




structure BergerArray [CompleteSpace H] (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (V : ℕ → Ω → H)
    (Q : H →L[ℝ] H) : Prop where
  measurable_innovation : ∀ i, 1 ≤ i → StronglyMeasurable[ℱ i] (V i)
  selfAdjoint : IsSelfAdjoint Q
  positive : ∀ x, x ≠ 0 → 0 < ⟪Q x, x⟫
   
  centred : ∀ n i : ℕ, μ[fun ω => (√n)⁻¹ • V (i + 1) ω | ℱ i] =ᵐ[μ] 0
   
  trace : TendstoInMeasure μ (fun (n : ℕ) ω =>
    ∑ i ∈ range n, (μ[fun ω => ‖(√n)⁻¹ • V (i + 1) ω‖ ^ 2 | ℱ i]) ω) atTop
      fun _ => LinearMap.trace ℝ H Q
   
  lindeberg : ∀ (x : H) (ε : ℝ), 0 < ε → TendstoInMeasure μ (fun (n : ℕ) ω =>
    ∑ i ∈ range n, (μ[{ω | ε ≤ |⟪(√n)⁻¹ • V (i + 1) ω, x⟫|}.indicator
      fun ω => ⟪(√n)⁻¹ • V (i + 1) ω, x⟫ ^ 2 | ℱ i]) ω) atTop fun _ => 0
   
  projection : ∀ (x : H) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → TendstoInMeasure μ (fun (n : ℕ) ω =>
    ∑ i ∈ range ⌊(n : ℝ) * t⌋₊, (μ[fun ω => ⟪(√n)⁻¹ • V (i + 1) ω, x⟫ ^ 2 | ℱ i]) ω) atTop
      fun _ => t * ⟪Q x, x⟫

namespace Scheme

variable {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {a : ℝ}



theorem bergerModel [CompleteSpace H] (S : Scheme μ ℱ H a) {A : H →L[ℝ] H} {ρ ρ' : ℝ}
    (hρ : 1 / 2 < ρ) (hρρ' : ρ < ρ') (hA : ∀ x, ρ' * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop (𝓝 A)) :
    BergerModel μ 1 0 ρ S.shiftedState S.shiftedNoise (fun _ _ => 0) S.shiftedDrift A where
  beta_nonneg := zero_le_one
  delta_nonneg := le_rfl
  gamma_pos := by linarith
  measurable_state n := (S.stronglyMeasurable_state (n - 1)).mono (ℱ.le _)
  recursion n hn ω := by
    have e1 : (-(1 + 1) / 2 : ℝ) = -1 := by norm_num
    rw [S.shifted_step hn ω, e1, Real.rpow_neg_one, smul_zero, add_zero]
  rate := by linarith
  semigroup u hu := norm_exp_neg_lt hA hρρ' hu
  drift := by
    filter_upwards [hlim] with ω hω
    simp only [Real.rpow_zero, one_mul]
    exact tendsto_iff_norm_sub_tendsto_zero.1 (S.tendsto_shiftedDrift hω)

variable {S : Scheme μ ℱ H a} {Γ : H →L[ℝ] H} (C : S.NoiseCovariance Γ)

 
theorem condExp_inner_scaled_sq (n i : ℕ) (x : H) :
    μ[fun ω => ⟪(√n)⁻¹ • S.shiftedNoise (i + 1) ω, x⟫ ^ 2 | ℱ i] =ᵐ[μ]
      fun ω => (n : ℝ)⁻¹ * ⟪x, C.shiftedCov (i + 1) ω x⟫ := by
  have e : (fun ω => ⟪(√n)⁻¹ • S.shiftedNoise (i + 1) ω, x⟫ ^ 2) =
      (n : ℝ)⁻¹ • fun ω => ⟪x, S.shiftedNoise (i + 1) ω⟫ ^ 2 := by
    funext ω
    rw [Pi.smul_apply, real_inner_smul_left, mul_pow, inv_pow, Real.sq_sqrt n.cast_nonneg,
      real_inner_comm, smul_eq_mul]
  have h1 : μ[(n : ℝ)⁻¹ • (fun ω => ⟪x, S.shiftedNoise (i + 1) ω⟫ ^ 2) | ℱ i] =ᵐ[μ]
      (n : ℝ)⁻¹ • μ[fun ω => ⟪x, S.shiftedNoise (i + 1) ω⟫ ^ 2 | ℱ i] := condExp_smul _ _ _
  have h2 : μ[fun ω => ⟪x, S.shiftedNoise (i + 1) ω⟫ ^ 2 | ℱ i] =ᵐ[μ]
      fun ω => ⟪x, C.shiftedCov (i + 1) ω x⟫ := condExp_inner_shiftedNoise C (i + 1) x
  rw [e]
  refine h1.trans ?_
  filter_upwards [h2] with ω hω
  rw [Pi.smul_apply, hω, smul_eq_mul]

 
theorem condExp_norm_scaled_sq [IsFiniteMeasure μ] [FiniteDimensional ℝ H] (ha : 0 ≤ a)
    (n i : ℕ) :
    μ[fun ω => ‖(√n)⁻¹ • S.shiftedNoise (i + 1) ω‖ ^ 2 | ℱ i] =ᵐ[μ]
      fun ω => (n : ℝ)⁻¹ * LinearMap.trace ℝ H (C.shiftedCov (i + 1) ω) := by
  set b := stdOrthonormalBasis ℝ H
  have e : (fun ω => ‖(√n)⁻¹ • S.shiftedNoise (i + 1) ω‖ ^ 2) =
      ∑ j, fun ω => ⟪(√n)⁻¹ • S.shiftedNoise (i + 1) ω, b j⟫ ^ 2 := by
    funext ω
    rw [Finset.sum_apply, b.sum_sq_inner_left]
  have hm : StronglyMeasurable fun ω => (√n)⁻¹ • S.shiftedNoise (i + 1) ω :=
    ((S.stronglyMeasurable_shiftedNoise (Nat.succ_pos i)).mono (ℱ.le _)).const_smul _
  have hi (j) : Integrable (fun ω => ⟪(√n)⁻¹ • S.shiftedNoise (i + 1) ω, b j⟫ ^ 2) μ := by
    refine .of_bound ((hm.inner stronglyMeasurable_const).pow 2).aestronglyMeasurable
      (((√n)⁻¹ * S.noiseBound) ^ 2) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_) 2
    rw [b.norm_eq_one, mul_one, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (S.norm_shiftedNoise_le ha _ ω) (by positivity)
  rw [e]
  refine (condExp_finsetSum (fun j _ => hi j) (ℱ i)).trans ?_
  have h1 : ∀ᵐ ω ∂μ, ∀ j, μ[fun ω => ⟪(√n)⁻¹ • S.shiftedNoise (i + 1) ω, b j⟫ ^ 2 | ℱ i] ω =
      (n : ℝ)⁻¹ * ⟪b j, C.shiftedCov (i + 1) ω (b j)⟫ :=
    ae_all_iff.2 fun j => condExp_inner_scaled_sq C n i (b j)
  filter_upwards [h1] with ω hω
  rw [Finset.sum_apply, LinearMap.trace_eq_sum_inner _ b, mul_sum]
  exact sum_congr rfl fun j _ => hω j

include C in



theorem bergerArray [IsProbabilityMeasure μ] [CompleteSpace H] [FiniteDimensional ℝ H] (ha : 0 ≤ a)
    (hsa : IsSelfAdjoint Γ) (hpos : ∀ x, x ≠ 0 → 0 < ⟪Γ x, x⟫) :
    BergerArray μ ℱ S.shiftedNoise Γ where
  measurable_innovation i hi := S.stronglyMeasurable_shiftedNoise hi
  selfAdjoint := hsa
  positive := hpos
  centred n i := by
    have h1 : μ[(√n)⁻¹ • S.shiftedNoise (i + 1) | ℱ i] =ᵐ[μ]
        (√n)⁻¹ • μ[S.shiftedNoise (i + 1) | ℱ i] := condExp_smul _ _ _
    have h2 : μ[S.shiftedNoise (i + 1) | ℱ i] =ᵐ[μ] 0 := S.condExp_shiftedNoise (i + 1)
    refine h1.trans ?_
    filter_upwards [h2] with ω hω
    rw [Pi.smul_apply, hω]
    exact smul_zero _
  trace := by
    refine tendstoInMeasure_of_tendsto_ae (fun n =>
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (stronglyMeasurable_condExp.mono (ℱ.le i)).aestronglyMeasurable)) ?_
    have h1 : ∀ᵐ ω ∂μ, ∀ n i : ℕ, μ[fun ω => ‖(√n)⁻¹ • S.shiftedNoise (i + 1) ω‖ ^ 2 | ℱ i] ω =
        (n : ℝ)⁻¹ * LinearMap.trace ℝ H (C.shiftedCov (i + 1) ω) :=
      ae_all_iff.2 fun n => ae_all_iff.2 fun i => condExp_norm_scaled_sq C ha n i
    filter_upwards [h1, C.tendsto_cov] with ω hω hcov
    set b := stdOrthonormalBasis ℝ H
    have h2 : Tendsto (fun j => LinearMap.trace ℝ H (C.shiftedCov j ω)) atTop
        (𝓝 (LinearMap.trace ℝ H Γ)) := by
      simp only [LinearMap.trace_eq_sum_inner _ b]
      refine tendsto_finsetSum _ fun j _ => tendsto_const_nhds.inner ?_
      exact ((ContinuousLinearMap.apply ℝ H (b j)).continuous.tendsto Γ).comp
        (C.tendsto_shiftedCov hcov)
    refine ((h2.comp (tendsto_add_atTop_nat 1)).cesaro).congr fun n => ?_
    simp only [hω, Function.comp_apply, mul_sum]
  lindeberg x ε hε := by
    refine tendstoInMeasure_of_tendsto_ae (fun n =>
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (stronglyMeasurable_condExp.mono (ℱ.le i)).aestronglyMeasurable)) (.of_forall fun ω => ?_)
    have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * (S.noiseBound * ‖x‖)) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const (S.noiseBound * ‖x‖)
      rwa [zero_mul] at h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1.eventually_lt_const hε] with n hn
    refine (sum_eq_zero fun i _ => ?_).symm
    have h2 : {ω | ε ≤ |⟪(√(n : ℝ))⁻¹ • S.shiftedNoise (i + 1) ω, x⟫|} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
      have h3 : |⟪(√(n : ℝ))⁻¹ • S.shiftedNoise (i + 1) ω, x⟫| ≤
          (√(n : ℝ))⁻¹ * (S.noiseBound * ‖x‖) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (S.norm_shiftedNoise_le ha _ ω) (norm_nonneg _)) (by positivity)
      exact lt_irrefl _ ((show ε ≤ _ from hω).trans_lt (h3.trans_lt hn))
    have h4 : (∅ : Set Ω).indicator (fun ω =>
        ⟪(√(n : ℝ))⁻¹ • S.shiftedNoise (i + 1) ω, x⟫ ^ 2) = 0 := Set.indicator_empty _
    rw [h2, h4, condExp_zero]
    rfl
  projection x t ht := by
    refine tendstoInMeasure_of_tendsto_ae (fun n =>
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (stronglyMeasurable_condExp.mono (ℱ.le i)).aestronglyMeasurable)) ?_
    have h1 : ∀ᵐ ω ∂μ, ∀ n i : ℕ,
        μ[fun ω => ⟪(√n)⁻¹ • S.shiftedNoise (i + 1) ω, x⟫ ^ 2 | ℱ i] ω =
          (n : ℝ)⁻¹ * ⟪x, C.shiftedCov (i + 1) ω x⟫ :=
      ae_all_iff.2 fun n => ae_all_iff.2 fun i => condExp_inner_scaled_sq C n i x
    filter_upwards [h1, C.tendsto_cov] with ω hω hcov
    have h2 : Tendsto (fun j => ⟪x, C.shiftedCov j ω x⟫) atTop (𝓝 ⟪x, Γ x⟫) :=
      tendsto_const_nhds.inner (((ContinuousLinearMap.apply ℝ H x).continuous.tendsto Γ).comp
        (C.tendsto_shiftedCov hcov))
    rw [real_inner_comm]
    refine (tendsto_average_floor (h2.comp (tendsto_add_atTop_nat 1)) ht.1).congr fun n => ?_
    simp only [hω, Function.comp_apply, mul_sum]

end Scheme

section Matrix

open Matrix

variable {m : Type*} [Fintype m] [DecidableEq m] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {a : ℝ} {S : Scheme μ ℱ (EuclideanSpace ℝ m) a} {A Γ : Matrix m m ℝ}





theorem Scheme.exists_bergerHypotheses
    (C : S.NoiseCovariance (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)) (ha : 0 ≤ a) {ρ ρ' : ℝ}
    (hρ : 1 / 2 < ρ) (hρρ' : ρ < ρ')
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), ρ' < z.re)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop
      (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) A))) (hΓ : Γ.PosDef) :
    ∃ (G : Matrix m m ℝ) (T T' : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (h : T' * T = 1),
      G.PosDef ∧ T * T' = 1 ∧ (∀ x, ‖T x‖ = gNorm G x.ofLp) ∧
      BergerModel μ 1 0 ρ (S.conj T T' h).shiftedState (S.conj T T' h).shiftedNoise
        (fun _ _ => 0) (S.conj T T' h).shiftedDrift
          (T * toEuclideanCLM (n := m) (𝕜 := ℝ) A * T') ∧
      BergerArray μ ℱ (S.conj T T' h).shiftedNoise
        (T * toEuclideanCLM (n := m) (𝕜 := ℝ) Γ * star T) := by
  obtain ⟨G, hG, hco⟩ := exists_lyapunov_norm hs
  obtain ⟨T, T', hTT', hT'T, hT, hin⟩ := exists_sqrt_coordinates hG
  have hsa : star (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ) = toEuclideanCLM (n := m) (𝕜 := ℝ) Γ := by
    have h := hΓ.isHermitian
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
    rw [← toEuclideanCLM_transpose, h]
  refine ⟨G, T, T', hT'T, hG, hTT', hT, ?_, Scheme.bergerArray (C.conj T T' hT'T) ha ?_ ?_⟩
  · exact (S.conj T T' hT'T).bergerModel hρ hρρ' (coercive_coordinates hco hTT' hin)
      (hlim.mono fun ω hω => (tendsto_const_nhds.mul hω).mul tendsto_const_nhds)
  · rw [IsSelfAdjoint, star_mul, star_mul, star_star, hsa, mul_assoc]
  · intro x hx
    have hne : star T x ≠ 0 := by
      intro h0
      refine hx ?_
      have h1 := apply_apply_of_mul_eq_one (star_mul_star_eq_one hTT') x
      rw [h0, map_zero] at h1
      exact h1.symm
    have h2 : ⟪(T * toEuclideanCLM (n := m) (𝕜 := ℝ) Γ * star T) x, x⟫ =
        ⟪star T x, toEuclideanCLM (n := m) (𝕜 := ℝ) Γ (star T x)⟫ := by
      rw [real_inner_comm, inner_star_apply]
      rfl
    rw [h2, inner_toEuclideanCLM]
    have h3 := hΓ.dotProduct_mulVec_pos (x := (star T x).ofLp) fun h0 => hne (by
      rw [← WithLp.toLp_ofLp 2 (star T x), h0, WithLp.toLp_zero])
    rwa [star_trivial] at h3

end Matrix

end CovarianceLoss.LocalizedSampling
