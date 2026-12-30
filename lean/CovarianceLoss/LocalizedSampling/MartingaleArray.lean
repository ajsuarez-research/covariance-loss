import CovarianceLoss.GaussianInterval.MomentConvergence
import CovarianceLoss.LocalizedSampling.CovarianceSum
import CovarianceLoss.LocalizedSampling.Perturbation

















namespace CovarianceLoss.LocalizedSampling

open Finset Filter MeasureTheory ProbabilityTheory SpectralCollapse GaussianInterval
open scoped Topology RealInnerProductSpace NNReal

namespace Scheme

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a : ℝ}




structure NoiseCovariance (S : Scheme μ ℱ H a) (Γ : H →L[ℝ] H) where
  cov : ℕ → Ω → H →L[ℝ] H
  covBound : ℝ
  adapted_cov : ∀ k, StronglyMeasurable[ℱ k] (cov k)
  norm_cov_le : ∀ k ω, ‖cov k ω‖ ≤ covBound
  moment : ∀ k w, μ[fun ω => ⟪w, S.noise k ω⟫ ^ 2 | ℱ k] =ᵐ[μ] fun ω => ⟪w, cov k ω w⟫
  tendsto_cov : ∀ᵐ ω ∂μ, Tendsto (fun k => cov k ω) atTop (𝓝 Γ)

 
def NoiseCovariance.stopped {S : Scheme μ ℱ H a} {Γ : H →L[ℝ] H} (C : S.NoiseCovariance Γ)
    (A : H →L[ℝ] H) (ε : ℝ) (N : ℕ) : (S.stopped A ε N).NoiseCovariance Γ where
  cov := C.cov
  covBound := C.covBound
  adapted_cov := C.adapted_cov
  norm_cov_le := C.norm_cov_le
  moment := C.moment
  tendsto_cov := C.tendsto_cov

variable {S : Scheme μ ℱ H a} {Γ : H →L[ℝ] H} (C : S.NoiseCovariance Γ)

include C in
 
theorem NoiseCovariance.nonneg [IsProbabilityMeasure μ] (w : H) : 0 ≤ ⟪w, Γ w⟫ := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ ⟪w, C.cov k ω w⟫ := by
    refine ae_all_iff.2 fun k => ?_
    have h2 : 0 ≤ᵐ[μ] μ[fun ω => ⟪w, S.noise k ω⟫ ^ 2 | ℱ k] :=
      condExp_nonneg (.of_forall fun ω => sq_nonneg _)
    filter_upwards [h2, C.moment k w] with ω h3 h4
    rwa [h4] at h3
  obtain ⟨ω, h3, h4⟩ := (h1.and C.tendsto_cov).exists
  have h5 : Tendsto (fun k => ⟪w, C.cov k ω w⟫) atTop (𝓝 ⟪w, Γ w⟫) :=
    tendsto_const_nhds.inner (((ContinuousLinearMap.apply ℝ H w).continuous.tendsto Γ).comp h4)
  exact ge_of_tendsto' h5 h3

theorem NoiseCovariance.covBound_nonneg [IsProbabilityMeasure μ] : 0 ≤ C.covBound := by
  obtain ⟨ω⟩ : Nonempty Ω := μ.nonempty_of_neZero
  exact (norm_nonneg _).trans (C.norm_cov_le 0 ω)

variable [CompleteSpace H] (S) (A : H →L[ℝ] H) (u : H) (N n : ℕ)

 
noncomputable def rowVec (a : ℝ) (A : H →L[ℝ] H) (u : H) (N n k : ℕ) : H :=
  if N ≤ k then (√n * (a + k + 1)⁻¹) • star (stepProd A a (k + 1) n) u else 0

 
noncomputable def rowSum (k : ℕ) (ω : Ω) : ℝ :=
  √n * ⟪u, ∑ i ∈ Ico N k, stepProd A a (i + 1) n ((a + i + 1)⁻¹ • S.noise i ω)⟫

theorem rowSum_sub (k : ℕ) (ω : Ω) :
    S.rowSum A u N n (k + 1) ω - S.rowSum A u N n k ω = ⟪rowVec a A u N n k, S.noise k ω⟫ := by
  unfold rowSum rowVec
  split_ifs with h
  · rw [sum_Ico_succ_top h, inner_add_right, mul_add, add_sub_cancel_left, map_smul,
      real_inner_smul_right, real_inner_smul_left, ExternalLimit.inner_star_apply]
    ring
  · rw [Ico_eq_empty_of_le (by omega : k + 1 ≤ N), Ico_eq_empty_of_le (by omega : k ≤ N),
      sub_self, inner_zero_left]

theorem inner_rowVec (G : H →L[ℝ] H) (k : ℕ) : ⟪rowVec a A u N n k, G (rowVec a A u N n k)⟫ =
    if N ≤ k then covarianceTerm A G a u n k else 0 := by
  unfold rowVec
  split_ifs with h
  · rw [map_smul, real_inner_smul_left, real_inner_smul_right, covarianceTerm, sandwichForm,
      ← mul_assoc, ← sq, mul_pow, Real.sq_sqrt n.cast_nonneg, mul_assoc]
  · rw [inner_zero_left]

theorem sum_inner_rowVec (G : ℕ → H →L[ℝ] H) :
    ∑ k ∈ range n, ⟪rowVec a A u N n k, G k (rowVec a A u N n k)⟫ =
      ∑ k ∈ Ico N n, covarianceTerm A (G k) a u n k := by
  simp only [inner_rowVec]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, mem_range, mem_Ico]
  omega

variable {ρ : ℝ} {A N n}

 
theorem norm_rowVec_le (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) {k : ℕ} (hkn : k < n) :
    ‖rowVec a A u N n k‖ ≤
      (a + 2) ^ ρ * ‖u‖ * ((n : ℝ) ^ (-(ρ - 1 / 2)) * (N : ℝ) ^ (ρ - 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hkn
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold rowVec
  split_ifs with h
  · have h1 : ‖star (stepProd A a (k + 1) n) u‖ ≤ ‖stepProd A a (k + 1) n‖ * ‖u‖ := by
      have h2 := (star (stepProd A a (k + 1) n)).le_opNorm u
      rwa [ExternalLimit.norm_star_eq] at h2
    have h2 := inv_mul_norm_stepProd_le (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := H)) ha hρ hρ1
      hN hc h hkn
    have hs : 0 ≤ (a + k + 1)⁻¹ := by positivity
    have h3 : (k : ℝ) ^ (ρ - 1) ≤ (N : ℝ) ^ (ρ - 1) :=
      Real.rpow_le_rpow_of_nonpos hN0 (by exact_mod_cast h) (by linarith)
    have h4 : √(n : ℝ) * (n : ℝ) ^ (-ρ) = (n : ℝ) ^ (-(ρ - 1 / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
      congr 1
      ring
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs)]
    calc √(n : ℝ) * (a + k + 1)⁻¹ * ‖star (stepProd A a (k + 1) n) u‖
        ≤ √(n : ℝ) * (a + k + 1)⁻¹ * (‖stepProd A a (k + 1) n‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.sqrt_nonneg _) hs)
      _ = √(n : ℝ) * ‖u‖ * ((a + k + 1)⁻¹ * ‖stepProd A a (k + 1) n‖) := by ring
      _ ≤ √(n : ℝ) * ‖u‖ * ((a + 2) ^ ρ * ((n : ℝ) ^ (-ρ) * (N : ℝ) ^ (ρ - 1))) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
          gcongr
      _ = (a + 2) ^ ρ * ‖u‖ * ((√(n : ℝ) * (n : ℝ) ^ (-ρ)) * (N : ℝ) ^ (ρ - 1)) := by ring
      _ = _ := by rw [h4]
  · rw [norm_zero]
    positivity

 
noncomputable def rowBound (ρ : ℝ) (u : H) (N n : ℕ) : ℝ :=
  (a + 2) ^ ρ * ‖u‖ * ((n : ℝ) ^ (-(ρ - 1 / 2)) * (N : ℝ) ^ (ρ - 1)) * S.noiseBound

variable [IsProbabilityMeasure μ]

omit [CompleteSpace H] in
theorem noiseBound_nonneg : 0 ≤ S.noiseBound := by
  obtain ⟨ω⟩ : Nonempty Ω := μ.nonempty_of_neZero
  exact (norm_nonneg _).trans (S.norm_noise_le 0 ω)

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem tendsto_rowBound (hρ : 1 / 2 < ρ) (u : H) (N : ℕ) :
    Tendsto (S.rowBound ρ u N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(ρ - 1 / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h :=
    ((h1.mul_const ((N : ℝ) ^ (ρ - 1))).const_mul ((a + 2) ^ ρ * ‖u‖)).mul_const S.noiseBound
  rw [zero_mul, mul_zero, zero_mul] at h
  exact h

variable (n) in
 
theorem martingaleRow (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) :
    MartingaleRow μ ℱ (S.rowSum A u N n)
      (fun k ω => ⟪rowVec a A u N n k, C.cov k ω (rowVec a A u N n k)⟫) (S.rowBound ρ u N n) n where
  start := .of_forall fun ω => by
    rw [rowSum, Ico_eq_empty_of_le (Nat.zero_le N), sum_empty, inner_zero_right, mul_zero]
  adapted k _ := by
    have h : StronglyMeasurable[ℱ k] fun ω =>
        ∑ i ∈ Ico N k, stepProd A a (i + 1) n ((a + i + 1)⁻¹ • S.noise i ω) := by
      refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
      exact (stepProd A a (i + 1) n).continuous.comp_stronglyMeasurable
        (((S.adapted_noise i).mono (ℱ.mono (mem_Ico.1 hi).2)).const_smul _)
    exact (stronglyMeasurable_const.inner h).const_mul _
  adapted_variance k _ := by
    have h : StronglyMeasurable[ℱ k] fun ω => C.cov k ω (rowVec a A u N n k) :=
      (ContinuousLinearMap.apply ℝ H (rowVec a A u N n k)).continuous.comp_stronglyMeasurable
        (C.adapted_cov k)
    exact stronglyMeasurable_const.inner h
  bound k hk := .of_forall fun ω => by
    rw [S.rowSum_sub]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_rowVec_le u ha hρ hρ1 hN hc hk)
      (S.norm_noise_le k ω) (norm_nonneg _) (by positivity))
  centred k _ := by
    simp only [S.rowSum_sub]
    have hi : Integrable (S.noise k) μ := (S.memLp_noise k 1).integrable le_rfl
    have h : μ[fun ω => ⟪rowVec a A u N n k, S.noise k ω⟫ | ℱ k] =ᵐ[μ]
        fun ω => ⟪rowVec a A u N n k, μ[S.noise k | ℱ k] ω⟫ :=
      condExp_stronglyMeasurable_bilin_of_bound (innerSL ℝ) (ℱ.le k)
        (stronglyMeasurable_const (b := rowVec a A u N n k)) hi ‖rowVec a A u N n k‖
        (.of_forall fun _ => le_rfl)
    filter_upwards [h, S.centred k] with ω h1 h2
    rw [h1, h2]
    simp
  variance k _ := by
    simp only [S.rowSum_sub]
    exact C.moment k _

omit [IsProbabilityMeasure μ] in
 
theorem abs_sum_covarianceTerm_le (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) {G : ℕ → H →L[ℝ] H} {g : ℝ}
    (hG : ∀ k, ‖G k‖ ≤ g) (n : ℕ) :
    |∑ k ∈ Ico N n, covarianceTerm A (G k) a u n k| ≤
      ((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2 * g * (2 / (2 * ρ - 1)) := by
  have hs : 0 < 2 * ρ - 1 := by linarith
  have hg : 0 ≤ g := (norm_nonneg _).trans (hG 0)
  have h1 : (n : ℝ) ^ (-(2 * ρ - 1)) * (n : ℝ) ^ (2 * ρ - 1) ≤ 1 := by
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [Nat.cast_zero, Real.zero_rpow hs.ne', mul_zero]
      exact zero_le_one
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero]
  calc |∑ k ∈ Ico N n, covarianceTerm A (G k) a u n k|
      ≤ ∑ k ∈ Ico N n, |covarianceTerm A (G k) a u n k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Ico N n, ((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2 *
          ((n : ℝ) ^ (-(2 * ρ - 1)) * ((k : ℝ) ^ (2 * ρ - 1 - 1) * g)) := by
        refine sum_le_sum fun k hk => (abs_covarianceTerm_le ha (by linarith) hρ1 hN hc (G k) u
          (mem_Ico.1 hk).1 (mem_Ico.1 hk).2).trans ?_
        gcongr
        exact hG k
    _ = ((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2 * g * ((n : ℝ) ^ (-(2 * ρ - 1)) *
          ∑ k ∈ Ico N n, (k : ℝ) ^ (2 * ρ - 1 - 1)) := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun k _ => by ring
    _ ≤ ((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2 * g * ((n : ℝ) ^ (-(2 * ρ - 1)) *
          (2 / (2 * ρ - 1) * (n : ℝ) ^ (2 * ρ - 1))) := by
        gcongr
        exact sum_rpow_le hs (by linarith) hN n
    _ = ((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2 * g * (2 / (2 * ρ - 1)) *
          ((n : ℝ) ^ (-(2 * ρ - 1)) * (n : ℝ) ^ (2 * ρ - 1)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h1

omit [IsProbabilityMeasure μ] in
 
theorem abs_replacement_le (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) (G : ℕ → H →L[ℝ] H)
    (Γ : H →L[ℝ] H) (n : ℕ) :
    |∑ k ∈ Ico N n, covarianceTerm A (G k) a u n k - ∑ k ∈ Ico N n, covarianceTerm A Γ a u n k| ≤
      ((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2 *
        ((n : ℝ) ^ (-(2 * ρ - 1)) * ∑ k ∈ Ico N n, (k : ℝ) ^ (2 * ρ - 1 - 1) * ‖G k - Γ‖) := by
  have e (k : ℕ) : covarianceTerm A (G k) a u n k - covarianceTerm A Γ a u n k =
      covarianceTerm A (G k - Γ) a u n k := by
    rw [covarianceTerm, covarianceTerm, covarianceTerm, ← mul_sub, ← mul_sub, sandwichForm_sub]
  rw [← sum_sub_distrib]
  simp only [e]
  rw [mul_sum, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk =>
    abs_covarianceTerm_le ha hρ hρ1 hN hc (G k - Γ) u (mem_Ico.1 hk).1 (mem_Ico.1 hk).2)

 
noncomputable def limitVariance (A Γ : H →L[ℝ] H) (u : H) : ℝ :=
  ∫ x in Set.Ioc 0 1, covarianceIntegrand A Γ u x

omit [IsProbabilityMeasure μ] in
 
theorem tendsto_sum_covarianceTerm (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) {G : ℕ → H →L[ℝ] H}
    {Γ : H →L[ℝ] H} (hG : Tendsto G atTop (𝓝 Γ)) :
    Tendsto (fun n => ∑ k ∈ Ico N n, covarianceTerm A (G k) a u n k) atTop
      (𝓝 (limitVariance A Γ u)) := by
  have h1 := tendsto_covarianceSum ha hρ hρ1 hN hc Γ u
  have h2 := (tendsto_weighted_average (s := 2 * ρ - 1) (by linarith) (by linarith) hN
    (tendsto_iff_norm_sub_tendsto_zero.1 hG)).const_mul (((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2)
  rw [mul_zero] at h2
  refine h1.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h2)
  rw [dist_comm, Real.dist_eq]
  exact abs_replacement_le u ha (by linarith) hρ1 hN hc G Γ n

include C in
theorem limitVariance_nonneg (A : H →L[ℝ] H) (u : H) : 0 ≤ limitVariance A Γ u :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ => C.nonneg _

include C in
 
theorem tendsto_law_martingaleSum (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) :
    Tendsto (fun n : ℕ => (μ.map fun ω => √n * ⟪u, S.martingaleSum A N n ω⟫).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 (limitVariance A Γ u).toNNReal).toProbabilityMeasure) := by
  have hv0 := limitVariance_nonneg S C A u
  refine tendsto_martingaleRow_gaussianReal (μ := fun _ : ℕ => μ) (ℱ := fun _ => ℱ)
    (S := fun n => S.rowSum A u N n)
    (v := fun n k ω => ⟪rowVec a A u N n k, C.cov k ω (rowVec a A u N n k)⟫)
    (b := S.rowBound ρ u N) (K := fun n => n)
    (M := ((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2 * C.covBound * (2 / (2 * ρ - 1)))
    (fun n => S.martingaleRow C u n ha (by linarith) hρ1 hN hc)
    (fun n => mul_nonneg (by positivity) S.noiseBound_nonneg) (S.tendsto_rowBound hρ u N)
    (fun n => .of_forall fun ω => ?_) fun ε hε => ?_
  · rw [sum_inner_rowVec A u N n fun k => C.cov k ω]
    exact (le_abs_self _).trans
      (abs_sum_covarianceTerm_le u ha hρ hρ1 hN hc (fun k => C.norm_cov_le k ω) n)
  · rw [Real.coe_toNNReal _ hv0]
    have hae : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∑ k ∈ range n,
        ⟪rowVec a A u N n k, C.cov k ω (rowVec a A u N n k)⟫) atTop (𝓝 (limitVariance A Γ u)) := by
      filter_upwards [C.tendsto_cov] with ω hω
      simp only [sum_inner_rowVec A u N _ fun k => C.cov k ω]
      exact tendsto_sum_covarianceTerm u ha hρ hρ1 hN hc hω
    have h3 := tendstoInMeasure_of_tendsto_ae (μ := μ)
      (f := fun n ω => ∑ k ∈ range n, ⟪rowVec a A u N n k, C.cov k ω (rowVec a A u N n k)⟫)
      (g := fun _ => limitVariance A Γ u)
      (fun n => (Finset.stronglyMeasurable_fun_sum _ fun k hk =>
        ((S.martingaleRow C u n ha (by linarith) hρ1 hN hc).adapted_variance k
          (mem_range.1 hk)).mono (ℱ.le k)).aestronglyMeasurable) hae
    rw [tendstoInMeasure_iff_norm] at h3
    simpa [Real.norm_eq_abs] using h3 ε hε

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem stronglyMeasurable_martingaleSum (A : H →L[ℝ] H) (N n : ℕ) :
    StronglyMeasurable (S.martingaleSum A N n) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  exact (stepProd A a (i + 1) n).continuous.comp_stronglyMeasurable
    (((S.adapted_noise i).mono (ℱ.le _)).const_smul _)

omit [CompleteSpace H] in
theorem integrable_martingaleSum (A : H →L[ℝ] H) (N n : ℕ) :
    Integrable (S.martingaleSum A N n) μ := by
  unfold martingaleSum
  refine integrable_finsetSum _ fun k _ => ?_
  exact ContinuousLinearMap.integrable_comp _
    (((S.memLp_noise k 1).integrable le_rfl).smul (a + k + 1)⁻¹)

include C in
 
theorem tendsto_law_inner_state (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹)
    (hS : ∀ k ≥ N, ∀ ω, ‖1 - (a + k + 1)⁻¹ • S.drift k ω‖ ≤ 1 - ρ * (a + k + 1)⁻¹)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => (μ.map fun ω => √n * ⟪u, S.state n ω⟫).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (limitVariance A Γ u).toNNReal).toProbabilityMeasure) := by
  have hX (n : ℕ) : Measurable fun ω => √(n : ℝ) * ⟪u, S.state n ω⟫ :=
    ((stronglyMeasurable_const.inner
      ((S.stronglyMeasurable_state n).mono (ℱ.le n))).const_mul _).measurable
  have hY (n : ℕ) : Measurable fun ω => √(n : ℝ) * ⟪u, S.martingaleSum A N n ω⟫ :=
    ((stronglyMeasurable_const.inner (S.stronglyMeasurable_martingaleSum A N n)).const_mul
      _).measurable
  refine tendsto_map_of_lintegral_abs_sub hX hY
    (tendsto_law_martingaleSum S C u ha hρ hρ1 hN hc) ?_
  have h1 := (S.tendsto_integral_remainder A ha hρ hρ1 hN hc hS hlim).const_mul ‖u‖
  rw [mul_zero] at h1
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
    fun n => ?_
  have hi : Integrable (fun ω => √n • S.state n ω - √n • S.martingaleSum A N n ω) μ :=
    (((S.memLp_state n 1).integrable le_rfl).smul (√n)).sub
      ((S.integrable_martingaleSum A N n).smul (√n))
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.norm.const_mul _)
    (.of_forall fun ω => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
  have e : √(n : ℝ) * ⟪u, S.state n ω⟫ - √(n : ℝ) * ⟪u, S.martingaleSum A N n ω⟫ =
      ⟪u, √n • S.state n ω - √n • S.martingaleSum A N n ω⟫ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  rw [e]
  exact abs_real_inner_le_norm _ _

end Scheme

end CovarianceLoss.LocalizedSampling
