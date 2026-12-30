import CovarianceLoss.LocalizedSampling.Localization















namespace CovarianceLoss.LocalizedSampling

open Finset Filter MeasureTheory ProbabilityTheory SpectralCollapse ExternalLimit
open scoped Topology RealInnerProductSpace

section Powers

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

 
theorem algPow_conj {T T' : 𝔸} (hTT' : T * T' = 1) (hT'T : T' * T = 1) (A : 𝔸) (x : ℝ) :
    algPow (T * A * T') x = T * algPow A x * T' := by
  have : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have h := NormedSpace.exp_units_conj (⟨T, T', hTT', hT'T⟩ : 𝔸ˣ) (Real.log x • A)
  have e : Real.log x • (T * A * T') = T * (Real.log x • A) * T' := by
    rw [mul_smul_comm, smul_mul_assoc]
  rw [algPow, e, algPow]
  exact h

end Powers

section Variance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem sandwichForm_eq_inner (Γ : H →L[ℝ] H) (u : H) (T : H →L[ℝ] H) :
    sandwichForm Γ u T = ⟪u, (T * Γ * star T) u⟫ :=
  inner_star_apply T u (Γ (star T u))

 
theorem limitVariance_conj {T T' : H →L[ℝ] H} (hTT' : T * T' = 1) (hT'T : T' * T = 1)
    (A Γ : H →L[ℝ] H) (u : H) :
    Scheme.limitVariance (T * A * T') (T * Γ * star T) (star T' u) =
      Scheme.limitVariance A Γ u := by
  have hs : star T * star T' = 1 := star_mul_star_eq_one hT'T
  unfold Scheme.limitVariance
  congr 1
  funext x
  have e1 : T * A * T' - 1 = T * (A - 1) * T' := by
    rw [mul_sub, sub_mul, mul_one, hTT']
  rw [covarianceIntegrand, covarianceIntegrand, e1, algPow_conj hTT' hT'T, sandwichForm_eq_inner,
    sandwichForm_eq_inner, inner_star_apply]
  set P := algPow (A - 1) x
  have e2 : T' * (T * P * T' * (T * Γ * star T) * star (T * P * T')) * star T' =
      P * Γ * star P := by
    have h1 (Y : H →L[ℝ] H) : T' * (T * Y) = Y := by rw [← mul_assoc, hT'T, one_mul]
    have h2 (Y : H →L[ℝ] H) : star T * (star T' * Y) = Y := by rw [← mul_assoc, hs, one_mul]
    simp only [star_mul, mul_assoc, h1, h2, hs, mul_one]
  rw [← e2]
  rfl

end Variance

namespace Scheme

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a : ℝ}

 
noncomputable def conj [CompleteSpace H] [IsFiniteMeasure μ] (S : Scheme μ ℱ H a)
    (T T' : H →L[ℝ] H) (hT'T : T' * T = 1) : Scheme μ ℱ H a where
  state k ω := T (S.state k ω)
  drift k ω := T * S.drift k ω * T'
  noise k ω := T (S.noise k ω)
  startBound := ‖T‖ * S.startBound
  driftBound := ‖T‖ * S.driftBound * ‖T'‖
  noiseBound := ‖T‖ * S.noiseBound
  adapted_start := T.continuous.comp_stronglyMeasurable S.adapted_start
  adapted_drift k := (stronglyMeasurable_const.mul (S.adapted_drift k)).mul stronglyMeasurable_const
  adapted_noise k := T.continuous.comp_stronglyMeasurable (S.adapted_noise k)
  norm_start_le ω :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (S.norm_start_le ω) (norm_nonneg _))
  norm_drift_le k ω :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (S.norm_drift_le k ω) (norm_nonneg _))) (norm_nonneg _))
  norm_noise_le k ω :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (S.norm_noise_le k ω) (norm_nonneg _))
  centred k := by
    have hi : Integrable (S.noise k) μ :=
      .of_bound ((S.adapted_noise k).mono (ℱ.le _)).aestronglyMeasurable S.noiseBound
        (.of_forall (S.norm_noise_le k))
    filter_upwards [T.comp_condExp_comm hi (m := ℱ k), S.centred k] with ω h1 h2
    have h3 : (T ∘ μ[S.noise k | ℱ k]) ω = T (μ[S.noise k | ℱ k] ω) := rfl
    rw [h3, h2] at h1
    have h4 : μ[fun ω => T (S.noise k ω) | ℱ k] ω = T ((0 : Ω → H) ω) := h1.symm
    rw [h4]
    exact map_zero T
  step k ω := by
    have e1 : (1 - (a + k + 1)⁻¹ • (T * S.drift k ω * T')) (T (S.state k ω)) =
        T (S.state k ω) - (a + k + 1)⁻¹ • T (S.drift k ω (T' (T (S.state k ω)))) := rfl
    have e2 : (1 - (a + k + 1)⁻¹ • S.drift k ω) (S.state k ω) =
        S.state k ω - (a + k + 1)⁻¹ • S.drift k ω (S.state k ω) := rfl
    rw [S.step, map_add, map_smul, e1, apply_apply_of_mul_eq_one hT'T, e2, map_sub, map_smul]

variable [CompleteSpace H] {S : Scheme μ ℱ H a} {Γ : H →L[ℝ] H}

 
noncomputable def NoiseCovariance.conj [IsFiniteMeasure μ] (C : S.NoiseCovariance Γ)
    (T T' : H →L[ℝ] H) (hT'T : T' * T = 1) :
    (S.conj T T' hT'T).NoiseCovariance (T * Γ * star T) where
  cov k ω := T * C.cov k ω * star T
  covBound := ‖T‖ * C.covBound * ‖star T‖
  adapted_cov k := (stronglyMeasurable_const.mul (C.adapted_cov k)).mul stronglyMeasurable_const
  norm_cov_le k ω :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (C.norm_cov_le k ω) (norm_nonneg _))) (norm_nonneg _))
  moment k w := by
    have e1 : (fun ω => ⟪w, (S.conj T T' hT'T).noise k ω⟫ ^ 2) =
        fun ω => ⟪star T w, S.noise k ω⟫ ^ 2 := by
      funext ω
      rw [inner_star_apply]
      rfl
    have e2 (ω : Ω) : ⟪w, (T * C.cov k ω * star T) w⟫ = ⟪star T w, C.cov k ω (star T w)⟫ := by
      rw [inner_star_apply]
      rfl
    rw [e1]
    filter_upwards [C.moment k (star T w)] with ω hω
    rw [hω, e2]
  tendsto_cov := by
    filter_upwards [C.tendsto_cov] with ω hω
    exact (tendsto_const_nhds.mul hω).mul tendsto_const_nhds

 
theorem tendsto_law_inner_of_conj [IsProbabilityMeasure μ] (C : S.NoiseCovariance Γ) (ha : 0 ≤ a)
    {A T T' : H →L[ℝ] H} (hTT' : T * T' = 1) (hT'T : T' * T = 1) {ρ' : ℝ} (hρ' : 1 / 2 < ρ')
    (hA : ∀ y, ρ' * ‖y‖ ^ 2 ≤ ⟪y, (T * A * T') y⟫)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop (𝓝 A)) (u : H) :
    Tendsto (fun n : ℕ => (μ.map fun ω => √n * ⟪u, S.state n ω⟫).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (limitVariance A Γ u).toNNReal).toProbabilityMeasure) := by
  have hlim' : ∀ᵐ ω ∂μ,
      Tendsto (fun k => (S.conj T T' hT'T).drift k ω) atTop (𝓝 (T * A * T')) :=
    hlim.mono fun ω hω => (tendsto_const_nhds.mul hω).mul tendsto_const_nhds
  have h := tendsto_law_inner (C.conj T T' hT'T) ha hρ' hA hlim' (star T' u)
  rw [limitVariance_conj hTT' hT'T] at h
  have e (n : ℕ) (ω : Ω) : ⟪star T' u, (S.conj T T' hT'T).state n ω⟫ = ⟪u, S.state n ω⟫ := by
    rw [inner_star_apply]
    exact congrArg _ (apply_apply_of_mul_eq_one hT'T _)
  simpa only [e] using h

end Scheme

end CovarianceLoss.LocalizedSampling
