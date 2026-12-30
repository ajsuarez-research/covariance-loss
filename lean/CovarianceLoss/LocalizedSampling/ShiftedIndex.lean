import CovarianceLoss.LocalizedSampling.Coordinates
import CovarianceLoss.LocalizedSampling.MatrixLimit
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure















namespace CovarianceLoss.LocalizedSampling

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace

 
def previous {Ω : Type*} {m₀ : MeasurableSpace Ω} (ℱ : Filtration ℕ m₀) : Filtration ℕ m₀ where
  seq j := ℱ (j - 1)
  mono' _ _ h := ℱ.mono (Nat.sub_le_sub_right h 1)
  le' _ := ℱ.le _

 
noncomputable def shiftFactor (a : ℝ) (j : ℕ) : ℝ := j / (a + j)

variable {a : ℝ}

theorem shiftFactor_nonneg (ha : 0 ≤ a) (j : ℕ) : 0 ≤ shiftFactor a j := by
  unfold shiftFactor
  positivity

theorem shiftFactor_le_one (ha : 0 ≤ a) (j : ℕ) : shiftFactor a j ≤ 1 := by
  unfold shiftFactor
  exact div_le_one_of_le₀ (by linarith) (by positivity)

theorem tendsto_shiftFactor (a : ℝ) : Tendsto (shiftFactor a) atTop (𝓝 1) := by
  have h1 : Tendsto (fun j : ℕ => a / (j : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_div_atTop_nhds_zero_nat a).add_const 1
  rw [zero_add] at h1
  have h2 := h1.inv₀ one_ne_zero
  rw [inv_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [shiftFactor, div_add_one hj0, inv_div]

namespace Scheme

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {H : Type*}
  [NormedAddCommGroup H]

section Normed

variable [NormedSpace ℝ H] (S : Scheme μ ℱ H a)

 
def shiftedState (j : ℕ) : Ω → H := S.state (j - 1)

 
noncomputable def shiftedDrift (j : ℕ) (ω : Ω) : H →L[ℝ] H := shiftFactor a j • S.drift (j - 1) ω

 
noncomputable def shiftedNoise (j : ℕ) (ω : Ω) : H := shiftFactor a j • S.noise (j - 1) ω

 
theorem shifted_step {j : ℕ} (hj : 1 ≤ j) (ω : Ω) :
    S.shiftedState (j + 1) ω = S.shiftedState j ω -
      (j : ℝ)⁻¹ • S.shiftedDrift j ω (S.shiftedState j ω) + (j : ℝ)⁻¹ • S.shiftedNoise j ω := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have e : ((k + 1 : ℕ) : ℝ)⁻¹ * shiftFactor a (k + 1) = (a + k + 1)⁻¹ := by
    rw [shiftFactor, ← mul_div_assoc, inv_mul_cancel₀ hk, one_div, Nat.cast_succ, ← add_assoc]
  have h1 : S.shiftedState (k + 1 + 1) ω = S.state (k + 1) ω := rfl
  have h2 : S.shiftedState (k + 1) ω = S.state k ω := rfl
  have h3 : S.shiftedDrift (k + 1) ω (S.state k ω) =
      shiftFactor a (k + 1) • S.drift k ω (S.state k ω) := rfl
  have h4 : S.shiftedNoise (k + 1) ω = shiftFactor a (k + 1) • S.noise k ω := rfl
  have h5 : (1 - (a + k + 1)⁻¹ • S.drift k ω) (S.state k ω) =
      S.state k ω - (a + k + 1)⁻¹ • S.drift k ω (S.state k ω) := rfl
  rw [h1, h2, h3, h4, smul_smul, smul_smul, e, S.step, h5]

 
theorem stronglyMeasurable_shiftedDrift (j : ℕ) :
    StronglyMeasurable[previous ℱ j] (S.shiftedDrift j) :=
  (S.adapted_drift (j - 1)).const_smul (shiftFactor a j)

 
theorem stronglyMeasurable_shiftedNoise {j : ℕ} (hj : 1 ≤ j) :
    StronglyMeasurable[ℱ j] (S.shiftedNoise j) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact (S.adapted_noise k).const_smul (shiftFactor a (k + 1))

theorem norm_shiftedNoise_le (ha : 0 ≤ a) (j : ℕ) (ω : Ω) :
    ‖S.shiftedNoise j ω‖ ≤ S.noiseBound := by
  unfold shiftedNoise
  rw [norm_smul, Real.norm_of_nonneg (shiftFactor_nonneg ha j)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (shiftFactor_le_one ha j)).trans
    (S.norm_noise_le _ ω)

 
theorem tendsto_shiftedDrift {A : H →L[ℝ] H} {ω : Ω}
    (h : Tendsto (fun k => S.drift k ω) atTop (𝓝 A)) :
    Tendsto (fun j => S.shiftedDrift j ω) atTop (𝓝 A) := by
  have h1 := (tendsto_shiftFactor a).smul (h.comp (tendsto_sub_atTop_nat 1))
  rwa [one_smul] at h1

 
theorem condExp_shiftedNoise [CompleteSpace H] (j : ℕ) :
    μ[S.shiftedNoise j | previous ℱ j] =ᵐ[μ] 0 := by
  have h1 : μ[shiftFactor a j • S.noise (j - 1) | ℱ (j - 1)] =ᵐ[μ]
      shiftFactor a j • μ[S.noise (j - 1) | ℱ (j - 1)] := condExp_smul _ _ _
  refine h1.trans ?_
  filter_upwards [S.centred (j - 1)] with ω hω
  rw [Pi.smul_apply, hω]
  exact smul_zero _

end Normed

section Covariance

variable [InnerProductSpace ℝ H] {S : Scheme μ ℱ H a} {Γ : H →L[ℝ] H} (C : S.NoiseCovariance Γ)

 
noncomputable def NoiseCovariance.shiftedCov (j : ℕ) (ω : Ω) : H →L[ℝ] H :=
  shiftFactor a j ^ 2 • C.cov (j - 1) ω

 
theorem condExp_inner_shiftedNoise (j : ℕ) (w : H) :
    μ[fun ω => ⟪w, S.shiftedNoise j ω⟫ ^ 2 | previous ℱ j] =ᵐ[μ]
      fun ω => ⟪w, C.shiftedCov j ω w⟫ := by
  have e : (fun ω => ⟪w, S.shiftedNoise j ω⟫ ^ 2) =
      shiftFactor a j ^ 2 • fun ω => ⟪w, S.noise (j - 1) ω⟫ ^ 2 := by
    funext ω
    rw [Pi.smul_apply, shiftedNoise, real_inner_smul_right, mul_pow, smul_eq_mul]
  have h1 : μ[shiftFactor a j ^ 2 • (fun ω => ⟪w, S.noise (j - 1) ω⟫ ^ 2) | ℱ (j - 1)] =ᵐ[μ]
      shiftFactor a j ^ 2 • μ[fun ω => ⟪w, S.noise (j - 1) ω⟫ ^ 2 | ℱ (j - 1)] := condExp_smul _ _ _
  rw [e]
  refine h1.trans ?_
  filter_upwards [C.moment (j - 1) w] with ω hω
  rw [Pi.smul_apply, hω, smul_eq_mul, ← real_inner_smul_right]
  rfl

theorem NoiseCovariance.tendsto_shiftedCov {ω : Ω}
    (h : Tendsto (fun k => C.cov k ω) atTop (𝓝 Γ)) :
    Tendsto (fun j => C.shiftedCov j ω) atTop (𝓝 Γ) := by
  have h1 := ((tendsto_shiftFactor a).pow 2).smul (h.comp (tendsto_sub_atTop_nat 1))
  rwa [one_pow, one_smul] at h1

theorem NoiseCovariance.norm_shiftedCov_le (ha : 0 ≤ a) (j : ℕ) (ω : Ω) :
    ‖C.shiftedCov j ω‖ ≤ C.covBound := by
  unfold NoiseCovariance.shiftedCov
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (shiftFactor_nonneg ha j)
    (shiftFactor_le_one ha j))).trans (C.norm_cov_le _ ω)

end Covariance

end Scheme

end CovarianceLoss.LocalizedSampling
