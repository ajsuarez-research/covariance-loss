import CovarianceLoss.Interior.DisplacementWindow
import CovarianceLoss.SharpMartingale

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

namespace CovarianceLoss.Interior

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : E → H} {B τ : ℝ}

variable [StandardBorelSpace E] [Nonempty E] {ν : Measure (ℕ → E)} [IsProbabilityMeasure ν] {n : ℕ}

theorem displacement_window_sq (h : DrawsFrom ν R.opinion n)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hτ : 1 ≤ τ) :
    (n : ℝ)⁻¹ * (∑ j ∈ Ico n ⌊τ * n⌋₊, ∫ ω, displacementSq R Φ j (samplePrefix j ω) ∂ν) =
      ∫ ω, ‖(√(n : ℝ))⁻¹ • (displacementSum R Φ ⌊τ * n⌋₊ ω - displacementSum R Φ n ω)‖ ^ 2 ∂ν := by
  have hs := integral_sq_displacementSum R h hΦ hB (⌊τ * n⌋₊ - n)
  rw [Nat.add_sub_of_le (le_floor_mul hτ n)] at hs
  rw [sum_Ico_eq_sum_range, ← hs, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg n)]

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [IsProbabilityMeasure ν] in
theorem displacement_window_fourth_of_bound {C : ℝ} (hC : 0 ≤ C) (hτ : 1 ≤ τ)
    (hs : (∫ ω, ‖displacementSum R Φ ⌊τ * n⌋₊ ω - displacementSum R Φ n ω‖ ^ 4 ∂ν) ≤
      C * (((⌊τ * n⌋₊ - n : ℕ) : ℝ) * (2 * B) ^ 2) ^ 2) :
    (∫ ω, ‖(√(n : ℝ))⁻¹ • (displacementSum R Φ ⌊τ * n⌋₊ ω - displacementSum R Φ n ω)‖ ^ 4 ∂ν)
      ≤ 16 * C * B^4 * (τ - 1)^2 := by
  have hpow : √(n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp only [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, hpow, integral_const_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
    positivity
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [inv_mul_le_iff₀ (by positivity)]
  have hcard := mul_le_mul_of_nonneg_right (floor_window_sub_le hτ n) (sq_nonneg (2 * B))
  exact hs.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hcard 2) hC).trans_eq (by ring))

theorem displacement_window_fourth (h : DrawsFrom ν R.opinion n)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hτ : 1 ≤ τ) :
    (∫ ω, ‖(√(n : ℝ))⁻¹ • (displacementSum R Φ ⌊τ * n⌋₊ ω - displacementSum R Φ n ω)‖ ^ 4 ∂ν)
      ≤ 48 * B^4 * (τ - 1)^2 := by
  have hs := (boundedMartingale_displacementSum R h hΦ hB).sharp_fourth_le (⌊τ * n⌋₊ - n)
  rw [Nat.add_sub_of_le (le_floor_mul hτ n), sum_const, sum_const, card_range, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  rw [show (48:ℝ) = 16 * 3 by norm_num]
  exact displacement_window_fourth_of_bound R (by norm_num) hτ
    (hs.trans (sub_le_self _ (by positivity)))

theorem displacement_window_fourth_original (h : DrawsFrom ν R.opinion n)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hτ : 1 ≤ τ) :
    (∫ ω, ‖(√(n : ℝ))⁻¹ • (displacementSum R Φ ⌊τ * n⌋₊ ω - displacementSum R Φ n ω)‖ ^ 4 ∂ν)
      ≤ 16 * B^4 * (4 * (τ - 1)^2 + 3 * (τ - 1) / n) := by
  have hs := integral_pow_four_displacementSum_le R h hΦ hB (⌊τ * n⌋₊ - n)
  rw [Nat.add_sub_of_le (le_floor_mul hτ n)] at hs
  refine (displacement_window_fourth_of_bound R (by norm_num) hτ hs).trans ?_
  have hτ' := sub_nonneg.mpr hτ
  rw [mul_add]
  exact (le_of_eq (by ring)).trans (le_add_of_nonneg_right (by positivity))

end CovarianceLoss.Interior
