import Mathlib.Algebra.Order.Chebyshev
import CovarianceLoss.Interior.Centering

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

namespace CovarianceLoss.Interior

universe u

section Floor

variable {τ : ℝ}

theorem le_floor_mul (hτ : 1 ≤ τ) (n : ℕ) : n ≤ ⌊τ * n⌋₊ :=
  Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg n) hτ)

theorem floor_mul_le (hτ : 1 ≤ τ) (n : ℕ) : ((⌊τ * n⌋₊ : ℕ) : ℝ) ≤ τ * n :=
  Nat.floor_le (by positivity)

theorem floor_window_sub_le (hτ : 1 ≤ τ) (n : ℕ) :
    ((⌊τ * n⌋₊ - n : ℕ) : ℝ) ≤ (τ - 1) * n := by
  rw [Nat.cast_sub (le_floor_mul hτ n)]
  linarith [floor_mul_le hτ n]

end Floor

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : E → H} {B τ : ℝ}

variable (μ : Measure (ℕ → E)) [IsProbabilityMeasure μ]

theorem integral_deficit_sq_le (hΦ : StronglyMeasurable Φ) (hB₀ : 0 ≤ B)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (j : ℕ) :
    (∫ ω, deficit R Φ j (samplePrefix j ω) ∂μ) ^ 2 ≤
      (2 * B) ^ 2 * ∫ ω, displacementSq R Φ j (samplePrefix j ω) ∂μ := by
  have hm : MemLp (fun ω => deficit R Φ j (samplePrefix j ω)) 2 μ :=
    MemLp.of_bound ((stronglyMeasurable_deficit R hΦ j).comp_measurable
      (measurable_samplePrefix j)).aestronglyMeasurable (B^2) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (deficit_nonneg R hΦ hB j _)]
        exact deficit_le R hΦ hB j _)
  have hi : Integrable (fun ω => displacementSq R Φ j (samplePrefix j ω)) μ :=
    Integrable.of_bound ((stronglyMeasurable_displacementSq R hΦ j).comp_measurable
      (measurable_samplePrefix j)).aestronglyMeasurable ((2*B)^2) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (displacementSq_nonneg R j _)]
        exact displacementSq_le R hB j _)
  rw [← integral_const_mul]
  refine (sq_integral_le_integral_sq hm).trans
    (integral_mono hm.integrable_sq (hi.const_mul _) fun ω => ?_)
  have h := pow_le_pow_left₀ (deficit_nonneg R hΦ hB j _)
    (deficit_le_sqrt R hΦ hB₀ hB j (samplePrefix j ω)) 2
  rwa [mul_pow, Real.sq_sqrt (displacementSq_nonneg R j _)] at h

theorem displacement_window_cs (hΦ : StronglyMeasurable Φ) (hB₀ : 0 ≤ B)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hτ : 1 ≤ τ) (n : ℕ) :
    (n : ℝ)⁻¹ * (∑ j ∈ Ico n ⌊τ * n⌋₊, ∫ ω, deficit R Φ j (samplePrefix j ω) ∂μ) ≤
      2 * B * √(τ - 1) * √((n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊,
        ∫ ω, displacementSq R Φ j (samplePrefix j ω) ∂μ) := by
  by_cases h0 : n = 0
  · simp [h0]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  let S := Ico n ⌊τ * n⌋₊
  let D j := ∫ ω, deficit R Φ j (samplePrefix j ω) ∂μ
  let U j := ∫ ω, displacementSq R Φ j (samplePrefix j ω) ∂μ
  have hU : 0 ≤ ∑ j ∈ S, U j :=
    sum_nonneg fun j _ => integral_nonneg fun _ => displacementSq_nonneg R j _
  have hc : (S.card : ℝ) ≤ (τ - 1) * n := by
    rw [show S.card = ⌊τ * n⌋₊ - n by exact Nat.card_Ico _ _]
    exact floor_window_sub_le hτ n
  have hd := sq_sum_le_card_mul_sum_sq (s := S) (f := D)
  have hh : (∑ j ∈ S, D j) ^ 2 ≤ ((τ-1)*n) * ((2*B)^2 * ∑ j ∈ S, U j) := by
    refine hd.trans (mul_le_mul hc ?_ (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (sub_nonneg.mpr hτ) hn.le))
    rw [mul_sum]
    exact sum_le_sum fun j _ => integral_deficit_sq_le R μ hΦ hB₀ hB j
  change (n : ℝ)⁻¹ * (∑ j ∈ S, D j) ≤ 2 * B * √(τ - 1) * √((n : ℝ)⁻¹ * ∑ j ∈ S, U j)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hτ), Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg ((n:ℝ)⁻¹))).trans_eq (by field_simp)

end CovarianceLoss.Interior
