import CovarianceLoss.RawMoments
import CovarianceLoss.GaussianInterval.HarmonicLimit

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.HarmonicPath

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ}

theorem finite_gain_limit {a : ℝ} (ha : 0 < a) {n k : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {r : ℝ} (hr : 0 < r)
    (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r)) :
    Tendsto (fun i ↦ ∑ j ∈ range (k i), (n i : ℝ) * ((a + n i + j + 1) ^ 2)⁻¹)
      atTop (𝓝 (1 - r⁻¹)) := by
  have ht := (tendsto_nat_div_add ha).comp hn
  obtain ⟨hc, hb⟩ := HarmonicRule.horizon_moment_factors ha hn hr hk
  have hs : Tendsto (fun i ↦ (n i : ℝ) / (a + n i)) atTop (𝓝 1) := by
    have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn).const_div_atTop a
    have hf := ((tendsto_const_nhds (x := (1 : ℝ))).add h).inv₀ (by simp)
    rw [add_zero, inv_one] at hf
    refine hf.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    change (1 + a / n i)⁻¹ = _
    field_simp
    ring
  have hN : Tendsto (fun i ↦ (n i : ℝ) / (a + n i + k i)) atTop (𝓝 r⁻¹) := by
    have h := hb.div hc one_ne_zero
    rw [div_one] at h
    refine h.congr fun i ↦ ?_
    rw [Pi.div_apply]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (ht.sub hb) (hs.sub hN) ?_ ?_
  · intro i
    simp only [Function.comp_apply, div_eq_mul_inv, ← mul_sub, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (le_sum_inv_sq (by positivity) _) (Nat.cast_nonneg _)
  · intro i
    simp only [div_eq_mul_inv, ← mul_sub, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_sq_le (by positivity) _) (Nat.cast_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem finite_gain_loss_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (n K : ℕ) :
    ∑ k ∈ range K, (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * ∫ ω, D k ω ∂μ ≤
      2 * (n * ∑ k ∈ range K, (∫ ω, D k ω ∂μ) / ((s + k + 1) * (s + k + 2))) := by
  rw [← mul_assoc, mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  have hd : 0 ≤ ∫ ω, D k ω ∂μ := integral_nonneg_of_ae (h.loss_nonneg k)
  have hle : ((s + k + 1) ^ 2)⁻¹ ≤ 2 / ((s + k + 1) * (s + k + 2)) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
    (Nat.cast_nonneg n)) hd).trans_eq ?_
  ring

end CovarianceLoss.GaussianInterval.HarmonicPath
