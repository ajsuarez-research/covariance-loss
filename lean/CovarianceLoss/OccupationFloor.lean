import CovarianceLoss.Interior.Occupation
import CovarianceLoss.SpectralCollapse.RadiusMoment

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped Topology

namespace CovarianceLoss.Interior

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}
  {B κ t : ℝ}

theorem occupation_lower_bound (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ z, ‖Φ z‖ ≤ B) (hκ : 1 ≤ κ) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    (n : ℝ) * t / ((a + ⌊κ * n⌋₊ + 1) * (a + ⌊κ * n⌋₊ + 2)) *
      (∫ y, ∑ i ∈ Icc n ⌊κ * n⌋₊,
        if t < deficit R Φ i (samplePrefix i (joinedPath x y)) then (1 : ℝ) else 0
        ∂continuation (R.future n) x) ≤ R.featureLoss Φ n x := by
  have h := sq_mul_mean_windowOccupation_le (R := R) (t := t) ha hΦ hb hκ hn x
  simp only [windowOccupation, integral_const_mul] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (R.featureLoss Φ n x)]
  refine le_of_eq_of_le ?_ h
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem occupation_tail (ha : 0 ≤ a) (hκ : 1 ≤ κ) (n : ℕ) (B : ℝ) :
    let N := ⌊κ * n⌋₊
    let u := fun j : ℕ ↦ 1 / ((a + j + 1) * (a + j + 2))
    HasSum (fun i ↦ B ^ 2 * (n : ℝ) * u (N + 1 + i)) (B ^ 2 * n / (a + N + 2)) ∧
      B ^ 2 * n / (a + N + 2) ≤ B ^ 2 / κ := by
  intro N u
  have hk : 0 < κ := zero_lt_one.trans_le hκ
  constructor
  · have h := (SpectralCollapse.hasSum_inv_mul_inv_succ
      (by positivity : 0 < a + N + 2)).mul_left (B ^ 2 * n)
    rw [div_eq_mul_inv]
    refine h.congr_fun fun i ↦ ?_
    unfold u
    push_cast
    rw [show a + (N + 1 + (i : ℝ)) + 1 = a + N + 2 + i by ring,
      show a + (N + 1 + (i : ℝ)) + 2 = a + N + 2 + i + 1 by ring]
    simp [mul_comm]
  · have h : κ * n < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_le_div_iff₀ (by positivity) hk, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg B)

theorem inclusive_window_bound (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ z, ‖Φ z‖ ≤ B) (hκ : 1 ≤ κ) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    R.featureLoss Φ n x ≤
      (∫ y, windowDeficit R Φ κ n (joinedPath x y) ∂continuation (R.future n) x) +
        B ^ 2 * n / (a + ⌊κ * n⌋₊ + 2) := by
  have h1 := le_floor_mul hκ n
  have h2 : Icc n ⌊κ * n⌋₊ = Ico n (⌊κ * n⌋₊ + 1) := by
    ext j
    simp
  rw [featureLoss_eq, integral_windowDeficit hΦ hb, h2, sum_Ico_eq_sum_range]
  have h := loss_series_le (c := fun k ↦ meanDeficit R Φ n (n + k) x) (s := a + n)
    (fun k ↦ meanDeficit_nonneg hΦ hb _ _ _) (fun k ↦ meanDeficit_le hΦ hb _ _ _) hn
    (le_add_of_nonneg_left ha) (⌊κ * n⌋₊ + 1 - n)
  have hd : a + n + ((⌊κ * n⌋₊ + 1 - n : ℕ) : ℝ) + 1 = a + ⌊κ * n⌋₊ + 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hd, ← mul_div_assoc] at h
  exact h

end CovarianceLoss.Interior
