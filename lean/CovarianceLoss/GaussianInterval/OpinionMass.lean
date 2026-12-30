import CovarianceLoss.GaussianInterval.BetaTail
import CovarianceLoss.GaussianInterval.EventRefresh









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.JointPath CovarianceLoss.Intervention
open scoped ENNReal

universe u

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) {A : Set E}

 
theorem mul_real_opinion_succ (ha : 0 ≤ a) (hA : MeasurableSet A) (n : ℕ) (ω : ℕ → E) :
    (a + (n + 1 : ℕ)) * (R.opinion (n + 1) (samplePrefix (n + 1) ω)).real A =
      (a + n) * (R.opinion n (samplePrefix n ω)).real A +
        (R.smoothing n (samplePrefix n ω, ω n)).real A := by
  have h := R.smul_opinion_succ ha (Φ := A.indicator fun _ => (1 : ℝ)) (B := 1)
    (stronglyMeasurable_const.indicator hA) (fun y => by
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy, norm_one]
      · rw [indicator_of_notMem hy, norm_zero]
        exact zero_le_one) n ω
  simpa only [integral_indicator_const _ hA, smul_eq_mul, mul_one] using h

 
theorem mul_real_opinion_mono (ha : 0 ≤ a) (hA : MeasurableSet A) (ω : ℕ → E) {m n : ℕ}
    (h : m ≤ n) : (a + m) * (R.opinion m (samplePrefix m ω)).real A ≤
      (a + n) * (R.opinion n (samplePrefix n ω)).real A := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [R.mul_real_opinion_succ ha hA n ω]
    exact ih.trans (le_add_of_nonneg_right measureReal_nonneg)

variable {R}



theorem hitCount_sub_used_le (M : Mixture R) (ha : 0 ≤ a) [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) (n : ℕ) (ω : ℕ → E) :
    hitCount A (samplePrefix n ω) - M.used n (samplePrefix n ω) ≤
      (a + n) * (R.opinion n (samplePrefix n ω)).real A := by
  induction n with
  | zero =>
    have h1 : hitCount A (samplePrefix 0 ω) = 0 := Nat.le_zero.1 (hitCount_le _)
    rw [h1, M.used_samplePrefix, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, sub_zero]
    exact mul_nonneg (by simpa using ha) measureReal_nonneg
  | succ n ih =>
    set z := samplePrefix n ω with hz
    have hu0 := M.weight_nonneg n z
    have hu1 := M.weight_le_one n z
    have h1 : M.used (n + 1) (samplePrefix (n + 1) ω) = M.used n z + M.weight n z := by
      rw [M.used_samplePrefix, M.used_samplePrefix, Finset.sum_range_succ]
    have h2 : (hitCount A (samplePrefix (n + 1) ω) : ℝ) =
        hitCount A z + A.indicator (fun _ => (1 : ℝ)) (ω n) := by
      rw [samplePrefix_succ, hitCount_snoc]
      by_cases h : ω n ∈ A
      · rw [ite_eq_left h, indicator_of_mem h]
        push_cast
        ring
      · rw [ite_eq_right h, indicator_of_notMem h]
        push_cast
        ring
    have h3 : A.indicator (fun _ => (1 : ℝ)) (ω n) - M.weight n z ≤
        (R.smoothing n (z, ω n)).real A := by
      have e1 (c : ℝ) (q : Measure E) [IsProbabilityMeasure q] :
          (ENNReal.ofReal c • q) A ≠ ∞ := by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      rw [M.smoothing_eq, measureReal_add_apply (e1 _ _) (e1 _ _), measureReal_ennreal_smul_apply,
        measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (sub_nonneg.2 hu1),
        ENNReal.toReal_ofReal hu0]
      have h4 : 0 ≤ M.weight n z * (M.kernel n (z, ω n)).real A :=
        mul_nonneg hu0 measureReal_nonneg
      by_cases h : ω n ∈ A
      · have h5 : (Measure.dirac (ω n)).real A = 1 := by
          rw [measureReal_def, Measure.dirac_apply' _ hA, indicator_of_mem h]
          simp
        rw [indicator_of_mem h, h5]
        linarith
      · have h5 : (Measure.dirac (ω n)).real A = 0 := by
          rw [measureReal_def, Measure.dirac_apply' _ hA, indicator_of_notMem h]
          simp
        rw [indicator_of_notMem h, h5]
        linarith
    rw [R.mul_real_opinion_succ ha hA n ω, h1, h2]
    linarith

end HarmonicRule

end CovarianceLoss.GaussianInterval
