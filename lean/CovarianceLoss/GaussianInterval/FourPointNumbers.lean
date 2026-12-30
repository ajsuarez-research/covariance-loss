import CovarianceLoss.GaussianInterval.FourPointCoverage











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

 
def chooseSum (N : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | m + 1 => ((chooseSum N m).1 * (N - m) / (m + 1), (chooseSum N m).2 + (chooseSum N m).1)

theorem chooseSum_eq (N m : ℕ) :
    chooseSum N m = (N.choose m, ∑ j ∈ Finset.range m, N.choose j) := by
  induction m with
  | zero => rw [chooseSum, Nat.choose_zero_right, Finset.sum_range_zero]
  | succ m ih =>
    rw [chooseSum, ih, Finset.sum_range_succ]
    congr 1
    exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos m) (Nat.choose_succ_right_eq N m).symm

theorem chooseSum_snd (N m : ℕ) : (chooseSum N m).2 = ∑ j ∈ Finset.range m, N.choose j := by
  rw [chooseSum_eq]

theorem chooseSum_mono (N : ℕ) {m m' : ℕ} (h : m ≤ m') :
    (chooseSum N m).2 ≤ (chooseSum N m').2 := by
  rw [chooseSum_snd, chooseSum_snd]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

theorem chooseSum_add_upperCount {n k : ℕ} (hk : k ≤ n) :
    (chooseSum (n + 1) (k + 1)).2 + upperCount n k = 2 ^ (n + 1) := by
  rw [chooseSum_snd, upperCount, Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ n + 2)]
  exact Nat.sum_range_choose (n + 1)

 
theorem accepted_iff {n lo hi : ℕ} (h1 : 40 * (chooseSum (n + 1) lo).2 < 2 ^ (n + 1))
    (h2 : 2 ^ (n + 1) ≤ 40 * (chooseSum (n + 1) (lo + 1)).2)
    (h3 : 40 * (chooseSum (n + 1) (hi + 1)).2 ≤ 39 * 2 ^ (n + 1))
    (h4 : 39 * 2 ^ (n + 1) < 40 * (chooseSum (n + 1) (hi + 2)).2) {k : ℕ} (hk : k ≤ n) :
    ((1 / 20 : ℝ) / 2 ≤ (upperCount n k : ℝ) / 2 ^ (n + 1) ∧
      (upperCount n k : ℝ) / 2 ^ (n + 1) ≤ 1 - (1 / 20 : ℝ) / 2) ↔ lo ≤ k ∧ k ≤ hi := by
  have h5 := chooseSum_add_upperCount hk
  have h6 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  have h7 : (1 / 20 : ℝ) / 2 ≤ (upperCount n k : ℝ) / 2 ^ (n + 1) ↔
      2 ^ (n + 1) ≤ 40 * upperCount n k := by
    rw [le_div_iff₀ h6, ← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  have h8 : (upperCount n k : ℝ) / 2 ^ (n + 1) ≤ 1 - (1 / 20 : ℝ) / 2 ↔
      40 * upperCount n k ≤ 39 * 2 ^ (n + 1) := by
    rw [div_le_iff₀ h6, ← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  rw [h7, h8, and_comm]
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    have h9 := chooseSum_mono (n + 1) (show k + 1 ≤ lo by omega)
    omega
  · have h9 := chooseSum_mono (n + 1) (show lo + 1 ≤ k + 1 by omega)
    omega
  · by_contra hc
    have h9 := chooseSum_mono (n + 1) (show hi + 2 ≤ k + 1 by omega)
    omega
  · have h9 := chooseSum_mono (n + 1) (show k + 1 ≤ hi + 1 by omega)
    omega

theorem sum_accepted {n lo hi : ℕ} (h1 : 40 * (chooseSum (n + 1) lo).2 < 2 ^ (n + 1))
    (h2 : 2 ^ (n + 1) ≤ 40 * (chooseSum (n + 1) (lo + 1)).2)
    (h3 : 40 * (chooseSum (n + 1) (hi + 1)).2 ≤ 39 * 2 ^ (n + 1))
    (h4 : 39 * 2 ^ (n + 1) < 40 * (chooseSum (n + 1) (hi + 2)).2) (hlo : lo ≤ hi + 1)
    (hhi : hi ≤ n) :
    (chooseSum n lo).2 + ∑ k ∈ Finset.range (n + 1) with
      (1 / 20 : ℝ) / 2 ≤ (upperCount n k : ℝ) / 2 ^ (n + 1) ∧
        (upperCount n k : ℝ) / 2 ^ (n + 1) ≤ 1 - (1 / 20 : ℝ) / 2, n.choose k =
      (chooseSum n (hi + 1)).2 := by
  have h5 : (Finset.range (n + 1)).filter (fun k =>
      (1 / 20 : ℝ) / 2 ≤ (upperCount n k : ℝ) / 2 ^ (n + 1) ∧
        (upperCount n k : ℝ) / 2 ^ (n + 1) ≤ 1 - (1 / 20 : ℝ) / 2) = Finset.Ico lo (hi + 1) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨h6, h7⟩
      have h8 := (accepted_iff h1 h2 h3 h4 (Nat.lt_succ_iff.1 h6)).1 h7
      omega
    · intro h6
      have h7 : k ≤ n := by omega
      exact ⟨by omega, (accepted_iff h1 h2 h3 h4 h7).2 (by omega)⟩
  rw [h5, chooseSum_snd, chooseSum_snd, Finset.sum_range_add_sum_Ico _ hlo]

namespace FourPoint

variable {t : ℝ} [ht : Fact (1 < t)]

 
theorem coverageProb_accepted {n lo hi : ℕ} (h1 : 40 * (chooseSum (n + 1) lo).2 < 2 ^ (n + 1))
    (h2 : 2 ^ (n + 1) ≤ 40 * (chooseSum (n + 1) (lo + 1)).2)
    (h3 : 40 * (chooseSum (n + 1) (hi + 1)).2 ≤ 39 * 2 ^ (n + 1))
    (h4 : 39 * 2 ^ (n + 1) < 40 * (chooseSum (n + 1) (hi + 2)).2) (hlo : lo ≤ hi + 1)
    (hhi : hi ≤ n) :
    (coverageProb (law t) value ((rule t two_pos).terminalLaw value) n 0 (1 / 20)).toReal =
      (((chooseSum n (hi + 1)).2 : ℝ) - (chooseSum n lo).2) / 2 ^ n := by
  rw [coverageProb_two ⟨by norm_num, by norm_num⟩, ENNReal.toReal_ofReal (by positivity)]
  have h5 := sum_accepted h1 h2 h3 h4 hlo hhi
  rw [← h5]
  push_cast
  ring

theorem checks_100 : 40 * (chooseSum (100 + 1) 41).2 < 2 ^ (100 + 1) ∧
    2 ^ (100 + 1) ≤ 40 * (chooseSum (100 + 1) (41 + 1)).2 ∧
    40 * (chooseSum (100 + 1) (59 + 1)).2 ≤ 39 * 2 ^ (100 + 1) ∧
    39 * 2 ^ (100 + 1) < 40 * (chooseSum (100 + 1) (59 + 2)).2 ∧
    94311 * 2 ^ 100 + 100000 * (chooseSum 100 41).2 < 100000 * (chooseSum 100 (59 + 1)).2 ∧
    100000 * (chooseSum 100 (59 + 1)).2 <
      (94311 + 1) * 2 ^ 100 + 100000 * (chooseSum 100 41).2 := by
  decide +kernel

theorem checks_1000 : 40 * (chooseSum (1000 + 1) 470).2 < 2 ^ (1000 + 1) ∧
    2 ^ (1000 + 1) ≤ 40 * (chooseSum (1000 + 1) (470 + 1)).2 ∧
    40 * (chooseSum (1000 + 1) (530 + 1)).2 ≤ 39 * 2 ^ (1000 + 1) ∧
    39 * 2 ^ (1000 + 1) < 40 * (chooseSum (1000 + 1) (530 + 2)).2 ∧
    94632 * 2 ^ 1000 + 100000 * (chooseSum 1000 470).2 < 100000 * (chooseSum 1000 (530 + 1)).2 ∧
    100000 * (chooseSum 1000 (530 + 1)).2 <
      (94632 + 1) * 2 ^ 1000 + 100000 * (chooseSum 1000 470).2 := by
  decide +kernel

theorem mem_Ioo_of_nat {n A B p : ℕ} (h1 : p * 2 ^ n + 100000 * A < 100000 * B)
    (h2 : 100000 * B < (p + 1) * 2 ^ n + 100000 * A) :
    ((B : ℝ) - A) / 2 ^ n ∈ Ioo ((p : ℝ) / 100000) (((p : ℝ) + 1) / 100000) := by
  have h3 : (0 : ℝ) < 2 ^ n := by positivity
  have h4 : (p : ℝ) * 2 ^ n + 100000 * A < 100000 * B := by exact_mod_cast h1
  have h5 : (100000 : ℝ) * B < ((p : ℝ) + 1) * 2 ^ n + 100000 * A := by exact_mod_cast h2
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) h3]
    linarith
  · rw [div_lt_div_iff₀ h3 (by norm_num)]
    linarith

 
theorem coverage_100 :
    (coverageProb (law t) value ((rule t two_pos).terminalLaw value) 100 0 (1 / 20)).toReal ∈
      Ioo (0.94311 : ℝ) 0.94312 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := checks_100
  rw [coverageProb_accepted h1 h2 h3 h4 (by norm_num) (by norm_num)]
  refine Ioo_subset_Ioo ?_ ?_ (mem_Ioo_of_nat h5 h6) <;> norm_num

 
theorem coverage_1000 :
    (coverageProb (law t) value ((rule t two_pos).terminalLaw value) 1000 0 (1 / 20)).toReal ∈
      Ioo (0.94632 : ℝ) 0.94633 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := checks_1000
  rw [coverageProb_accepted h1 h2 h3 h4 (by norm_num) (by norm_num)]
  refine Ioo_subset_Ioo ?_ ?_ (mem_Ioo_of_nat h5 h6) <;> norm_num

end FourPoint

end CovarianceLoss.GaussianInterval
