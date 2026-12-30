import CovarianceLoss.UrnWeights
import CovarianceLoss.GaussianInterval.FourPointNumbers

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.TruncatedUrn

def rightCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rightCount n k + (chooseSum (n + 1) (k + 1)).1 * (chooseSum n k).1

theorem rightCount_eq (n k : ℕ) :
    rightCount n k = ∑ i ∈ Finset.range k, (n + 1).choose (i + 1) * n.choose i := by
  induction k with
  | zero => simp [rightCount]
  | succ k ih => rw [Finset.sum_range_succ, rightCount, chooseSum_eq, chooseSum_eq, ih]

theorem rightCount_mono (n : ℕ) : Monotone (rightCount n) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [rightCount]
  exact Nat.le_add_right _ _

theorem leftCount_add_rightCount {n k : ℕ} (hk : k ≤ n) :
    leftCount n k + rightCount n k = (chooseSum (n + n + 1) n).1 := by
  rw [rightCount_eq, chooseSum_eq]
  exact leftCount_complement n k hk

def checked (n hi u : ℕ) : Prop :=
  40 * rightCount n hi < 39 * (chooseSum (n + n + 1) n).1 ∧
    39 * (chooseSum (n + n + 1) n).1 < 40 * rightCount n (hi + 1) ∧
    (u * 2 ^ n + 100000 * (chooseSum n (n - hi)).2 <
      100000 * (chooseSum n (hi + 1)).2) ∧
    (100000 * (chooseSum n (hi + 1)).2 <
      (u + 1) * 2 ^ n + 100000 * (chooseSum n (n - hi)).2)

theorem checked_100 : checked 100 57 86678 := by
  unfold checked
  decide +kernel

theorem checked_1000 : checked 1000 522 84530 := by
  unfold checked
  decide +kernel

theorem checked.accepted {n hi u : ℕ} (h : checked n hi u) {k : ℕ} (hk : k ≤ n) :
    ((1 / 20 : ℝ) / 2 ≤ (leftCount n k : ℝ) / total n ∧
      (1 / 20 : ℝ) / 2 < (leftCount n (n - k) : ℝ) / total n) ↔ n - hi ≤ k ∧ k ≤ hi := by
  have he : (chooseSum (n + n + 1) n).1 = total n := by rw [chooseSum_eq]; rfl
  have ht : (0 : ℝ) < total n := by exact_mod_cast total_pos n
  have h1 (j : ℕ) (hj : j ≤ n) (h0 : j ≤ hi) :
      (1 / 20 : ℝ) / 2 < (leftCount n j : ℝ) / total n := by
    have h2 := h.1
    have h3 := leftCount_add_rightCount hj
    rw [he] at h2 h3
    have h4 : total n < 40 * leftCount n j := by
      have := rightCount_mono n h0
      omega
    rw [lt_div_iff₀ ht]
    linarith [show (total n : ℝ) < 40 * leftCount n j by exact_mod_cast h4]
  have h2 (j : ℕ) (hj : j ≤ n) (h0 : hi < j) :
      (leftCount n j : ℝ) / total n < (1 / 20 : ℝ) / 2 := by
    have h3 := h.2.1
    have h4 := leftCount_add_rightCount hj
    rw [he] at h3 h4
    have h5 : 40 * leftCount n j < total n := by
      have := rightCount_mono n (show hi + 1 ≤ j from h0)
      omega
    rw [div_lt_iff₀ ht]
    linarith [show 40 * (leftCount n j : ℝ) < total n by exact_mod_cast h5]
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨Classical.byContradiction fun h0 ↦ (h2 _ (Nat.sub_le n k) (by omega)).not_ge hr.le,
      le_of_not_gt fun h0 ↦ (h2 k hk h0).not_ge hl⟩
  · rintro ⟨hl, hr⟩
    exact ⟨(h1 k hk hr).le, h1 _ (Nat.sub_le n k) (by omega)⟩

end CovarianceLoss.GaussianInterval.TruncatedUrn
