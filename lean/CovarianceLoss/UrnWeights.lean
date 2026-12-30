import CovarianceLoss.UrnCount

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Nat

namespace CovarianceLoss.GaussianInterval.TruncatedUrn

theorem beta_succ_cast (k l : ℕ) :
    beta ((k : ℝ) + 1) ((l : ℝ) + 1) =
      (k ! : ℝ) * (l ! : ℝ) / ((k + l + 1)! : ℝ) := by
  unfold beta
  rw [show (k : ℝ) + 1 + (l + 1) = ((k + l + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

theorem count_probability (k l m j : ℕ) (hj : j ≤ m) :
    (m.choose j : ℝ) * (beta (k + 1 + (j : ℝ)) (l + 1 + ((m - j : ℕ) : ℝ)) /
      beta (k + 1) (l + 1)) =
    ((k + j).choose k : ℝ) * (l + (m - j)).choose l / (k + l + m + 1).choose m := by
  have h₁ : (k : ℝ) + 1 + j = ((k + j : ℕ) : ℝ) + 1 := by push_cast; ring
  have h₂ : (l : ℝ) + 1 + ((m - j : ℕ) : ℝ) = ((l + (m - j) : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_add]; ring
  rw [h₁, h₂, beta_succ_cast, beta_succ_cast, Nat.cast_choose ℝ hj,
    Nat.cast_choose ℝ (show k ≤ k + j by omega),
    Nat.cast_choose ℝ (show l ≤ l + (m - j) by omega),
    Nat.cast_choose ℝ (show m ≤ k + l + m + 1 by omega),
    show k + j + (l + (m - j)) + 1 = k + l + m + 1 by omega,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    show k + l + m + 1 - m = k + l + 1 by omega]
  field_simp

def mass (n k j : ℕ) : ℕ := (k + j).choose k * (n - k + (n - j)).choose (n - k)

def leftCount (n k : ℕ) : ℕ := ∑ j ∈ Finset.range (n - k + 1), mass n k j

def total (n : ℕ) := (n + n + 1).choose n

theorem total_pos (n : ℕ) : 0 < total n :=
  Nat.choose_pos (by omega)

theorem mass_symm (n k j : ℕ) (hk : k ≤ n) (hj : j ≤ n) :
    mass n (n - k) (n - j) = mass n k j := by
  unfold mass
  rw [Nat.sub_sub_self hk, Nat.sub_sub_self hj, mul_comm]

theorem leftCount_eq (n k : ℕ) (hk : k ≤ n) :
    leftCount n k =
      ∑ s ∈ Finset.range (n + 1), s.choose k * (n + n - s).choose (n - k) := by
  have hz : ∑ s ∈ Finset.range k, s.choose k * (n + n - s).choose (n - k) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hs), zero_mul]
  conv_rhs => rw [show n + 1 = k + (n - k + 1) by omega, Finset.sum_range_add, hz, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have := Finset.mem_range.mp hj
  unfold mass
  rw [show n + n - (k + j) = n - k + (n - j) by omega]

theorem leftCount_zero (n : ℕ) : leftCount n 0 = total n := by
  rw [leftCount_eq n 0 (Nat.zero_le _)]
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
  rw [← Finset.sum_range_reflect, total, ← Nat.choose_symm (show n ≤ n + n + 1 by omega),
    show n + n + 1 - n = n + 1 by omega, ← Nat.sum_range_add_choose]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have := Finset.mem_range.mp hj
  rw [show n + n - (n + 1 - 1 - j) = j + n by omega]

theorem leftCount_step (n k : ℕ) (hk : k < n) :
    leftCount n (k + 1) + (n + 1).choose (k + 1) * n.choose k = leftCount n k := by
  have he (t : ℕ) (ht : t ≤ n + 1) :
      (∑ s ∈ Finset.range t, s.choose (k + 1) * (n + n - s).choose (n - (k + 1))) +
        t.choose (k + 1) * (n + n + 1 - t).choose (n - k) =
      ∑ s ∈ Finset.range t, s.choose k * (n + n - s).choose (n - k) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : (n + n + 1 - t).choose (n - k) =
          (n + n - t).choose (n - (k + 1)) + (n + n - t).choose (n - k) := by
        have h := Nat.choose_succ_succ (n + n - t) (n - (k + 1))
        rwa [show (n + n - t).succ = n + n + 1 - t by omega,
          show (n - (k + 1)).succ = n - k by omega] at h
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih (by omega),
        Nat.choose_succ_succ t k, show n + n + 1 - (t + 1) = n + n - t by omega, h1]
      ring
  have h := he (n + 1) le_rfl
  rw [show n + n + 1 - (n + 1) = n by omega, Nat.choose_symm hk.le] at h
  rwa [leftCount_eq n k hk.le, leftCount_eq n (k + 1) hk]

theorem leftCount_complement (n k : ℕ) (hk : k ≤ n) :
    leftCount n k + ∑ i ∈ Finset.range k, (n + 1).choose (i + 1) * n.choose i = total n := by
  induction k with
  | zero => simp [leftCount_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, add_right_comm, leftCount_step n k hk]
    exact ih (by omega)

end CovarianceLoss.GaussianInterval.TruncatedUrn
