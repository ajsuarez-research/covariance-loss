import CovarianceLoss.GaussianInterval.LargestMass














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology unitInterval

theorem choose_lt_middle {j k : ℕ} (hk : k ≠ j) : (2 * j).choose k < (2 * j).choose j := by
  have h1 (r : ℕ) (hr : r < j) : (2 * j).choose r < (2 * j).choose j := by
    have h2 := Nat.choose_succ_right_eq (2 * j) r
    have h3 : 0 < (2 * j).choose r := Nat.choose_pos (by omega)
    have h4 : (2 * j).choose r * (r + 1) < (2 * j).choose r * (2 * j - r) :=
      Nat.mul_lt_mul_of_pos_left (by omega) h3
    rw [← h2] at h4
    have h5 := Nat.choose_le_middle (r + 1) (2 * j)
    rw [Nat.mul_div_cancel_left j two_pos] at h5
    exact (Nat.lt_of_mul_lt_mul_right h4).trans_le h5
  rcases lt_or_gt_of_ne hk with h | h
  · exact h1 k h
  · rcases le_or_gt k (2 * j) with h2 | h2
    · rw [← Nat.choose_symm h2]
      exact h1 _ (by omega)
    · rw [Nat.choose_eq_zero_of_lt h2]
      exact Nat.choose_pos (by omega)

section Fair

variable {p : I}

theorem binomialMass_half (hp : (p : ℝ) = 1 / 2) {n k : ℕ} (hk : k ≤ n) :
    binomialMass n p k = (n.choose k : ℝ) / 2 ^ n := by
  rw [binomialMass_natCast, hp, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' hk, one_div, inv_pow, div_eq_mul_inv]

theorem binomialMass_pos (hp : (p : ℝ) = 1 / 2) {n k : ℕ} (hk : k ≤ n) :
    0 < binomialMass n p k := by
  rw [binomialMass_half hp hk]
  have h := Nat.choose_pos hk
  positivity

theorem binomialCDF_natCast (n : ℕ) (p : I) (k : ℕ) :
    binomialCDF n p k = ∑ i ∈ Finset.range (k + 1), binomialMass n p i := by
  induction k with
  | zero =>
    rw [binomialCDF_eq_add, binomialCDF_of_neg _ _ (by simp), zero_add, Finset.sum_range_one]
  | succ m ih =>
    rw [binomialCDF_eq_add, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by push_cast; ring, ih,
      Finset.sum_range_succ _ (m + 1)]

 
theorem binomialCDF_odd_half (hp : (p : ℝ) = 1 / 2) (j : ℕ) :
    binomialCDF (2 * j + 1) p j = 1 / 2 := by
  have h1 : ∀ i ∈ Finset.range (j + 1), binomialMass (2 * j + 1) p i =
      ((2 * j + 1).choose i : ℝ) / 2 ^ (2 * j + 1) := fun i hi =>
    binomialMass_half hp (by have := Finset.mem_range.1 hi; omega)
  have h2 : (∑ i ∈ Finset.range (j + 1), ((2 * j + 1).choose i : ℝ)) = 4 ^ j := by
    exact_mod_cast Nat.sum_range_choose_halfway j
  rw [binomialCDF_natCast, Finset.sum_congr rfl h1, ← Finset.sum_div, h2, pow_succ, pow_mul,
    show (2 : ℝ) ^ 2 = 4 by norm_num]
  field_simp

section Even

variable (hp : (p : ℝ) = 1 / 2) (j : ℕ)
include hp

theorem binomialMass_even_lt {k : ℤ} (hk : k ≠ j) :
    binomialMass (2 * j) p k < binomialMass (2 * j) p j := by
  have h0 : 0 < binomialMass (2 * j) p j := binomialMass_pos hp (by omega)
  rcases lt_or_ge k 0 with h | h
  · rwa [binomialMass_of_neg _ _ h]
  lift k to ℕ using h
  rcases lt_or_ge (2 * j) k with h1 | h1
  · rwa [binomialMass_of_lt _ _ (by exact_mod_cast h1)]
  · rw [binomialMass_half hp h1, binomialMass_half hp (by omega : j ≤ 2 * j)]
    have h2 : ((2 * j).choose k : ℝ) < (2 * j).choose j := by
      exact_mod_cast choose_lt_middle fun h => hk (by rw [h])
    gcongr

 
theorem largestMass_even : largestMass (2 * j) p = binomialMass (2 * j) p j := by
  refine le_antisymm ?_ (binomialMass_le_largestMass _ _ _)
  obtain ⟨k, -, hk⟩ := exists_binomialMass_eq_largestMass (2 * j) p
  rw [← hk]
  rcases eq_or_ne (k : ℤ) j with h | h
  · rw [h]
  · exact (binomialMass_even_lt hp j h).le

 
theorem binomialCDF_even_pred :
    binomialCDF (2 * j) p (j - 1) = 1 / 2 - largestMass (2 * j) p / 2 := by
  have h := binomialCDF_succ_eq_add (2 * j) p j
  rw [binomialCDF_odd_half hp, hp] at h
  rw [largestMass_even hp]
  linarith

theorem binomialCDF_even_mode :
    binomialCDF (2 * j) p j = 1 / 2 + largestMass (2 * j) p / 2 := by
  have h := binomialCDF_succ_eq_sub (2 * j) p j
  rw [binomialCDF_odd_half hp, hp] at h
  rw [largestMass_even hp]
  linarith

 
theorem binomialCDF_even_succ : binomialCDF (2 * j + 1) p (j + 1) =
    1 - binomialCDF (2 * j + 1) p (j - 1) := by
  have h1 := binomialCDF_succ_eq_add (2 * j) p (j + 1)
  have h2 := binomialCDF_succ_eq_sub (2 * j) p (j - 1)
  have h3 : binomialMass (2 * j) p (j + 1) = binomialMass (2 * j) p (j - 1) := by
    cases j with
    | zero =>
      rw [binomialMass_of_lt _ _ (by simp), binomialMass_of_neg _ _ (by simp)]
    | succ m =>
      rw [show ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
        show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by push_cast; ring,
        binomialMass_half hp (by omega), binomialMass_half hp (by omega),
        ← Nat.choose_symm (by omega : m ≤ 2 * (m + 1)),
        show 2 * (m + 1) - m = m + 2 by omega]
  rw [add_sub_cancel_right, binomialCDF_even_mode hp, hp, h3] at h1
  rw [binomialCDF_even_pred hp, hp] at h2
  linarith



theorem real_accepted_even {u : ℝ} (h1 : binomialCDF (2 * j + 1) p (j - 1) < u) (h2 : u < 1 / 2) :
    (binomial (2 * j) p).real {k : ℕ | u ≤ binomialCDF (2 * j + 1) p k ∧
      binomialCDF (2 * j + 1) p k ≤ 1 - u} = largestMass (2 * j) p := by
  have h3 := binomialCDF_odd_half hp j
  have hL : IsLeast {k : ℤ | u ≤ binomialCDF (2 * j + 1) p k} j := by
    refine ⟨(h2.trans_eq h3.symm).le, fun k hk => ?_⟩
    by_contra hc
    exact absurd (h1.trans_le hk) (not_lt.2 (binomialCDF_mono _ _ (by omega)))
  have hU : IsGreatest {k : ℤ | binomialCDF (2 * j + 1) p k ≤ 1 - u} j := by
    refine ⟨h3.trans_le (by linarith), fun k hk => ?_⟩
    by_contra hc
    have h4 := (binomialCDF_mono (2 * j + 1) p (by omega : (j : ℤ) + 1 ≤ k)).trans hk
    rw [binomialCDF_even_succ hp] at h4
    linarith
  rw [real_accepted_eq_sub h2 hL hU, binomialCDF_even_mode hp, binomialCDF_even_pred hp]
  ring

 
theorem real_accepted_even_lt {u : ℝ} (h0 : 0 < u) (h2 : u < 1 / 2) :
    (binomial (2 * j) p).real {k : ℕ | u ≤ binomialCDF (2 * j + 1) p k ∧
      binomialCDF (2 * j + 1) p k ≤ 1 - u} - (1 - 2 * u) < largestMass (2 * j) p := by
  obtain ⟨L, -, hL⟩ := exists_isLeast_binomialCDF (2 * j + 1) p h0 (by linarith)
  obtain ⟨U₀, -, hU⟩ := exists_isGreatest_binomialCDF (2 * j + 1) p (v := 1 - u) (by linarith)
    (by linarith)
  have h3 := (lower_tail_error hL).1
  have h4 := (upper_tail_error hU).1
  have h5 := binomialMass_le_largestMass (2 * j) p U₀
  rw [real_accepted_eq_sub h2 hL hU]
  rw [hp] at h3 h4
  rcases eq_or_ne L j with h | h
  · rw [h, binomialCDF_even_pred hp]
    linarith
  · have h6 := binomialMass_even_lt hp j h
    rw [← largestMass_even hp] at h6
    linarith

end Even

section Odd

variable (hp : (p : ℝ) = 1 / 2) (j : ℕ)
include hp

theorem binomialMass_odd_eq :
    binomialMass (2 * j + 1) p (j + 1) = binomialMass (2 * j + 1) p j := by
  rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring, binomialMass_half hp (by omega),
    binomialMass_half hp (by omega), Nat.choose_symm_half]

 
theorem largestMass_odd : largestMass (2 * j + 1) p = binomialMass (2 * j + 1) p j := by
  refine le_antisymm ?_ (binomialMass_le_largestMass _ _ _)
  obtain ⟨k, hk, h⟩ := exists_binomialMass_eq_largestMass (2 * j + 1) p
  rw [← h, binomialMass_half hp hk, binomialMass_half hp (by omega)]
  have h1 := Nat.choose_le_middle k (2 * j + 1)
  rw [show (2 * j + 1) / 2 = j by omega] at h1
  have h2 : ((2 * j + 1).choose k : ℝ) ≤ (2 * j + 1).choose j := by exact_mod_cast h1
  gcongr

theorem largestMass_odd_pos : 0 < largestMass (2 * j + 1) p := by
  rw [largestMass_odd hp]
  exact binomialMass_pos hp (by omega)

 
theorem binomialCDF_odd_mode :
    binomialCDF (2 * j + 2) p j = (1 - largestMass (2 * j + 1) p) / 2 := by
  have h := binomialCDF_succ_eq_sub (2 * j + 1) p j
  rw [binomialCDF_odd_half hp, hp, ← largestMass_odd hp] at h
  rw [h]
  ring

 
theorem binomialCDF_odd_mode_succ :
    binomialCDF (2 * j + 2) p (j + 1) = (1 + largestMass (2 * j + 1) p) / 2 := by
  have h := binomialCDF_succ_eq_add (2 * j + 1) p (j + 1)
  rw [add_sub_cancel_right, binomialCDF_odd_half hp, hp, binomialMass_odd_eq hp,
    ← largestMass_odd hp] at h
  rw [h]
  ring

theorem largestMass_odd_le_half : largestMass (2 * j + 1) p ≤ 1 / 2 := by
  have h1 := binomialCDF_eq_add (2 * j + 1) p (j + 1)
  have h2 := binomialCDF_le_one (2 * j + 1) p (j + 1)
  rw [add_sub_cancel_right, binomialCDF_odd_half hp, binomialMass_odd_eq hp,
    ← largestMass_odd hp] at h1
  linarith

 
theorem real_accepted_odd_tie :
    (binomial (2 * j + 1) p).real {k : ℕ |
      (1 - largestMass (2 * j + 1) p) / 2 ≤ binomialCDF (2 * j + 2) p k ∧
        binomialCDF (2 * j + 2) p k ≤ 1 - (1 - largestMass (2 * j + 1) p) / 2} =
      2 * largestMass (2 * j + 1) p := by
  have h0 := largestMass_odd_pos hp j
  have hL : IsLeast {k : ℤ | (1 - largestMass (2 * j + 1) p) / 2 ≤
      binomialCDF (2 * j + 1 + 1) p k} j := by
    refine ⟨(binomialCDF_odd_mode hp j).ge, fun k hk => ?_⟩
    by_contra hc
    have h1 := binomialCDF_eq_add (2 * j + 2) p j
    have h2 : 0 < binomialMass (2 * j + 2) p j := binomialMass_pos hp (by omega)
    have h3 := (show _ ≤ binomialCDF (2 * j + 2) p k from hk).trans
      (binomialCDF_mono (2 * j + 2) p (by omega : k ≤ (j : ℤ) - 1))
    rw [binomialCDF_odd_mode hp] at h1
    linarith
  have hU : IsGreatest {k : ℤ | binomialCDF (2 * j + 1 + 1) p k ≤
      1 - (1 - largestMass (2 * j + 1) p) / 2} (j + 1) := by
    refine ⟨(binomialCDF_odd_mode_succ hp j).trans_le (by linarith), fun k hk => ?_⟩
    by_contra hc
    have h1 := binomialCDF_eq_add (2 * j + 2) p ((j + 2 : ℕ) : ℤ)
    have h2 : 0 < binomialMass (2 * j + 2) p ((j + 2 : ℕ) : ℤ) := binomialMass_pos hp (by omega)
    have h3 := (binomialCDF_mono (2 * j + 2) p (by push_cast; omega : ((j + 2 : ℕ) : ℤ) ≤ k)).trans
      (show binomialCDF (2 * j + 2) p k ≤ _ from hk)
    rw [show ((j + 2 : ℕ) : ℤ) - 1 = j + 1 by push_cast; ring, binomialCDF_odd_mode_succ hp] at h1
    linarith
  have h4 := binomialCDF_eq_add (2 * j + 1) p (j + 1)
  have h5 := binomialCDF_eq_add (2 * j + 1) p j
  rw [add_sub_cancel_right, binomialMass_odd_eq hp, ← largestMass_odd hp] at h4
  rw [← largestMass_odd hp] at h5
  rw [real_accepted_eq_sub (by linarith) hL hU, h4]
  linarith

 
theorem real_accepted_odd_empty {u : ℝ} (h1 : (1 - largestMass (2 * j + 1) p) / 2 < u)
    (h2 : u < 1 / 2) : (binomial (2 * j + 1) p).real {k : ℕ |
      u ≤ binomialCDF (2 * j + 2) p k ∧ binomialCDF (2 * j + 2) p k ≤ 1 - u} = 0 := by
  have h3 := binomialCDF_odd_mode hp j
  have h4 := binomialCDF_odd_mode_succ hp j
  have h0 := largestMass_odd_pos hp j
  have hL : IsLeast {k : ℤ | u ≤ binomialCDF (2 * j + 1 + 1) p k} (j + 1) := by
    refine ⟨le_trans (by linarith) h4.ge, fun k hk => ?_⟩
    by_contra hc
    have h5 := (show u ≤ binomialCDF (2 * j + 2) p k from hk).trans
      (binomialCDF_mono (2 * j + 2) p (by omega : k ≤ (j : ℤ)))
    linarith
  have hU : IsGreatest {k : ℤ | binomialCDF (2 * j + 1 + 1) p k ≤ 1 - u} j := by
    refine ⟨h3.trans_le (by linarith), fun k hk => ?_⟩
    by_contra hc
    have h5 := (binomialCDF_mono (2 * j + 2) p (by omega : (j : ℤ) + 1 ≤ k)).trans
      (show binomialCDF (2 * j + 2) p k ≤ _ from hk)
    linarith
  rw [real_accepted_eq_sub h2 hL hU, add_sub_cancel_right, sub_self]

end Odd

end Fair

end CovarianceLoss.GaussianInterval
