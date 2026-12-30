import CovarianceLoss.GaussianInterval.FiniteCoverage















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology unitInterval

section Law

 
noncomputable def binomialMass (n : ℕ) (p : I) (k : ℤ) : ℝ :=
  (binomial n p).real {j : ℕ | (j : ℤ) = k}

 
noncomputable def binomialCDF (n : ℕ) (p : I) (k : ℤ) : ℝ :=
  (binomial n p).real {j : ℕ | (j : ℤ) ≤ k}

variable (n : ℕ) (p : I)

theorem binomialMass_nonneg (k : ℤ) : 0 ≤ binomialMass n p k := measureReal_nonneg

theorem binomialMass_natCast (k : ℕ) :
    binomialMass n p k = (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
  rw [← binomial_real_singleton, binomialMass]
  congr 1
  ext j
  simp

theorem binomialMass_of_neg {k : ℤ} (hk : k < 0) : binomialMass n p k = 0 := by
  have h : {j : ℕ | (j : ℤ) = k} = ∅ := eq_empty_of_forall_notMem fun j hj => by
    have h1 : (j : ℤ) = k := hj
    omega
  rw [binomialMass, h, measureReal_empty]

theorem binomialMass_of_lt {k : ℤ} (hk : (n : ℤ) < k) : binomialMass n p k = 0 := by
  lift k to ℕ using by omega
  rw [binomialMass_natCast, Nat.choose_eq_zero_of_lt (by exact_mod_cast hk), Nat.cast_zero,
    zero_mul, zero_mul]

theorem binomialCDF_of_neg {k : ℤ} (hk : k < 0) : binomialCDF n p k = 0 := by
  have h : {j : ℕ | (j : ℤ) ≤ k} = ∅ := eq_empty_of_forall_notMem fun j hj => by
    have h1 : (j : ℤ) ≤ k := hj
    omega
  rw [binomialCDF, h, measureReal_empty]

theorem ae_le_binomial : ∀ᵐ j ∂(binomial n p), j ≤ n :=
  ae_le_of_hasLaw_binomial (X := (id : ℕ → ℕ)) (p := p) HasLaw.id

theorem binomialCDF_of_le {k : ℤ} (hk : (n : ℤ) ≤ k) : binomialCDF n p k = 1 := by
  rw [binomialCDF, ← probReal_univ (μ := binomial n p)]
  refine measureReal_congr ?_
  filter_upwards [ae_le_binomial n p] with j hj
  have h1 : (j : ℤ) ≤ k := by omega
  exact iff_of_true h1 trivial

theorem binomialCDF_le_one (k : ℤ) : binomialCDF n p k ≤ 1 := measureReal_le_one

theorem binomialCDF_mono : Monotone (binomialCDF n p) := fun _ _ h =>
  measureReal_mono fun _ hj => le_trans hj h

 
theorem binomialCDF_eq_add (k : ℤ) :
    binomialCDF n p k = binomialCDF n p (k - 1) + binomialMass n p k := by
  have h : {j : ℕ | (j : ℤ) ≤ k} = {j : ℕ | (j : ℤ) ≤ k - 1} ∪ {j : ℕ | (j : ℤ) = k} := by
    ext j
    simp only [mem_ofPred_eq, mem_union]
    omega
  rw [binomialCDF, h, measureReal_union _ MeasurableSet.of_discrete]
  · rfl
  · refine disjoint_left.2 fun j h1 h2 => ?_
    have h3 : (j : ℤ) ≤ k - 1 := h1
    have h4 : (j : ℤ) = k := h2
    omega

 
theorem binomialMass_succ (k : ℤ) : binomialMass (n + 1) p k =
    (1 - (p : ℝ)) * binomialMass n p k + p * binomialMass n p (k - 1) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [binomialMass_of_neg _ _ hk, binomialMass_of_neg _ _ hk,
      binomialMass_of_neg _ _ (by omega : k - 1 < 0), mul_zero, mul_zero, add_zero]
  lift k to ℕ using hk
  cases k with
  | zero =>
    rw [binomialMass_natCast, binomialMass_natCast,
      binomialMass_of_neg _ _ (by simp : ((0 : ℕ) : ℤ) - 1 < 0)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero,
      mul_zero, add_zero]
    ring
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by push_cast; ring, binomialMass_natCast,
      binomialMass_natCast, binomialMass_natCast, Nat.choose_succ_succ, Nat.add_sub_add_right]
    rcases lt_or_ge m n with hm | hm
    · obtain ⟨r, rfl⟩ : ∃ r, n = m + 1 + r := ⟨n - (m + 1), by omega⟩
      rw [show m + 1 + r - m = r + 1 by omega, show m + 1 + r - (m + 1) = r by omega]
      push_cast
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < m + 1)]
      push_cast
      ring

 
theorem binomialCDF_succ (k : ℤ) : binomialCDF (n + 1) p k =
    (1 - (p : ℝ)) * binomialCDF n p k + p * binomialCDF n p (k - 1) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [binomialCDF_of_neg _ _ hk, binomialCDF_of_neg _ _ hk,
      binomialCDF_of_neg _ _ (by omega : k - 1 < 0), mul_zero, mul_zero, add_zero]
  lift k to ℕ using hk
  induction k with
  | zero =>
    have h1 : ((0 : ℕ) : ℤ) - 1 < 0 := by simp
    have h2 := binomialMass_succ n p ((0 : ℕ) : ℤ)
    rw [binomialMass_of_neg _ _ h1] at h2
    rw [binomialCDF_eq_add (n + 1), binomialCDF_eq_add n, binomialCDF_of_neg _ _ h1,
      binomialCDF_of_neg _ _ h1, h2]
    ring
  | succ m ih =>
    have h1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by push_cast; ring
    have h2 := binomialCDF_eq_add n p ((m + 1 : ℕ) : ℤ)
    have h3 := binomialCDF_eq_add n p ((m : ℕ) : ℤ)
    rw [binomialCDF_eq_add (n + 1), binomialMass_succ, h1, ih]
    rw [h1] at h2
    rw [h2, h3]
    ring

 
theorem binomialCDF_succ_eq_sub (k : ℤ) :
    binomialCDF (n + 1) p k = binomialCDF n p k - p * binomialMass n p k := by
  rw [binomialCDF_succ, binomialCDF_eq_add n p k]
  ring

 
theorem binomialCDF_succ_eq_add (k : ℤ) :
    binomialCDF (n + 1) p k = binomialCDF n p (k - 1) + (1 - (p : ℝ)) * binomialMass n p k := by
  rw [binomialCDF_succ, binomialCDF_eq_add n p k]
  ring

 
noncomputable def largestMass : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => binomialMass n p k

theorem binomialMass_le_largestMass (k : ℤ) : binomialMass n p k ≤ largestMass n p := by
  have h (j : ℕ) (hj : j ≤ n) : binomialMass n p j ≤ largestMass n p :=
    Finset.le_sup' (fun k : ℕ => binomialMass n p k) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  rcases lt_or_ge k 0 with hk | hk
  · rw [binomialMass_of_neg _ _ hk]
    exact (binomialMass_nonneg n p _).trans (h 0 (Nat.zero_le n))
  · lift k to ℕ using hk
    rcases lt_or_ge n k with h1 | h1
    · rw [binomialMass_of_lt _ _ (by exact_mod_cast h1)]
      exact (binomialMass_nonneg n p _).trans (h 0 (Nat.zero_le n))
    · exact h k h1

theorem exists_binomialMass_eq_largestMass : ∃ k ≤ n, binomialMass n p k = largestMass n p := by
  obtain ⟨k, h1, h2⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n + 1))
    Finset.nonempty_range_add_one fun k : ℕ => binomialMass n p k
  exact ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 h1), h2.symm⟩

end Law

section Tails

variable {n : ℕ} {p : I}

 
theorem betaMeasure_real_Iic_eq_one_sub (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) {k : ℕ} (hk : k ≤ n) :
    (betaMeasure (k + 1) ((n - k : ℕ) + 1)).real (Iic (p : ℝ)) =
      1 - binomialCDF (n + 1) p k := by
  have h1 (m : ℕ) : ((n + 1).choose (m + 1) : ℝ) * (p : ℝ) ^ (m + 1) * (1 - (p : ℝ)) ^ (n - m) =
      binomialCDF (n + 1) p ((m + 1 : ℕ) : ℤ) - binomialCDF (n + 1) p (m : ℤ) := by
    have h2 := binomialCDF_eq_add (n + 1) p ((m + 1 : ℕ) : ℤ)
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by push_cast; ring, binomialMass_natCast,
      Nat.add_sub_add_right] at h2
    rw [h2]
    ring
  rw [betaMeasure_real_Iic hk hp, Finset.sum_congr rfl fun j _ => h1 j,
    Finset.sum_Ico_sub (fun j : ℕ => binomialCDF (n + 1) p j) (Nat.le_succ_of_le hk),
    binomialCDF_of_le _ _ le_rfl]

 
theorem exists_isLeast_binomialCDF (n : ℕ) (p : I) {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) :
    ∃ L ∈ Icc (0 : ℤ) n, IsLeast {k : ℤ | u ≤ binomialCDF n p k} L := by
  have h2 (k : ℤ) (hk : u ≤ binomialCDF n p k) : 0 ≤ k := by
    by_contra hc
    rw [binomialCDF_of_neg _ _ (not_le.1 hc)] at hk
    exact absurd h0 (not_lt.2 hk)
  have h3 : u ≤ binomialCDF n p n := by rwa [binomialCDF_of_le _ _ le_rfl]
  obtain ⟨L, hL, hmin⟩ := Int.exists_least_of_bdd ⟨0, h2⟩ ⟨_, h3⟩
  exact ⟨L, ⟨h2 L hL, hmin _ h3⟩, hL, fun k hk => hmin k hk⟩



theorem exists_isGreatest_binomialCDF (n : ℕ) (p : I) {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) :
    ∃ U ∈ Icc (-1 : ℤ) (n - 1), IsGreatest {k : ℤ | binomialCDF n p k ≤ v} U := by
  have h2 (k : ℤ) (hk : binomialCDF n p k ≤ v) : k ≤ n - 1 := by
    by_contra hc
    rw [binomialCDF_of_le _ _ (by omega : (n : ℤ) ≤ k)] at hk
    exact absurd h1 (not_lt.2 hk)
  have h3 : binomialCDF n p (-1) ≤ v := by rwa [binomialCDF_of_neg _ _ (by norm_num)]
  obtain ⟨U, hU, hmax⟩ := Int.exists_greatest_of_bdd ⟨_, h2⟩ ⟨_, h3⟩
  exact ⟨U, ⟨hmax _ h3, h2 U hU⟩, hU, fun k hk => hmax k hk⟩

variable {u : ℝ} {L U₀ : ℤ}



theorem sub_one_le_of_isLeast (hu : u < 1 / 2)
    (hL : IsLeast {k : ℤ | u ≤ binomialCDF (n + 1) p k} L)
    (hU : IsGreatest {k : ℤ | binomialCDF (n + 1) p k ≤ 1 - u} U₀) : L - 1 ≤ U₀ := by
  refine hU.2 ?_
  have h1 : binomialCDF (n + 1) p (L - 1) < u := by
    by_contra hc
    have h2 := hL.2 (show L - 1 ∈ {k : ℤ | u ≤ binomialCDF (n + 1) p k} from not_lt.1 hc)
    omega
  exact (h1.trans (by linarith)).le

 
theorem real_accepted_eq_sub (hu : u < 1 / 2)
    (hL : IsLeast {k : ℤ | u ≤ binomialCDF (n + 1) p k} L)
    (hU : IsGreatest {k : ℤ | binomialCDF (n + 1) p k ≤ 1 - u} U₀) :
    (binomial n p).real {k : ℕ | u ≤ binomialCDF (n + 1) p k ∧
      binomialCDF (n + 1) p k ≤ 1 - u} = binomialCDF n p U₀ - binomialCDF n p (L - 1) := by
  have h1 := sub_one_le_of_isLeast hu hL hU
  have h2 : {k : ℕ | u ≤ binomialCDF (n + 1) p k ∧ binomialCDF (n + 1) p k ≤ 1 - u} =
      {k : ℕ | (k : ℤ) ≤ U₀} \ {k : ℕ | (k : ℤ) ≤ L - 1} := by
    ext k
    simp only [mem_ofPred_eq, Set.mem_sdiff, not_le]
    refine and_comm.trans (and_congr ⟨fun h => hU.2 h, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩)
    · exact (binomialCDF_mono _ _ h).trans hU.1
    · have h3 : L ≤ k := hL.2 h
      omega
    · exact (show u ≤ binomialCDF (n + 1) p L from hL.1).trans
        (binomialCDF_mono _ _ (by omega : L ≤ (k : ℤ)))
  rw [h2, measureReal_sdiff (fun k hk => le_trans hk h1) MeasurableSet.of_discrete]
  rfl

 
theorem lower_tail_error (hL : IsLeast {k : ℤ | u ≤ binomialCDF (n + 1) p k} L) :
    -((1 - (p : ℝ)) * binomialMass n p L) ≤ binomialCDF n p (L - 1) - u ∧
      binomialCDF n p (L - 1) - u < p * binomialMass n p (L - 1) := by
  have h1 : u ≤ binomialCDF (n + 1) p L := hL.1
  have h2 : binomialCDF (n + 1) p (L - 1) < u := by
    by_contra hc
    have h2 := hL.2 (show L - 1 ∈ {k : ℤ | u ≤ binomialCDF (n + 1) p k} from not_lt.1 hc)
    omega
  rw [binomialCDF_succ_eq_add] at h1
  rw [binomialCDF_succ_eq_sub] at h2
  constructor <;> linarith

 
theorem upper_tail_error (hU : IsGreatest {k : ℤ | binomialCDF (n + 1) p k ≤ 1 - u} U₀) :
    -(p * binomialMass n p U₀) ≤ 1 - binomialCDF n p U₀ - u ∧
      1 - binomialCDF n p U₀ - u < (1 - (p : ℝ)) * binomialMass n p (U₀ + 1) := by
  have h1 : binomialCDF (n + 1) p U₀ ≤ 1 - u := hU.1
  have h2 : 1 - u < binomialCDF (n + 1) p (U₀ + 1) := by
    by_contra hc
    have h2 := hU.2 (show U₀ + 1 ∈ {k : ℤ | binomialCDF (n + 1) p k ≤ 1 - u} from not_lt.1 hc)
    omega
  rw [binomialCDF_succ_eq_sub] at h1
  rw [binomialCDF_succ_eq_add, add_sub_cancel_right] at h2
  constructor <;> linarith

 
theorem real_accepted_sub_mem (n : ℕ) (p : I) (h0 : 0 < u) (hu : u < 1 / 2) :
    (binomial n p).real {k : ℕ | u ≤ binomialCDF (n + 1) p k ∧
      binomialCDF (n + 1) p k ≤ 1 - u} - (1 - 2 * u) ∈
        Ioc (-largestMass n p) (largestMass n p) := by
  obtain ⟨L, -, hL⟩ := exists_isLeast_binomialCDF (n + 1) p h0 (by linarith)
  obtain ⟨U₀, -, hU⟩ := exists_isGreatest_binomialCDF (n + 1) p (v := 1 - u) (by linarith)
    (by linarith)
  obtain ⟨h1, h2⟩ := lower_tail_error hL
  obtain ⟨h3, h4⟩ := upper_tail_error hU
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.2.2
  have h5 (k : ℤ) := mul_le_mul_of_nonneg_left (binomialMass_le_largestMass n p k) hp0
  have h6 (k : ℤ) := mul_le_mul_of_nonneg_left (binomialMass_le_largestMass n p k) hp1
  rw [real_accepted_eq_sub hu hL hU]
  have h7 := h5 (L - 1)
  have h8 := h5 U₀
  have h9 := h6 L
  have h10 := h6 (U₀ + 1)
  constructor <;> linarith

end Tails

section Coverage

variable {n : ℕ} {p : I} {α m d : ℝ}




noncomputable def matchedCoverage (n : ℕ) (p : I) (m d α : ℝ) : ℝ :=
  (binomial n p).real {k : ℕ | m + d * (p : ℝ) ∈
    equalTailed ((betaMeasure (k + 1) ((n - k : ℕ) + 1)).map fun z => m + d * z) α}

 
theorem mem_equalTailed_iff_binomialCDF (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hd : 0 < d) {k : ℕ} (hk : k ≤ n) : m + d * (p : ℝ) ∈
      equalTailed ((betaMeasure (k + 1) ((n - k : ℕ) + 1)).map fun z => m + d * z) α ↔
        α / 2 ≤ binomialCDF (n + 1) p k ∧ binomialCDF (n + 1) p k ≤ 1 - α / 2 := by
  rw [mem_equalTailed_map_betaMeasure (by positivity) (by positivity) hp hα hd,
    betaMeasure_real_Iic_eq_one_sub hp hk]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem matchedCoverage_eq (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (hd : 0 < d) :
    matchedCoverage n p m d α = (binomial n p).real {k : ℕ |
      α / 2 ≤ binomialCDF (n + 1) p k ∧ binomialCDF (n + 1) p k ≤ 1 - α / 2} := by
  refine measureReal_congr ?_
  filter_upwards [ae_le_binomial n p] with k hk
  exact mem_equalTailed_iff_binomialCDF hp hα hd hk

 
theorem matchedCoverage_sub_mem (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hd : 0 < d) : matchedCoverage n p m d α - (1 - α) ∈
      Ioc (-largestMass n p) (largestMass n p) := by
  have h := real_accepted_sub_mem n p (u := α / 2) (by linarith [hα.1]) (by linarith [hα.2])
  rwa [← matchedCoverage_eq (m := m) hp hα hd, mul_div_cancel₀ _ two_ne_zero] at h

end Coverage

end CovarianceLoss.GaussianInterval
