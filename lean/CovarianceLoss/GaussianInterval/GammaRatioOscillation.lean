import CovarianceLoss.GaussianInterval.IndependentMaximal
import CovarianceLoss.GaussianInterval.PosteriorLaw















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.Dirichlet

open scoped ENNReal

section Deterministic

 
theorem ratio_block_eq (y : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (s : ℝ) (a r : ℕ)
    (hΓ : ∑ l ∈ range N, y l ≠ 0) :
    (∑ l ∈ range (a + r), y l) / (∑ l ∈ range N, y l) -
        (∑ l ∈ range a, y l) / (∑ l ∈ range N, y l) - r / N =
      (∑ l ∈ range r, (y (a + l) - s / N) - r / N * ∑ l ∈ range N, (y (0 + l) - s / N)) /
        ∑ l ∈ range N, y l := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [sum_range_add, sum_sub_distrib, sum_sub_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul, zero_add]
  rw [eq_div_iff hΓ]
  field_simp
  ring



theorem abs_scaled_ratio_block_lt {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) {K L : ℕ} (hK : 0 < K)
    (hL : 0 < L) {y : ℕ → ℝ} {a r : ℕ} (hr : r ≤ L)
    (h1 : |∑ l ∈ range r, (y (a + l) - s / (K * L : ℕ))| < ε * √s / 4)
    (h2 : |∑ l ∈ range (K * L), (y (0 + l) - s / (K * L : ℕ))| < ε * K * √s / 4)
    (h3 : |∑ l ∈ range (K * L), (y (0 + l) - s / (K * L : ℕ))| < s / 2) :
    |√s * ((∑ l ∈ range (a + r), y l) / (∑ l ∈ range (K * L), y l) -
      (∑ l ∈ range a, y l) / (∑ l ∈ range (K * L), y l) - r / (K * L : ℕ))| < ε := by
  have hN : 0 < K * L := Nat.mul_pos hK hL
  have hN' : (0 : ℝ) < (K * L : ℕ) := by exact_mod_cast hN
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set S := ∑ l ∈ range (K * L), (y (0 + l) - s / (K * L : ℕ)) with hS
  set T := ∑ l ∈ range r, (y (a + l) - s / (K * L : ℕ)) with hT
  set Γ := ∑ l ∈ range (K * L), y l with hΓ
  have h4 : Γ = s + S := by
    rw [hS, sum_sub_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul, zero_add]
    rw [mul_div_cancel₀ _ hN'.ne']
    ring
  have h5 : s / 2 < Γ := by
    have := (abs_lt.1 h3).1
    linarith
  have hΓ0 : 0 < Γ := (half_pos hs).trans h5
  have hq : 0 < √s := Real.sqrt_pos.2 hs
  have h6 : (r : ℝ) / (K * L : ℕ) ≤ 1 / K := by
    rw [div_le_div_iff₀ hN' hK', one_mul]
    push_cast
    have : (r : ℝ) ≤ L := by exact_mod_cast hr
    nlinarith
  have h7 : 0 ≤ (r : ℝ) / (K * L : ℕ) := by positivity
  have h8 : |T - r / (K * L : ℕ) * S| < ε * √s / 2 := by
    have h9 : |(r : ℝ) / (K * L : ℕ) * S| ≤ ε * √s / 4 := by
      rw [abs_mul, abs_of_nonneg h7]
      calc (r : ℝ) / (K * L : ℕ) * |S| ≤ 1 / K * (ε * K * √s / 4) :=
            mul_le_mul h6 h2.le (abs_nonneg _) (by positivity)
        _ = ε * √s / 4 := by field_simp
    calc |T - r / (K * L : ℕ) * S| ≤ |T| + |r / (K * L : ℕ) * S| := abs_sub _ _
      _ < ε * √s / 4 + ε * √s / 4 := add_lt_add_of_lt_of_le h1 h9
      _ = ε * √s / 2 := by ring
  rw [ratio_block_eq y hN s a r hΓ0.ne', abs_mul, abs_div, abs_of_pos hq, abs_of_pos hΓ0,
    ← mul_div_assoc, div_lt_iff₀ hΓ0]
  calc √s * |T - r / (K * L : ℕ) * S| < √s * (ε * √s / 2) := mul_lt_mul_of_pos_left h8 hq
    _ = ε * (s / 2) := by
      have := Real.mul_self_sqrt hs.le
      linear_combination (ε / 2) * this
    _ < ε * Γ := mul_lt_mul_of_pos_left h5 hε

end Deterministic

section Probability

 
theorem oscillation_arith {s ε : ℝ} (hs : 1 ≤ s) (hε : 0 < ε) (hε1 : ε ≤ 1) {K : ℝ} (hK : 1 ≤ K) :
    K * ((3 * (s / K) ^ 2 + 6 * (s / K)) / (ε * √s / 4) ^ 4) +
        ((3 * s ^ 2 + 6 * s) / (ε * K * √s / 4) ^ 4 + (3 * s ^ 2 + 6 * s) / (s / 2) ^ 4) ≤
      4000 * (1 / K + 1 / s) / ε ^ 4 := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have h4 : √s ^ 4 = s ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hs0.le]
  have h5 : K * ((3 * (s / K) ^ 2 + 6 * (s / K)) / (ε * √s / 4) ^ 4) =
      (768 * (1 / K) + 1536 * (1 / s)) / ε ^ 4 := by
    rw [div_pow (ε * √s), mul_pow, h4]
    field_simp
    ring
  have h6 : (3 * s ^ 2 + 6 * s) / (ε * K * √s / 4) ^ 4 =
      (768 + 1536 * (1 / s)) * (1 / K ^ 4) / ε ^ 4 := by
    rw [div_pow, mul_pow, mul_pow, h4]
    field_simp
    ring
  have h7 : (3 * s ^ 2 + 6 * s) / (s / 2) ^ 4 = 48 * (1 / s) ^ 2 + 96 * (1 / s) ^ 3 := by
    field_simp
    ring
  have ha : 0 < 1 / s := by positivity
  have ha1 : 1 / s ≤ 1 := by
    rw [div_le_one hs0]
    exact hs
  have hb : 0 < 1 / K := by positivity
  have hb1 : 1 / K ≤ 1 := by
    rw [div_le_one hK0]
    exact hK
  have hc : 1 / K ^ 4 ≤ 1 / K := by
    rw [← one_div_pow]
    calc (1 / K) ^ 4 = 1 / K * (1 / K) ^ 3 := by ring
      _ ≤ 1 / K * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hb.le hb1) hb.le
      _ = 1 / K := mul_one _
  have hc0 : 0 < 1 / K ^ 4 := by positivity
  have he : 1 ≤ 1 / ε ^ 4 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ hε.le hε1
  have h8 : 48 * (1 / s) ^ 2 + 96 * (1 / s) ^ 3 ≤ 144 * (1 / s) / ε ^ 4 := by
    have h9 : (1 / s) ^ 2 ≤ 1 / s := by nlinarith
    have h10 : (1 / s) ^ 3 ≤ 1 / s := by
      calc (1 / s) ^ 3 = 1 / s * (1 / s) ^ 2 := by ring
        _ ≤ 1 / s * 1 := mul_le_mul_of_nonneg_left (by nlinarith) ha.le
        _ = 1 / s := mul_one _
    calc 48 * (1 / s) ^ 2 + 96 * (1 / s) ^ 3 ≤ 144 * (1 / s) * 1 := by linarith
      _ ≤ 144 * (1 / s) * (1 / ε ^ 4) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 144 * (1 / s) / ε ^ 4 := by ring
  have h9 : (768 + 1536 * (1 / s)) * (1 / K ^ 4) ≤ 768 * (1 / K) + 1536 * (1 / s) := by
    have h10 : 1 / s * (1 / K ^ 4) ≤ 1 / s * 1 :=
      mul_le_mul_of_nonneg_left (hc.trans hb1) ha.le
    nlinarith
  rw [h5, h6, h7]
  calc (768 * (1 / K) + 1536 * (1 / s)) / ε ^ 4 +
        ((768 + 1536 * (1 / s)) * (1 / K ^ 4) / ε ^ 4 + (48 * (1 / s) ^ 2 + 96 * (1 / s) ^ 3)) ≤
        (768 * (1 / K) + 1536 * (1 / s)) / ε ^ 4 +
          ((768 * (1 / K) + 1536 * (1 / s)) / ε ^ 4 + 144 * (1 / s) / ε ^ 4) :=
        add_le_add le_rfl (add_le_add (div_le_div_of_nonneg_right h9 (by positivity)) h8)
    _ = (1536 * (1 / K) + 3216 * (1 / s)) / ε ^ 4 := by ring
    _ ≤ 4000 * (1 / K + 1 / s) / ε ^ 4 :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)

 
theorem gammaSequence_oscillation_le {s ε : ℝ} (hs : 1 ≤ s) (hε : 0 < ε) (hε1 : ε ≤ 1) {K L : ℕ}
    (hK : 0 < K) (hL : 0 < L) :
    gammaSequence (s / (K * L : ℕ)) {y | ∃ j < K, ∃ r ≤ L,
        ε ≤ |√s * ((∑ l ∈ range (j * L + r), y l) / (∑ l ∈ range (K * L), y l) -
          (∑ l ∈ range (j * L), y l) / (∑ l ∈ range (K * L), y l) - r / (K * L : ℕ))|} ≤
      ENNReal.ofReal (4000 * (1 / K + 1 / s) / ε ^ 4) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hK'
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hN' : (0 : ℝ) < (K * L : ℕ) := by exact_mod_cast Nat.mul_pos hK hL
  have hκ : 0 ≤ s / (K * L : ℕ) := by positivity
  have hq : 0 < √s := Real.sqrt_pos.2 hs0
  let A (j : ℕ) : Set (ℕ → ℝ) := {y | ∃ r ≤ L,
    ε * √s / 4 ≤ |∑ l ∈ range r, (y (j * L + l) - s / (K * L : ℕ))|}
  let B : Set (ℕ → ℝ) := {y | ∃ r ≤ K * L,
    ε * K * √s / 4 ≤ |∑ l ∈ range r, (y (0 + l) - s / (K * L : ℕ))|}
  let C : Set (ℕ → ℝ) := {y | ∃ r ≤ K * L,
    s / 2 ≤ |∑ l ∈ range r, (y (0 + l) - s / (K * L : ℕ))|}
  have h1 : {y : ℕ → ℝ | ∃ j < K, ∃ r ≤ L,
      ε ≤ |√s * ((∑ l ∈ range (j * L + r), y l) / (∑ l ∈ range (K * L), y l) -
        (∑ l ∈ range (j * L), y l) / (∑ l ∈ range (K * L), y l) - r / (K * L : ℕ))|} ⊆
      (⋃ j ∈ range K, A j) ∪ (B ∪ C) := by
    rintro y ⟨j, hj, r, hr, hy⟩
    by_contra h2
    simp only [Set.mem_union, Set.mem_iUnion, mem_range, not_or, not_exists] at h2
    obtain ⟨h3, h4, h5⟩ := h2
    refine absurd hy (not_le.2 (abs_scaled_ratio_block_lt hs0 hε hK hL hr ?_ ?_ ?_))
    · exact not_le.1 fun h6 => h3 j hj ⟨r, hr, h6⟩
    · exact not_le.1 fun h6 => h4 ⟨K * L, le_rfl, h6⟩
    · exact not_le.1 fun h6 => h5 ⟨K * L, le_rfl, h6⟩
  have hA (j : ℕ) : gammaSequence (s / (K * L : ℕ)) (A j) ≤
      ENNReal.ofReal ((3 * (s / K) ^ 2 + 6 * (s / K)) / (ε * √s / 4) ^ 4) := by
    have h2 := measure_gammaBlock_le hκ (j * L) L (c := ε * √s / 4) (by positivity)
    have h3 : (L : ℝ) * (s / (K * L : ℕ)) = s / K := by
      push_cast
      field_simp
    rwa [h3] at h2
  have h3 : ((K * L : ℕ) : ℝ) * (s / (K * L : ℕ)) = s := by field_simp
  have hB : gammaSequence (s / (K * L : ℕ)) B ≤
      ENNReal.ofReal ((3 * s ^ 2 + 6 * s) / (ε * K * √s / 4) ^ 4) := by
    have h2 := measure_gammaBlock_le hκ 0 (K * L) (c := ε * K * √s / 4) (by positivity)
    rwa [h3] at h2
  have hC : gammaSequence (s / (K * L : ℕ)) C ≤
      ENNReal.ofReal ((3 * s ^ 2 + 6 * s) / (s / 2) ^ 4) := by
    have h2 := measure_gammaBlock_le hκ 0 (K * L) (c := s / 2) (by positivity)
    rwa [h3] at h2
  have h4 : gammaSequence (s / (K * L : ℕ)) (⋃ j ∈ range K, A j) ≤
      ENNReal.ofReal (K * ((3 * (s / K) ^ 2 + 6 * (s / K)) / (ε * √s / 4) ^ 4)) := by
    refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum fun j _ => hA j).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul hK0.le, ENNReal.ofReal_natCast]
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add h4 ((measure_union_le _ _).trans (add_le_add hB hC))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (oscillation_arith hs hε hε1 hK')

end Probability

end CovarianceLoss.GaussianInterval
