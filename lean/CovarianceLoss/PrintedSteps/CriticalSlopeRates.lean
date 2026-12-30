import CovarianceLoss.PrintedSteps.CriticalSlope






















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.Intervention CovarianceLoss.SpectralCollapse
open scoped Topology

section Pointwise

variable {t c q : ℝ}

 
theorem excess_le (h0 : 1 / 2 ≤ c) (hc : c - 1 / 2 ≤ |q|) :
    0 ≤ (2 * c - 1) * q ^ 2 ∧ (2 * c - 1) * q ^ 2 ≤ 2 * |q| ^ 3 := by
  rw [← sq_abs q]
  refine ⟨mul_nonneg (by linarith) (sq_nonneg _), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg |q|)]

 
theorem gain_sq_le (h0 : 1 / 2 ≤ c) (h1 : c ≤ 1) (hq : |q| ≤ 1) (hc : c - 1 / 2 ≤ |q|) :
    0 ≤ c ^ 2 * (1 + q ^ 2) - 1 / 4 ∧ c ^ 2 * (1 + q ^ 2) - 1 / 4 ≤ 3 * |q| := by
  rw [← sq_abs q]
  have hz := abs_nonneg q
  have h2 : c ^ 2 - 1 / 4 ≤ 3 / 2 * |q| := by nlinarith
  have h3 : c ^ 2 * |q| ^ 2 ≤ |q| := by
    have h4 : c ^ 2 ≤ 1 := pow_le_one₀ (by linarith) h1
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg |q|)]
  constructor
  · nlinarith [sq_nonneg (c * |q|)]
  · nlinarith

 
theorem abs_remainder_le_cubic (ht : 0 ≤ t) (h0 : 1 / 2 ≤ c) (h1 : c ≤ 1) (hq : |q| ≤ 1)
    (hc : c - 1 / 2 ≤ |q|) :
    |(1 - 2 * c) * q ^ 2 + c ^ 2 * (1 + q ^ 2) / (t + 1) - 1 / 4 / (t + 1)| ≤
      2 * |q| ^ 3 + 3 * |q| / (t + 1) := by
  have ht1 : 0 < t + 1 := by positivity
  obtain ⟨h2, h3⟩ := excess_le h0 hc
  obtain ⟨h4, h5⟩ := gain_sq_le h0 h1 hq hc
  have h6 := div_nonneg h4 ht1.le
  have h7 := div_le_div_of_nonneg_right h5 ht1.le
  have h8 : (1 - 2 * c) * q ^ 2 + c ^ 2 * (1 + q ^ 2) / (t + 1) - 1 / 4 / (t + 1) =
      -((2 * c - 1) * q ^ 2) + (c ^ 2 * (1 + q ^ 2) - 1 / 4) / (t + 1) := by ring
  have h9 : 0 ≤ 2 * |q| ^ 3 := by positivity
  have h10 : 0 ≤ 3 * |q| / (t + 1) := by positivity
  rw [h8, abs_le]
  constructor <;> linarith

end Pointwise

section Logarithm

 
theorem log_add_two_bounds (n : ℕ) : 0 < Real.log (n + 2) ∧
    1 ≤ (Real.log 2)⁻¹ * Real.log (n + 2) ∧
      1 + Real.log n ≤ ((Real.log 2)⁻¹ + 1) * Real.log (n + 2) := by
  have h0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : Real.log 2 ≤ Real.log (n + 2) := Real.log_le_log two_pos (by linarith)
  have h2 : 1 ≤ (Real.log 2)⁻¹ * Real.log (n + 2) := by
    rw [← inv_mul_cancel₀ h0.ne']
    exact mul_le_mul_of_nonneg_left h1 (inv_pos.2 h0).le
  have h3 : Real.log n ≤ Real.log (n + 2) := by
    rcases hn.eq_or_lt with h | h
    · rw [← h, Real.log_zero]
      exact h0.le.trans (by rw [h]; exact h1)
    · exact Real.log_le_log h (by linarith)
  refine ⟨h0.trans_le h1, h2, ?_⟩
  rw [add_mul, one_mul]
  exact add_le_add h2 h3

theorem log_add_two_mono {i n : ℕ} (h : i ≤ n) : Real.log (i + 2) ≤ Real.log (n + 2) := by
  have h1 : (i : ℝ) ≤ n := by exact_mod_cast h
  exact Real.log_le_log (by positivity) (by linarith)

end Logarithm

section Rates

variable {L a : ℝ} (hL : 0 ≤ L) (Q₀ : Measure Bool) [IsProbabilityMeasure Q₀] (ha : 0 < a)

 
theorem secondMoment_succ_le (n : ℕ) :
    (a + n + 1) * secondMoment hL Q₀ ha.le (n + 1) ≤
      (a + n) * secondMoment hL Q₀ ha.le n + 2 / (a + n + 1) := by
  have h1 := integral_mono (integrable_samplePrefix n fun x => secondRemainder hL Q₀ ha.le n x)
    (integrable_const (2 / (a + n + 1))) fun ω =>
      remainder_le (by positivity : 0 ≤ a + n)
        (half_le_criticalGain hL Q₀ ha.le n (samplePrefix n ω))
        (criticalGain_le_one hL Q₀ ha.le n (samplePrefix n ω))
        (abs_criticalMean_le hL Q₀ ha.le n (samplePrefix n ω))
  rw [integral_const, probReal_univ, one_smul] at h1
  rw [secondMoment_succ hL Q₀ ha.le n]
  exact add_le_add le_rfl h1

 
theorem mul_secondMoment_le (n : ℕ) :
    (a + n) * secondMoment hL Q₀ ha.le n ≤ a + 2 * (1 + Real.log n) := by
  have h1 : ∀ n : ℕ, (a + n) * secondMoment hL Q₀ ha.le n ≤
      a + 2 * ∑ i ∈ range n, (a + i + 1)⁻¹ := fun n => by
    induction n with
    | zero =>
      simpa using mul_le_of_le_one_right ha.le (secondMoment_le_one hL Q₀ ha.le 0)
    | succ n ih =>
      have h2 := secondMoment_succ_le hL Q₀ ha n
      rw [sum_range_succ, mul_add, Nat.cast_succ, ← add_assoc a (n : ℝ) 1]
      rw [div_eq_mul_inv] at h2
      linarith
  have h2 := sum_le_one_add_log ha.le n
  linarith [h1 n]

 
theorem exists_secondMoment_le_log : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
    secondMoment hL Q₀ ha.le n ≤ A * (Real.log (n + 2) / (a + n)) := by
  have h0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨a * (Real.log 2)⁻¹ + 2 * ((Real.log 2)⁻¹ + 1), by positivity, fun n => ?_⟩
  have ht : 0 < a + n := by positivity
  obtain ⟨-, h1, h2⟩ := log_add_two_bounds n
  have h3 := mul_le_mul_of_nonneg_left h1 ha.le
  rw [← mul_div_assoc, le_div_iff₀ ht]
  linarith [mul_secondMoment_le hL Q₀ ha n]

 
theorem exists_fourthMoment_le_log : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
    fourthMoment hL Q₀ ha.le n ≤ B * (Real.log (n + 2) / (a + n)) ^ 2 := by
  obtain ⟨A, hA0, hA⟩ := exists_secondMoment_le_log hL Q₀ ha
  have h0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set κ := (Real.log 2)⁻¹ with hκ
  have hκ0 : 0 < κ := inv_pos.2 h0
  have hC : 0 ≤ 7 * (A * ((a + 1) / a)) := by positivity
  have h1 : ∀ n : ℕ, (a + n) ^ 2 * fourthMoment hL Q₀ ha.le n ≤ a ^ 2 +
      ∑ i ∈ range n, (7 * secondMoment hL Q₀ ha.le i + 1 / (a + i + 1) ^ 2) := fun n => by
    induction n with
    | zero =>
      simpa using mul_le_of_le_one_right (sq_nonneg a) (fourthMoment_le_one hL Q₀ ha.le 0)
    | succ n ih =>
      have h2 := fourthMoment_succ_le hL Q₀ ha.le n
      rw [sum_range_succ, Nat.cast_succ, ← add_assoc a (n : ℝ) 1]
      linarith
  refine ⟨a ^ 2 * κ ^ 2 + (7 * (A * ((a + 1) / a)) * (κ + 1) + (κ + 1) * κ), by positivity,
    fun n => ?_⟩
  have ht : 0 < a + n := by positivity
  obtain ⟨h2, h3, h4⟩ := log_add_two_bounds n
  set l := Real.log (n + 2) with hl
  have h5 : ∑ i ∈ range n, (7 * secondMoment hL Q₀ ha.le i + 1 / (a + i + 1) ^ 2) ≤
      ∑ i ∈ range n, (7 * (A * ((a + 1) / a)) * l + 1) * (a + i + 1)⁻¹ := by
    refine sum_le_sum fun i hi => ?_
    have hti : 0 < a + i := by positivity
    have g1 : Real.log (i + 2) ≤ l := log_add_two_mono (mem_range.1 hi).le
    have g2 : (a + i)⁻¹ ≤ (a + 1) / a * (a + i + 1)⁻¹ := by
      rw [inv_eq_one_div, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, div_le_div_iff₀ hti
        (by positivity)]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      nlinarith
    have g3 : secondMoment hL Q₀ ha.le i ≤ A * (l * ((a + 1) / a * (a + i + 1)⁻¹)) := by
      refine (hA i).trans (mul_le_mul_of_nonneg_left ?_ hA0)
      rw [div_eq_mul_inv]
      exact mul_le_mul g1 g2 (inv_pos.2 hti).le h2.le
    have g4 : 1 / (a + i + 1) ^ 2 ≤ (a + i + 1)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by nlinarith)
    refine (add_le_add (mul_le_mul_of_nonneg_left g3 (by norm_num : (0 : ℝ) ≤ 7)) g4).trans_eq ?_
    ring
  have h6 := sum_le_one_add_log ha.le n
  rw [← mul_sum] at h5
  have h7 : 0 ≤ 7 * (A * ((a + 1) / a)) * l + 1 := by positivity
  have h8 := h5.trans (mul_le_mul_of_nonneg_left (h6.trans h4) h7)
  have h9 : a ^ 2 ≤ a ^ 2 * κ ^ 2 * l ^ 2 := by
    have := one_le_pow₀ (n := 2) h3
    rw [mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg a) this
  have h10 : (κ + 1) * l ≤ (κ + 1) * κ * l ^ 2 := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (κ + 1) * l)
    rw [mul_one] at this
    refine this.trans_eq ?_
    ring
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have h11 := h1 n
  nlinarith

end Rates

section Hoelder

variable {L a : ℝ} (hL : 0 ≤ L) (Q₀ : Measure Bool) [IsProbabilityMeasure Q₀] (ha : 0 ≤ a)

 
noncomputable def firstMoment (n : ℕ) : ℝ :=
  ∫ ω, |criticalMean hL Q₀ ha n (samplePrefix n ω)| ∂coinLaw

 
noncomputable def thirdMoment (n : ℕ) : ℝ :=
  ∫ ω, |criticalMean hL Q₀ ha n (samplePrefix n ω)| ^ 3 ∂coinLaw

theorem firstMoment_nonneg (n : ℕ) : 0 ≤ firstMoment hL Q₀ ha n :=
  integral_nonneg fun _ => abs_nonneg _

theorem thirdMoment_nonneg (n : ℕ) : 0 ≤ thirdMoment hL Q₀ ha n :=
  integral_nonneg fun _ => pow_nonneg (abs_nonneg _) 3

 
theorem integral_rpow_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) {g : (Fin n → Bool) → ℝ}
    (hg : ∀ x, 0 ≤ g x) :
    ∫ ω, g (samplePrefix n ω) ^ p ∂coinLaw ≤ (∫ ω, g (samplePrefix n ω) ∂coinLaw) ^ p :=
  (Real.concaveOn_rpow hp0 hp1).le_map_integral
    (Real.continuous_rpow_const hp0).continuousOn isClosed_Ici
    (ae_of_all _ fun ω => hg (samplePrefix n ω)) (integrable_samplePrefix n g)
    (integrable_samplePrefix n fun x => g x ^ p)

 
theorem thirdMoment_le (n : ℕ) :
    thirdMoment hL Q₀ ha n ≤ fourthMoment hL Q₀ ha n ^ (3 / 4 : ℝ) := by
  have h1 (z : ℝ) : (z ^ 4) ^ (3 / 4 : ℝ) = |z| ^ 3 := by
    have h2 : z ^ 4 = |z| ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact ((even_two_mul 2).pow_abs z).symm
    rw [h2, ← Real.rpow_mul (abs_nonneg z), ← Real.rpow_natCast]
    norm_num
  have h3 := integral_rpow_le (p := 3 / 4) (by norm_num) (by norm_num) n
    (g := fun x => criticalMean hL Q₀ ha n x ^ 4) fun x => by positivity
  simp only [h1] at h3
  exact h3

 
theorem firstMoment_le (n : ℕ) :
    firstMoment hL Q₀ ha n ≤ secondMoment hL Q₀ ha n ^ (1 / 2 : ℝ) := by
  have h3 := integral_rpow_le (p := 1 / 2) (by norm_num) (by norm_num) n
    (g := fun x => criticalMean hL Q₀ ha n x ^ 2) fun x => sq_nonneg _
  simp only [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs] at h3 ⊢
  exact h3



theorem abs_secondMoment_step_sub_le (hL1 : L ≤ 1) (n : ℕ) :
    |(a + n + 1) * secondMoment hL Q₀ ha (n + 1) - (a + n) * secondMoment hL Q₀ ha n -
        1 / 4 / (a + n + 1)| ≤
      2 * thirdMoment hL Q₀ ha n + 3 * firstMoment hL Q₀ ha n / (a + n + 1) := by
  have hr := integrable_samplePrefix n fun x => secondRemainder hL Q₀ ha n x
  have h3 := integrable_samplePrefix n fun x => 2 * |criticalMean hL Q₀ ha n x| ^ 3
  have h1 := integrable_samplePrefix n fun x => 3 * |criticalMean hL Q₀ ha n x| / (a + n + 1)
  have h4 : (a + n + 1) * secondMoment hL Q₀ ha (n + 1) - (a + n) * secondMoment hL Q₀ ha n -
      1 / 4 / (a + n + 1) =
        ∫ ω, (secondRemainder hL Q₀ ha n (samplePrefix n ω) - 1 / 4 / (a + n + 1)) ∂coinLaw := by
    rw [secondMoment_succ hL Q₀ ha n, integral_sub hr (integrable_const _), integral_const,
      probReal_univ, one_smul]
    ring
  have h5 : 2 * thirdMoment hL Q₀ ha n + 3 * firstMoment hL Q₀ ha n / (a + n + 1) =
      ∫ ω, (2 * |criticalMean hL Q₀ ha n (samplePrefix n ω)| ^ 3 +
        3 * |criticalMean hL Q₀ ha n (samplePrefix n ω)| / (a + n + 1)) ∂coinLaw := by
    rw [integral_add h3 h1, integral_const_mul, integral_div, integral_const_mul, thirdMoment,
      firstMoment]
  rw [h4, h5]
  refine abs_integral_le_integral_abs.trans (integral_mono (hr.sub (integrable_const _)).abs
    (h3.add h1) fun ω => ?_)
  exact abs_remainder_le_cubic (by positivity : 0 ≤ a + n)
    (half_le_criticalGain hL Q₀ ha n (samplePrefix n ω))
    (criticalGain_le_one hL Q₀ ha n (samplePrefix n ω))
    (abs_criticalMean_le hL Q₀ ha n (samplePrefix n ω))
    (criticalGain_sub_half_le hL Q₀ ha hL1 n (samplePrefix n ω))

end Hoelder

section Summability

variable {L a : ℝ} (hL : 0 ≤ L) (Q₀ : Measure Bool) [IsProbabilityMeasure Q₀] (ha : 0 < a)

 
theorem summable_shifted_rpow (ha : 0 < a) {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ => (a + n) ^ (-s) := by
  refine ((Real.summable_one_div_nat_add_rpow a s).2 hs).congr fun n => ?_
  have ht : 0 < a + n := by positivity
  rw [add_comm (n : ℝ) a, abs_of_pos ht, Real.rpow_neg ht.le, one_div]

 
theorem summable_thirdMoment : Summable (thirdMoment hL Q₀ ha.le) := by
  obtain ⟨B, hB0, hB⟩ := exists_fourthMoment_le hL Q₀ ha
  refine Summable.of_nonneg_of_le (thirdMoment_nonneg hL Q₀ ha.le) (fun n => ?_)
    ((summable_shifted_rpow ha (s := 21 / 16) (by norm_num)).mul_left (B ^ (3 / 4 : ℝ)))
  have ht : 0 < a + n := by positivity
  have h1 : fourthMoment hL Q₀ ha.le n ≤ B * (a + n) ^ (-(7 / 4) : ℝ) := by
    have h2 : (a + n) ^ (1 / 4 : ℝ) = (a + n) ^ (-(7 / 4) : ℝ) * (a + n) ^ 2 := by
      rw [← Real.rpow_natCast (a + n) 2, ← Real.rpow_add ht]
      norm_num
    have h3 := hB n
    rw [h2, ← mul_assoc, mul_comm ((a + n) ^ 2)] at h3
    exact le_of_mul_le_mul_right h3 (by positivity)
  refine (thirdMoment_le hL Q₀ ha.le n).trans ((Real.rpow_le_rpow
    (integral_nonneg fun ω => by positivity) h1 (by norm_num)).trans_eq ?_)
  rw [Real.mul_rpow hB0 (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
  norm_num

 
theorem summable_firstMoment :
    Summable fun n : ℕ => firstMoment hL Q₀ ha.le n / (a + n + 1) := by
  obtain ⟨A, hA0, hA⟩ := exists_secondMoment_le hL Q₀ ha
  refine Summable.of_nonneg_of_le
    (fun n => div_nonneg (firstMoment_nonneg hL Q₀ ha.le n) (by positivity)) (fun n => ?_)
    ((summable_shifted_rpow ha (s := 11 / 8) (by norm_num)).mul_left (A ^ (1 / 2 : ℝ)))
  have ht : 0 < a + n := by positivity
  have h1 : secondMoment hL Q₀ ha.le n ≤ A * (a + n) ^ (-(3 / 4) : ℝ) := by
    have h2 : (a + n) ^ (1 / 4 : ℝ) = (a + n) ^ (-(3 / 4) : ℝ) * (a + n) := by
      nth_rewrite 3 [← Real.rpow_one (a + n)]
      rw [← Real.rpow_add ht]
      norm_num
    have h3 := hA n
    rw [h2, ← mul_assoc, mul_comm (a + n)] at h3
    exact le_of_mul_le_mul_right h3 ht
  have h4 := (firstMoment_le hL Q₀ ha.le n).trans (Real.rpow_le_rpow
    (secondMoment_nonneg hL Q₀ ha.le n) h1 (by norm_num))
  rw [Real.mul_rpow hA0 (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le] at h4
  have h5 : (a + n) ^ (-(11 / 8) : ℝ) = (a + n) ^ (-(3 / 4) * (1 / 2) : ℝ) / (a + n) := by
    rw [eq_div_iff ht.ne']
    nth_rewrite 2 [← Real.rpow_one (a + n)]
    rw [← Real.rpow_add ht]
    norm_num
  rw [h5, ← mul_div_assoc]
  exact div_le_div₀ (by positivity) h4 ht (by linarith)

end Summability

end CovarianceLoss.PrintedSteps
