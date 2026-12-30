import CovarianceLoss.ExternalLimit.AlgebraLogarithm
import CovarianceLoss.LocalizedSampling.ProductExpansion

















namespace CovarianceLoss.ExternalLimit

open Finset LocalizedSampling SpectralCollapse

section Harmonic

variable {a : ℝ} {j n : ℕ}

 
theorem inv_le_log_step {x : ℝ} (hx : 0 < x) :
    (x + 1)⁻¹ ≤ Real.log ((x + 1) / x) ∧ Real.log ((x + 1) / x) ≤ x⁻¹ := by
  have hq : 0 < (x + 1) / x := by positivity
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hq
    have e : 1 - ((x + 1) / x)⁻¹ = (x + 1)⁻¹ := by
      field_simp
      ring
    rwa [e] at h
  · have h := Real.log_le_sub_one_of_pos hq
    have e : (x + 1) / x - 1 = x⁻¹ := by
      field_simp
      ring
    rwa [e] at h

 
theorem sum_step_le_log_and (ha : 0 ≤ a) (hj : 0 < j) (hjn : j ≤ n) :
    ∑ i ∈ Ico j n, (a + i + 1)⁻¹ ≤ Real.log ((a + n) / (a + j)) ∧
      Real.log ((a + n) / (a + j)) ≤
        ∑ i ∈ Ico j n, (a + i + 1)⁻¹ + (a + j)⁻¹ - (a + n)⁻¹ := by
  have hj' : (0 : ℝ) < a + j := by
    have h : (0 : ℝ) < j := by exact_mod_cast hj
    linarith
  induction n, hjn using Nat.le_induction with
  | base => simp [div_self hj'.ne']
  | succ n hjn ih =>
    have hn' : (0 : ℝ) < a + n := by
      have h : (0 : ℝ) < n := by exact_mod_cast hj.trans_le hjn
      linarith
    obtain ⟨h_lo, h_up⟩ := inv_le_log_step hn'
    have e3 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by
      push_cast
      ring
    have e1 : Real.log ((a + n + 1) / (a + j)) =
        Real.log ((a + n) / (a + j)) + Real.log ((a + n + 1) / (a + n)) := by
      rw [← Real.log_mul (div_pos hn' hj').ne' (div_pos (by linarith) hn').ne']
      congr 1
      field_simp
    rw [sum_Ico_succ_top hjn, e3, e1]
    constructor <;> linarith [ih.1, ih.2]

 
theorem log_shift_sub_log_mem (ha : 0 ≤ a) (hj : 0 < j) (hjn : j ≤ n) :
    -(a / j) ≤ Real.log ((a + n) / (a + j)) - Real.log ((n : ℝ) / j) ∧
      Real.log ((a + n) / (a + j)) - Real.log ((n : ℝ) / j) ≤ 0 := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hj.trans_le hjn
  have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have haj : 0 < a + j := by linarith
  have han : 0 < a + n := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (a + n) / (a + j) / ((n : ℝ) / j) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact div_pos (div_pos han haj) (div_pos hn0 hj0)
  have hlog : Real.log ((a + n) / (a + j)) - Real.log ((n : ℝ) / j) = Real.log q := by
    rw [hq, Real.log_div (div_pos han haj).ne' (div_pos hn0 hj0).ne']
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one (div_pos hn0 hj0), div_le_div_iff₀ haj hj0]
    nlinarith [mul_le_mul_of_nonneg_left hjn' ha]
  have hqinv : q⁻¹ ≤ 1 + a / j := by
    rw [hq, inv_div, div_le_iff₀ (div_pos han haj)]
    have e : (1 + a / j) * ((a + n) / (a + j)) = (a + n) / j := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hj0.le
  rw [hlog]
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hq0
    linarith
  · exact Real.log_nonpos hq0.le hq1

 
theorem abs_sum_step_sub_log_le (ha : 0 ≤ a) (hj : 0 < j) (hjn : j ≤ n) :
    |∑ i ∈ Ico j n, (a + i + 1)⁻¹ - Real.log ((n : ℝ) / j)| ≤ (a + 1) / j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hj.trans_le hjn
  obtain ⟨h1, h2⟩ := sum_step_le_log_and ha hj hjn
  obtain ⟨h3, h4⟩ := log_shift_sub_log_mem ha hj hjn
  have h5 : (a + j)⁻¹ ≤ (j : ℝ)⁻¹ := inv_anti₀ hj0 (by linarith)
  have h6 : 0 ≤ (a + n)⁻¹ := inv_nonneg.2 (by linarith)
  have h7 : 0 ≤ a / j := div_nonneg ha hj0.le
  have h8 : 0 ≤ (j : ℝ)⁻¹ := inv_nonneg.2 hj0.le
  have e : (a + 1) / j = a / j + (j : ℝ)⁻¹ := by
    field_simp
  rw [abs_le, e]
  constructor <;> linarith

end Harmonic

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {A : 𝔸} {a : ℝ} {N j n : ℕ}

omit [NormedAlgebra ℝ 𝔸] in
 
theorem exists_forall_step_mul_norm_lt (A : 𝔸) (ha : 0 ≤ a) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ i ≥ N, (a + i + 1)⁻¹ * ‖A‖ < 1 / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖A‖)
  refine ⟨N + 1, Nat.le_add_left 1 N, fun i hi => ?_⟩
  have hi' : (N : ℝ) + 1 ≤ i := by exact_mod_cast hi
  have hpos : 0 < a + i + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  rw [inv_mul_lt_iff₀ hpos]
  linarith [norm_nonneg A]

theorem norm_step_smul_le {i : ℕ} (ha : 0 ≤ a) (h : (a + i + 1)⁻¹ * ‖A‖ < 1 / 2) :
    ‖(a + i + 1)⁻¹ • A‖ ≤ 1 / 2 := by
  have h0 : (0 : ℝ) ≤ (a + i + 1)⁻¹ :=
    inv_nonneg.2 (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  rw [norm_smul, Real.norm_of_nonneg h0]
  exact h.le

 
noncomputable def logSumConst {𝔸 : Type*} [NormedRing 𝔸] (A : 𝔸) (a : ℝ) : ℝ :=
  (a + 1) * ‖A‖ + 2 * ‖A‖ ^ 2

omit [NormedAlgebra ℝ 𝔸] in
theorem logSumConst_nonneg (ha : 0 ≤ a) : 0 ≤ logSumConst A a :=
  add_nonneg (mul_nonneg (by linarith) (norm_nonneg A)) (by positivity)

 
noncomputable def logExpansionConst {𝔸 : Type*} [NormedRing 𝔸] (A : 𝔸) (a : ℝ) : ℝ :=
  logSumConst A a * (1 + logSumConst A a * Real.exp (logSumConst A a))

variable [CompleteSpace 𝔸]



theorem stepProd_eq_exp_sum_log (ha : 0 ≤ a) (hN : ∀ i ≥ N, (a + i + 1)⁻¹ * ‖A‖ < 1 / 2)
    (hj : N ≤ j) (hjn : j ≤ n) :
    stepProd A a j n =
      NormedSpace.exp (∑ i ∈ Ico j n, NormedSpace.log (1 - (a + i + 1)⁻¹ • A)) := by
  have : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  induction n, hjn using Nat.le_induction with
  | base => simp
  | succ n hjn ih =>
    have hstep : NormedSpace.exp (NormedSpace.log (1 - (a + n + 1)⁻¹ • A)) =
        1 - (a + n + 1)⁻¹ • A :=
      exp_log_one_sub (lt_of_le_of_lt (norm_step_smul_le ha (hN n (hj.trans hjn)))
        (by norm_num))
    have hc : Commute (NormedSpace.log (1 - (a + n + 1)⁻¹ • A))
        (∑ i ∈ Ico j n, NormedSpace.log (1 - (a + i + 1)⁻¹ • A)) :=
      Commute.sum_right _ _ _ fun i _ => (commute_one_sub_smul A _ _).log
    calc stepProd A a j (n + 1)
        = (1 - (a + n + 1)⁻¹ • A) * stepProd A a j n := stepProd_succ A a hjn
      _ = NormedSpace.exp (NormedSpace.log (1 - (a + n + 1)⁻¹ • A)) *
            NormedSpace.exp (∑ i ∈ Ico j n, NormedSpace.log (1 - (a + i + 1)⁻¹ • A)) := by
          rw [ih, hstep]
      _ = NormedSpace.exp (NormedSpace.log (1 - (a + n + 1)⁻¹ • A) +
            ∑ i ∈ Ico j n, NormedSpace.log (1 - (a + i + 1)⁻¹ • A)) :=
          (NormedSpace.exp_add_of_commute hc).symm
      _ = NormedSpace.exp (∑ i ∈ Ico j (n + 1), NormedSpace.log (1 - (a + i + 1)⁻¹ • A)) := by
          congr 1
          rw [sum_Ico_succ_top hjn]
          exact add_comm _ _



theorem norm_sum_log_sub_le (ha : 0 ≤ a) (hN : ∀ i ≥ N, (a + i + 1)⁻¹ * ‖A‖ < 1 / 2)
    (hj0 : 0 < j) (hj : N ≤ j) (hjn : j ≤ n) :
    ‖∑ i ∈ Ico j n, NormedSpace.log (1 - (a + i + 1)⁻¹ • A) - Real.log ((j : ℝ) / n) • A‖ ≤
      logSumConst A a / j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  have hlog : Real.log ((j : ℝ) / n) = -Real.log ((n : ℝ) / j) := by
    rw [← Real.log_inv, inv_div]
  have e : ∑ i ∈ Ico j n, NormedSpace.log (1 - (a + i + 1)⁻¹ • A) -
      Real.log ((j : ℝ) / n) • A =
      ∑ i ∈ Ico j n, (NormedSpace.log (1 - (a + i + 1)⁻¹ • A) + (a + i + 1)⁻¹ • A) -
        (∑ i ∈ Ico j n, (a + i + 1)⁻¹ - Real.log ((n : ℝ) / j)) • A := by
    rw [hlog, sum_add_distrib, sub_smul, ← sum_smul, neg_smul]
    abel
  rw [e]
  have h1 : ‖∑ i ∈ Ico j n, (NormedSpace.log (1 - (a + i + 1)⁻¹ • A) + (a + i + 1)⁻¹ • A)‖ ≤
      ‖A‖ ^ 2 * (2 / j) := by
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ i ∈ Ico j n, ‖NormedSpace.log (1 - (a + i + 1)⁻¹ • A) + (a + i + 1)⁻¹ • A‖ ≤
        ‖A‖ ^ 2 * ((i : ℝ) ^ 2)⁻¹ := by
      intro i hi
      have hji : j ≤ i := (mem_Ico.1 hi).1
      have hi0 : (0 : ℝ) < i := by exact_mod_cast hj0.trans_le hji
      have h3 := norm_log_one_sub_add_le (norm_step_smul_le ha (hN i (hj.trans hji)))
      have h4 : (0 : ℝ) ≤ (a + i + 1)⁻¹ := inv_nonneg.2 (by linarith)
      have h5 : (a + i + 1)⁻¹ ≤ (i : ℝ)⁻¹ := inv_anti₀ hi0 (by linarith)
      rw [norm_smul, Real.norm_of_nonneg h4, mul_pow] at h3
      refine h3.trans ?_
      rw [mul_comm, ← inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 h5 2) (by positivity)
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_sq_le hj0 n) (by positivity)
  have h6 : ‖(∑ i ∈ Ico j n, (a + i + 1)⁻¹ - Real.log ((n : ℝ) / j)) • A‖ ≤
      (a + 1) / j * ‖A‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_sum_step_sub_log_le ha hj0 hjn) (norm_nonneg _)
  refine (norm_sub_le _ _).trans ((add_le_add h1 h6).trans (le_of_eq ?_))
  rw [logSumConst]
  ring



theorem exists_stepProd_eq_of_log (ha : 0 ≤ a) (hN : ∀ i ≥ N, (a + i + 1)⁻¹ * ‖A‖ < 1 / 2)
    (hj0 : 0 < j) (hj : N ≤ j) (hjn : j ≤ n) :
    ∃ R : 𝔸, ‖R‖ ≤ logExpansionConst A a / j ∧
      stepProd A a j n = algPow A ((j : ℝ) / n) * (1 + R) := by
  have : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  obtain ⟨S, hS⟩ : ∃ S : 𝔸, S = ∑ i ∈ Ico j n, NormedSpace.log (1 - (a + i + 1)⁻¹ • A) :=
    ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : 𝔸, R₂ = S - Real.log ((j : ℝ) / n) • A := ⟨_, rfl⟩
  have hc0 : 0 ≤ logSumConst A a := logSumConst_nonneg ha
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hcj : 0 ≤ logSumConst A a / j := div_nonneg hc0 (by linarith)
  have hR₂n : ‖R₂‖ ≤ logSumConst A a / j := by
    rw [hR₂, hS]
    exact norm_sum_log_sub_le ha hN hj0 hj hjn
  have hR₂c : ‖R₂‖ ≤ logSumConst A a := hR₂n.trans (div_le_self hc0 hj')
  have hAS : Commute A S := by
    rw [hS]
    exact Commute.sum_right _ _ _ fun i _ =>
      ((Commute.one_right A).sub_right ((Commute.refl A).smul_right _)).log_right
  have hcomm : Commute (Real.log ((j : ℝ) / n) • A) R₂ := by
    rw [hR₂]
    exact (hAS.smul_left _).sub_right (((Commute.refl A).smul_left _).smul_right _)
  refine ⟨NormedSpace.exp R₂ - 1, ?_, ?_⟩
  · have h1 := norm_exp_sub_one_sub_le R₂
    have h2 : NormedSpace.exp R₂ - 1 = (NormedSpace.exp R₂ - 1 - R₂) + R₂ := by abel
    have h3 : ‖R₂‖ ^ 2 * Real.exp ‖R₂‖ ≤
        logSumConst A a / j * logSumConst A a * Real.exp (logSumConst A a) := by
      rw [sq]
      exact mul_le_mul (mul_le_mul hR₂n hR₂c (norm_nonneg _) hcj) (Real.exp_le_exp.2 hR₂c)
        (Real.exp_nonneg _) (mul_nonneg hcj hc0)
    rw [h2]
    refine (norm_add_le _ _).trans ((add_le_add (h1.trans h3) hR₂n).trans (le_of_eq ?_))
    rw [logExpansionConst]
    ring
  · rw [stepProd_eq_exp_sum_log ha hN hj hjn, ← hS, add_sub_cancel, algPow,
      ← NormedSpace.exp_add_of_commute hcomm]
    congr 1
    rw [hR₂]
    abel




theorem exists_threshold_stepProd_eq (A : 𝔸) (ha : 0 ≤ a) :
    ∃ N : ℕ, 1 ≤ N ∧ (∀ i ≥ N, (a + i + 1)⁻¹ * ‖A‖ < 1 / 2) ∧ ∀ j ≥ N, ∀ n ≥ j,
      stepProd A a j n =
          NormedSpace.exp (∑ i ∈ Ico j n, NormedSpace.log (1 - (a + i + 1)⁻¹ • A)) ∧
        ∃ R : 𝔸, ‖R‖ ≤ logExpansionConst A a / j ∧
          stepProd A a j n = algPow A ((j : ℝ) / n) * (1 + R) := by
  obtain ⟨N, hN1, hN⟩ := exists_forall_step_mul_norm_lt A ha
  exact ⟨N, hN1, hN, fun j hj n hjn => ⟨stepProd_eq_exp_sum_log ha hN hj hjn,
    exists_stepProd_eq_of_log ha hN (hN1.trans hj) hj hjn⟩⟩

end CovarianceLoss.ExternalLimit
