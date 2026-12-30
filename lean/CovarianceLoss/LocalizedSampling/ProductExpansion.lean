import CovarianceLoss.SpectralCollapse.WindowProduct















namespace CovarianceLoss.LocalizedSampling

open Finset Filter SpectralCollapse
open scoped Topology

section Algebra

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (A : 𝔸) (a : ℝ) {j n : ℕ}



noncomputable def stepProd (A : 𝔸) (a : ℝ) (j n : ℕ) : 𝔸 :=
  Polynomial.aeval A (∏ i ∈ Ico j n, (1 - Polynomial.C (a + i + 1)⁻¹ * Polynomial.X))

theorem aeval_step (i : ℕ) :
    Polynomial.aeval A (1 - Polynomial.C (a + i + 1)⁻¹ * Polynomial.X) =
      1 - (a + i + 1)⁻¹ • A := by
  rw [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]

@[simp]
theorem stepProd_self (n : ℕ) : stepProd A a n n = 1 := by
  simp [stepProd]

theorem stepProd_succ (h : j ≤ n) :
    stepProd A a j (n + 1) = (1 - (a + n + 1)⁻¹ • A) * stepProd A a j n := by
  rw [stepProd, prod_Ico_succ_top h, mul_comm, map_mul, aeval_step, stepProd]

 
theorem stepProd_zero (j n : ℕ) : stepProd A 0 j n = windowProd A j n := by
  simp [stepProd, windowProd]

theorem commute_stepProd (j n : ℕ) : Commute A (stepProd A a j n) := by
  have h : A = Polynomial.aeval A (Polynomial.X : Polynomial ℝ) := (Polynomial.aeval_X A).symm
  rw [stepProd, commute_iff_eq]
  nth_rw 1 [h]
  nth_rw 4 [h]
  rw [← map_mul, ← map_mul, mul_comm]

end Algebra

section Norm

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {A : 𝔸} {a ρ : ℝ} {j n N : ℕ}

 
theorem one_sub_mul_inv_le_rpow (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (n : ℕ) :
    1 - ρ * (a + n + 1)⁻¹ ≤ ((a + n + 1) / (a + (n + 1 : ℕ) + 1)) ^ ρ := by
  have hs : 0 < a + n + 1 := by positivity
  have hs' : 0 < a + (n + 1 : ℕ) + 1 := by positivity
  have hy : 0 < (a + n + 1) / (a + (n + 1 : ℕ) + 1) := div_pos hs hs'
  rw [Real.rpow_def_of_pos hy]
  refine (Real.one_sub_le_exp_neg _).trans (Real.exp_le_exp.2 ?_)
  have h1 := Real.one_sub_inv_le_log_of_pos hy
  have h2 : 1 - ((a + n + 1) / (a + (n + 1 : ℕ) + 1))⁻¹ = -(a + n + 1)⁻¹ := by
    push_cast
    field_simp
    ring
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_right h1 hρ
  linarith

theorem norm_stepProd_le_shift (h1 : ‖(1 : 𝔸)‖ ≤ 1) (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) (hj : N ≤ j) (hjn : j ≤ n) :
    ‖stepProd A a j n‖ ≤ ((a + j + 1) / (a + n + 1)) ^ ρ := by
  have hs (i : ℕ) : 0 < a + i + 1 := by positivity
  induction n, hjn using Nat.le_induction with
  | base => rw [stepProd_self, div_self (hs j).ne', Real.one_rpow]; exact h1
  | succ n hjn ih =>
    rw [stepProd_succ A a hjn]
    have h2 := (hc n (hj.trans hjn)).trans (one_sub_mul_inv_le_rpow ha hρ n)
    calc ‖(1 - (a + n + 1)⁻¹ • A) * stepProd A a j n‖
        ≤ ‖1 - (a + n + 1)⁻¹ • A‖ * ‖stepProd A a j n‖ := norm_mul_le _ _
      _ ≤ ((a + n + 1) / (a + (n + 1 : ℕ) + 1)) ^ ρ * ((a + j + 1) / (a + n + 1)) ^ ρ :=
          mul_le_mul h2 ih (norm_nonneg _) (Real.rpow_nonneg (div_pos (hs _) (hs _)).le _)
      _ = ((a + j + 1) / (a + (n + 1 : ℕ) + 1)) ^ ρ := by
          rw [← Real.mul_rpow (div_pos (hs _) (hs _)).le (div_pos (hs _) (hs _)).le]
          congr 1
          have := (hs n).ne'
          field_simp

 
theorem norm_stepProd_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) (hj0 : 1 ≤ j) (hj : N ≤ j)
    (hjn : j ≤ n) : ‖stepProd A a j n‖ ≤ (a + 2) ^ ρ * ((j : ℝ) / n) ^ ρ := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hj0.trans hjn
  refine (norm_stepProd_le_shift h1 ha hρ hc hj hjn).trans ?_
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hρ
  rw [← mul_div_assoc]
  refine div_le_div₀ (by positivity) ?_ hn' (by linarith)
  nlinarith

 
theorem inv_mul_norm_stepProd_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hN : 1 ≤ N) (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) {k : ℕ}
    (hk : N ≤ k) (hkn : k < n) :
    (a + k + 1)⁻¹ * ‖stepProd A a (k + 1) n‖ ≤
      (a + 2) ^ ρ * ((n : ℝ) ^ (-ρ) * (k : ℝ) ^ (ρ - 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hN.trans hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hN.trans hk).trans hkn.le
  have hs : 0 < a + k + 1 := by positivity
  have h3 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have h4 : ((k + 1 : ℕ) : ℝ) ^ ρ * (a + k + 1)⁻¹ ≤ (k : ℝ) ^ (ρ - 1) := by
    calc ((k + 1 : ℕ) : ℝ) ^ ρ * (a + k + 1)⁻¹
        ≤ ((k + 1 : ℕ) : ℝ) ^ ρ * ((k + 1 : ℕ) : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (inv_anti₀ h3 ?_) (Real.rpow_nonneg h3.le _)
          push_cast
          linarith
      _ = ((k + 1 : ℕ) : ℝ) ^ (ρ - 1) := by rw [Real.rpow_sub_one h3.ne', div_eq_mul_inv]
      _ ≤ (k : ℝ) ^ (ρ - 1) := by
          refine Real.rpow_le_rpow_of_nonpos hk0 ?_ (by linarith)
          push_cast
          linarith
  calc (a + k + 1)⁻¹ * ‖stepProd A a (k + 1) n‖
      ≤ (a + k + 1)⁻¹ * ((a + 2) ^ ρ * (((k + 1 : ℕ) : ℝ) / n) ^ ρ) :=
        mul_le_mul_of_nonneg_left
          (norm_stepProd_le h1 ha hρ hc k.succ_pos (hk.trans k.le_succ) hkn) (inv_nonneg.2 hs.le)
    _ = (a + 2) ^ ρ * ((n : ℝ) ^ (-ρ) * (((k + 1 : ℕ) : ℝ) ^ ρ * (a + k + 1)⁻¹)) := by
        rw [Real.div_rpow h3.le hn0.le, Real.rpow_neg hn0.le]
        ring
    _ ≤ _ := by gcongr

end Norm

section Expansion

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {A : 𝔸} {a : ℝ} {j n : ℕ}

 
noncomputable def factorConst {𝔸 : Type*} [NormedRing 𝔸] (A : 𝔸) (a : ℝ) : ℝ :=
  (a + 2) * ‖A‖ + ‖A‖ ^ 2 + ‖A‖ ^ 2 * Real.exp ‖A‖ * (1 + ‖A‖)

omit [NormedAlgebra ℝ 𝔸] in
theorem factorConst_nonneg (ha : 0 ≤ a) : 0 ≤ factorConst A a := by
  unfold factorConst
  positivity

variable [CompleteSpace 𝔸]

 
theorem norm_algPow_mul_one_sub_sub_one_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (ha : 0 ≤ a) (hn : 0 < n) :
    ‖algPow A (((n : ℝ) + 1) / n) * (1 - (a + n + 1)⁻¹ • A) - 1‖ ≤
      factorConst A a * ((n : ℝ) ^ 2)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : 0 < ((n : ℝ) + 1) / n := by positivity
  set t := Real.log (((n : ℝ) + 1) / n) with ht
  set γ := (a + n + 1)⁻¹ with hγ
  have hs : 0 < a + n + 1 := by positivity
  have h2 : 1 / ((n : ℝ) + 1) ≤ t := by
    have h := Real.one_sub_inv_le_log_of_pos hy
    have h' : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / (n + 1) := by
      field_simp
      ring
    rwa [h'] at h
  have h3 : t ≤ 1 / n := by
    have h := Real.log_le_sub_one_of_pos hy
    have h' : ((n : ℝ) + 1) / n - 1 = 1 / n := by
      field_simp
      ring
    rwa [h'] at h
  have ht0 : 0 ≤ t := le_trans (by positivity) h2
  have hn2 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn']; exact hn1
  have ht1 : t ≤ 1 := h3.trans hn2
  have hγ0 : 0 ≤ γ := by positivity
  have hγn : γ ≤ 1 / n := by
    rw [hγ, one_div]
    exact inv_anti₀ hn' (by linarith)
  have hγ1 : γ ≤ 1 := hγn.trans hn2
  have hsq : (1 / (n : ℝ)) ^ 2 = ((n : ℝ) ^ 2)⁻¹ := by rw [one_div, inv_pow]
  have h4 : |t - γ| ≤ (a + 2) * ((n : ℝ) ^ 2)⁻¹ := by
    have h5 : 1 / (n : ℝ) - γ ≤ (a + 1) * ((n : ℝ) ^ 2)⁻¹ := by
      have e : 1 / (n : ℝ) - γ = (a + 1) * ((n : ℝ) * (a + n + 1))⁻¹ := by
        rw [hγ]
        field_simp
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by linarith)
      nlinarith
    have h6 : γ ≤ t := by
      refine le_trans ?_ h2
      rw [hγ, one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    have h7 : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
    rw [abs_of_nonneg (by linarith)]
    linarith
  set Q := NormedSpace.exp (t • A) - 1 - t • A with hQ
  have hQn : ‖Q‖ ≤ ((n : ℝ) ^ 2)⁻¹ * (‖A‖ ^ 2 * Real.exp ‖A‖) := by
    refine (norm_exp_sub_one_sub_le (t • A)).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ht0, mul_pow, mul_assoc]
    refine mul_le_mul ((pow_le_pow_left₀ ht0 h3 2).trans hsq.le) ?_ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_of_le_one_left (norm_nonneg _) ht1))
      (sq_nonneg _)
  have e1 : algPow A (((n : ℝ) + 1) / n) = 1 + t • A + Q := by
    rw [algPow, hQ]
    abel
  have e2 : (1 + t • A + Q) * (1 - γ • A) - 1 =
      (t - γ) • A - (t * γ) • (A * A) + Q * (1 - γ • A) := by
    simp only [mul_sub, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  rw [e1, e2]
  have h8 : ‖(1 : 𝔸) - γ • A‖ ≤ 1 + ‖A‖ := by
    refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
    rw [norm_smul, Real.norm_of_nonneg hγ0]
    exact mul_le_of_le_one_left (norm_nonneg _) hγ1
  have h9 : t * γ ≤ ((n : ℝ) ^ 2)⁻¹ := by
    rw [← hsq, sq]
    exact mul_le_mul h3 hγn hγ0 (by positivity)
  calc ‖(t - γ) • A - (t * γ) • (A * A) + Q * (1 - γ • A)‖
      ≤ ‖(t - γ) • A‖ + ‖(t * γ) • (A * A)‖ + ‖Q * (1 - γ • A)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (a + 2) * ((n : ℝ) ^ 2)⁻¹ * ‖A‖ + ((n : ℝ) ^ 2)⁻¹ * ‖A‖ ^ 2 +
          ((n : ℝ) ^ 2)⁻¹ * (‖A‖ ^ 2 * Real.exp ‖A‖) * (1 + ‖A‖) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
        · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht0 hγ0), sq ‖A‖]
          exact mul_le_mul h9 (norm_mul_le _ _) (norm_nonneg _) (by positivity)
        · exact (norm_mul_le _ _).trans (mul_le_mul hQn h8 (norm_nonneg _) (by positivity))
    _ = factorConst A a * ((n : ℝ) ^ 2)⁻¹ := by
        rw [factorConst]
        ring

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
 
theorem sum_inv_sq_le (hj : 0 < j) (n : ℕ) : ∑ i ∈ Ico j n, ((i : ℝ) ^ 2)⁻¹ ≤ 2 / j := by
  have h5 : Ico j n = Ioo (j - 1) n := by
    ext i
    simp only [mem_Ico, mem_Ioo]
    omega
  have h6 := sum_Ioo_inv_sq_le (α := ℝ) (j - 1) n
  rw [← h5, Nat.cast_sub hj] at h6
  simpa using h6

theorem norm_algPow_mul_stepProd_sub_one_le_exp (h1 : ‖(1 : 𝔸)‖ ≤ 1) (ha : 0 ≤ a) (hj : 0 < j)
    (hjn : j ≤ n) : ‖algPow A ((n : ℝ) / j) * stepProd A a j n - 1‖ ≤
      Real.exp (factorConst A a * ∑ i ∈ Ico j n, ((i : ℝ) ^ 2)⁻¹) - 1 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  induction n, hjn using Nat.le_induction with
  | base => simp [div_self hj'.ne']
  | succ n hjn ih =>
    have hn : 0 < n := hj.trans_le hjn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set E := algPow A ((n : ℝ) / j) * stepProd A a j n with hE
    set F := algPow A (((n : ℝ) + 1) / n) * (1 - (a + n + 1)⁻¹ • A) with hF
    set r := factorConst A a * ((n : ℝ) ^ 2)⁻¹ with hr
    set s := factorConst A a * ∑ i ∈ Ico j n, ((i : ℝ) ^ 2)⁻¹ with hs
    have hr0 : 0 ≤ r := mul_nonneg (factorConst_nonneg ha) (by positivity)
    have hFr : ‖F - 1‖ ≤ r := norm_algPow_mul_one_sub_sub_one_le h1 ha hn
    have hcomm : Commute (algPow A ((n : ℝ) / j)) (1 - (a + n + 1)⁻¹ • A) := by
      have h : Commute (algPow A ((n : ℝ) / j)) A := by
        rw [algPow]
        exact ((Commute.refl A).smul_left _).exp_left
      exact (Commute.one_right _).sub_right (h.smul_right _)
    have e1 : algPow A (((n + 1 : ℕ) : ℝ) / j) * stepProd A a j (n + 1) = F * E := by
      have h2 : ((n + 1 : ℕ) : ℝ) / j = ((n : ℝ) + 1) / n * ((n : ℝ) / j) := by
        push_cast
        field_simp
      rw [h2, algPow_mul A (by positivity) (by positivity), stepProd_succ A a hjn, hF, hE,
        mul_assoc, ← mul_assoc (algPow A ((n : ℝ) / j)), hcomm.eq]
      simp only [mul_assoc]
    have e2 : F * E - 1 = (F - 1) * (E - 1) + (E - 1) + (F - 1) := by noncomm_ring
    have e3 : factorConst A a * ∑ i ∈ Ico j (n + 1), ((i : ℝ) ^ 2)⁻¹ = r + s := by
      rw [sum_Ico_succ_top hjn, mul_add, add_comm]
    rw [e1, e2, e3, Real.exp_add]
    have h3 : 1 + r ≤ Real.exp r := by
      rw [add_comm]
      exact Real.add_one_le_exp r
    have h4 : 0 ≤ ‖E - 1‖ := norm_nonneg _
    calc ‖(F - 1) * (E - 1) + (E - 1) + (F - 1)‖
        ≤ ‖F - 1‖ * ‖E - 1‖ + ‖E - 1‖ + ‖F - 1‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_mul_le _ _) le_rfl)) le_rfl)
      _ ≤ r * ‖E - 1‖ + ‖E - 1‖ + r :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hFr h4) le_rfl) hFr
      _ ≤ (1 + r) * Real.exp s - 1 := by nlinarith
      _ ≤ Real.exp r * Real.exp s - 1 :=
          sub_le_sub_right (mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)) _

 
noncomputable def expansionConst {𝔸 : Type*} [NormedRing 𝔸] (A : 𝔸) (a : ℝ) : ℝ :=
  2 * factorConst A a * Real.exp (2 * factorConst A a)

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem expansionConst_nonneg (ha : 0 ≤ a) : 0 ≤ expansionConst A a := by
  have := factorConst_nonneg (A := A) ha
  unfold expansionConst
  positivity



theorem norm_algPow_mul_stepProd_sub_one_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (ha : 0 ≤ a) (hj : 0 < j)
    (hjn : j ≤ n) :
    ‖algPow A ((n : ℝ) / j) * stepProd A a j n - 1‖ ≤ expansionConst A a / j := by
  have hc := factorConst_nonneg (A := A) ha
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  refine (norm_algPow_mul_stepProd_sub_one_le_exp h1 ha hj hjn).trans ?_
  set s := factorConst A a * ∑ i ∈ Ico j n, ((i : ℝ) ^ 2)⁻¹ with hs
  have hs0 : 0 ≤ s := mul_nonneg hc (sum_nonneg fun i _ => by positivity)
  have hs1 : s ≤ 2 * factorConst A a / j := by
    calc s ≤ factorConst A a * (2 / j) := mul_le_mul_of_nonneg_left (sum_inv_sq_le hj n) hc
      _ = _ := by ring
  have hs2 : s ≤ 2 * factorConst A a := hs1.trans (div_le_self (by positivity) hj')
  have h2 : Real.exp s - 1 ≤ s * Real.exp s := by
    have h := Real.one_sub_le_exp_neg s
    have h3 := mul_le_mul_of_nonneg_right h (Real.exp_nonneg s)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
    linarith
  calc Real.exp s - 1 ≤ s * Real.exp s := h2
    _ ≤ (2 * factorConst A a / j) * Real.exp (2 * factorConst A a) :=
        mul_le_mul hs1 (Real.exp_le_exp.2 hs2) (Real.exp_nonneg _) (by positivity)
    _ = expansionConst A a / j := by
        rw [expansionConst]
        ring



theorem exists_stepProd_eq (h1 : ‖(1 : 𝔸)‖ ≤ 1) (ha : 0 ≤ a) (hj : 0 < j) (hjn : j ≤ n) :
    ∃ R : 𝔸, ‖R‖ ≤ expansionConst A a / j ∧
      stepProd A a j n = algPow A ((j : ℝ) / n) * (1 + R) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hn' : (0 : ℝ) < n := by exact_mod_cast hj.trans_le hjn
  refine ⟨algPow A ((n : ℝ) / j) * stepProd A a j n - 1,
    norm_algPow_mul_stepProd_sub_one_le h1 ha hj hjn, ?_⟩
  rw [add_sub_cancel, ← mul_assoc, ← algPow_mul A (by positivity) (by positivity)]
  have e : (j : ℝ) / n * (n / j) = 1 := by field_simp
  rw [e, algPow_one, one_mul]

end Expansion

section Variation

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (A : H →L[ℝ] H) (a : ℝ) {k n : ℕ}

 
theorem eq_stepProd_add_sum {θ w : ℕ → H} (hkn : k ≤ n)
    (h : ∀ i, k ≤ i → i < n → θ (i + 1) = (1 - (a + i + 1)⁻¹ • A) (θ i) + w i) :
    θ n = stepProd A a k n (θ k) + ∑ i ∈ Ico k n, stepProd A a (i + 1) n (w i) := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    have ih' := ih fun i h1 h2 => h i h1 (h2.trans n.lt_succ_self)
    have h2 : (1 - (a + n + 1)⁻¹ • A) (θ n) = stepProd A a k (n + 1) (θ k) +
        ∑ i ∈ Ico k n, stepProd A a (i + 1) (n + 1) (w i) := by
      rw [stepProd_succ A a hkn, mul_apply_eq_comp]
      nth_rw 1 [ih']
      rw [map_add, map_sum]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [stepProd_succ A a (Nat.succ_le_of_lt (mem_Ico.1 hi).2), mul_apply_eq_comp]
    rw [h n hkn n.lt_succ_self, h2, sum_Ico_succ_top hkn, stepProd_self, one_apply_eq_self,
      add_assoc]

end Variation

end CovarianceLoss.LocalizedSampling
