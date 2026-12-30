import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real















namespace CovarianceLoss.SpectralCollapse

open Finset Filter
open scoped Topology

section Algebra

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (A : 𝔸) {j n : ℕ}



noncomputable def windowProd (A : 𝔸) (j n : ℕ) : 𝔸 :=
  Polynomial.aeval A (∏ i ∈ Ico j n, (1 - Polynomial.C ((i : ℝ) + 1)⁻¹ * Polynomial.X))

theorem aeval_factor (i : ℕ) :
    Polynomial.aeval A (1 - Polynomial.C ((i : ℝ) + 1)⁻¹ * Polynomial.X) =
      1 - ((i : ℝ) + 1)⁻¹ • A := by
  rw [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]

@[simp]
theorem windowProd_self (n : ℕ) : windowProd A n n = 1 := by
  simp [windowProd]

theorem windowProd_succ (h : j ≤ n) :
    windowProd A j (n + 1) = (1 - ((n : ℝ) + 1)⁻¹ • A) * windowProd A j n := by
  rw [windowProd, prod_Ico_succ_top h, mul_comm, map_mul, aeval_factor, windowProd]

theorem windowProd_eq_mul (h : j < n) :
    windowProd A j n = windowProd A (j + 1) n * (1 - ((j : ℝ) + 1)⁻¹ • A) := by
  rw [windowProd, prod_eq_prod_Ico_succ_bot h, mul_comm, map_mul, aeval_factor, windowProd]

theorem commute_windowProd (j n : ℕ) : Commute A (windowProd A j n) := by
  have h : A = Polynomial.aeval A (Polynomial.X : Polynomial ℝ) := (Polynomial.aeval_X A).symm
  rw [windowProd, commute_iff_eq]
  nth_rw 1 [h]
  nth_rw 4 [h]
  rw [← map_mul, ← map_mul, mul_comm]

end Algebra

section Norm

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {A : 𝔸} {j n : ℕ}

theorem one_add_div_le_rpow {x : ℝ} (hx : 0 ≤ x) (hn : 0 < n) :
    1 + x / (n + 1) ≤ (((n : ℝ) + 1) / n) ^ x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 < ((n : ℝ) + 1) / n := by positivity
  have h1 := Real.one_sub_inv_le_log_of_pos hy
  have h2 : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / (n + 1) := by
    field_simp
    ring
  rw [h2] at h1
  calc 1 + x / (n + 1) = x / (n + 1) + 1 := add_comm _ _
    _ ≤ Real.exp (x / (n + 1)) := Real.add_one_le_exp _
    _ ≤ Real.exp (Real.log (((n : ℝ) + 1) / n) * x) := by
        refine Real.exp_le_exp.2 ?_
        calc x / (n + 1) = 1 / (n + 1) * x := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 hx
    _ = _ := (Real.rpow_def_of_pos hy x).symm

theorem norm_one_sub_smul_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (hn : 0 < n) :
    ‖1 - ((n : ℝ) + 1)⁻¹ • A‖ ≤ (((n : ℝ) + 1) / n) ^ ‖A‖ := by
  refine le_trans ?_ (one_add_div_le_rpow (norm_nonneg A) hn)
  refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]

 
theorem norm_windowProd_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (hj : 0 < j) (hjn : j ≤ n) :
    ‖windowProd A j n‖ ≤ ((n : ℝ) / j) ^ ‖A‖ := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  induction n, hjn using Nat.le_induction with
  | base => rw [windowProd_self, div_self hj'.ne', Real.one_rpow]; exact h1
  | succ n hjn ih =>
    have hn : 0 < n := hj.trans_le hjn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [windowProd_succ A hjn]
    calc ‖(1 - ((n : ℝ) + 1)⁻¹ • A) * windowProd A j n‖
        ≤ ‖1 - ((n : ℝ) + 1)⁻¹ • A‖ * ‖windowProd A j n‖ := norm_mul_le _ _
      _ ≤ (((n : ℝ) + 1) / n) ^ ‖A‖ * ((n : ℝ) / j) ^ ‖A‖ :=
          mul_le_mul (norm_one_sub_smul_le h1 hn) ih (norm_nonneg _) (by positivity)
      _ = (((n + 1 : ℕ) : ℝ) / j) ^ ‖A‖ := by
          rw [← Real.mul_rpow (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
          congr 1
          field_simp

end Norm

section Power

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A : 𝔸) {j n : ℕ}

 
noncomputable def algPow (A : 𝔸) (x : ℝ) : 𝔸 := NormedSpace.exp (Real.log x • A)

omit [CompleteSpace 𝔸] in
@[simp]
theorem algPow_one : algPow A 1 = 1 := by
  simp [algPow, NormedSpace.exp_zero]

theorem algPow_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    algPow A (x * y) = algPow A x * algPow A y := by
  have : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  rw [algPow, Real.log_mul hx.ne' hy.ne', add_smul, NormedSpace.exp_add_of_commute]
  · rfl
  · exact ((Commute.refl A).smul_left _).smul_right _

variable {A}

 
theorem norm_exp_le_exp_norm (h1 : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).norm_le_of_bounded
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖) fun n => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h1
  · exact norm_pow_le' x hn

 
theorem norm_exp_sub_one_sub_le (x : 𝔸) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have h2 := (hasSum_nat_add_iff' 2).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x)
  have h3 : NormedSpace.exp x - ∑ i ∈ range 2, ((i.factorial : ℝ)⁻¹) • x ^ i =
      NormedSpace.exp x - 1 - x := by
    simp [sum_range_succ, sub_sub]
  rw [h3] at h2
  rw [Real.exp_eq_exp_ℝ]
  refine h2.norm_le_of_bounded
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖).mul_left (‖x‖ ^ 2)) fun n => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  have h4 : (((n + 2).factorial : ℝ))⁻¹ ≤ (n.factorial : ℝ)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    exact_mod_cast Nat.factorial_le (by omega)
  calc ((n + 2).factorial : ℝ)⁻¹ * ‖x ^ (n + 2)‖
      ≤ (n.factorial : ℝ)⁻¹ * ‖x‖ ^ (n + 2) :=
        mul_le_mul h4 (norm_pow_le' x (by omega)) (norm_nonneg _) (by positivity)
    _ = ‖x‖ ^ 2 * ((n.factorial : ℝ)⁻¹ * ‖x‖ ^ n) := by ring

theorem norm_algPow_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖algPow A x‖ ≤ x⁻¹ ^ ‖A‖ := by
  refine (norm_exp_le_exp_norm h1 _).trans (le_of_eq ?_)
  rw [norm_smul, Real.norm_of_nonpos (Real.log_nonpos hx0.le hx1),
    Real.rpow_def_of_pos (inv_pos.2 hx0), Real.log_inv]

 
noncomputable def stepConst (A : 𝔸) : ℝ := ‖A‖ + ‖A‖ ^ 2 * Real.exp ‖A‖

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem stepConst_nonneg : 0 ≤ stepConst A := by
  unfold stepConst
  positivity

 
theorem norm_one_sub_smul_sub_algPow_le (hn : 0 < n) :
    ‖(1 - ((n : ℝ) + 1)⁻¹ • A) - algPow A ((n : ℝ) / (n + 1))‖ ≤ stepConst A * ((n : ℝ) ^ 2)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : 0 < ((n : ℝ) + 1) / n := by positivity
  set t := Real.log (((n : ℝ) + 1) / n) with ht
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
  have ht1 : t ≤ 1 := h3.trans (by rw [div_le_one hn']; exact hn1)
  have h4 : algPow A ((n : ℝ) / (n + 1)) = NormedSpace.exp (-(t • A)) := by
    rw [algPow, ← inv_div, Real.log_inv, neg_smul]
  have h5 : (1 - ((n : ℝ) + 1)⁻¹ • A) - NormedSpace.exp (-(t • A)) =
      (t - ((n : ℝ) + 1)⁻¹) • A - (NormedSpace.exp (-(t • A)) - 1 - -(t • A)) := by
    rw [sub_smul]
    abel
  have h6 : ‖-(t • A)‖ = t * ‖A‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg ht0]
  have h7 : t - ((n : ℝ) + 1)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ := by
    calc t - ((n : ℝ) + 1)⁻¹ ≤ 1 / n - ((n : ℝ) + 1)⁻¹ := by linarith
      _ = ((n : ℝ) * (n + 1))⁻¹ := by
          field_simp
          ring
      _ ≤ ((n : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have h8 : 0 ≤ t - ((n : ℝ) + 1)⁻¹ := by
    rw [one_div] at h2
    linarith
  have h9 : t ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ := by
    calc t ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := pow_le_pow_left₀ ht0 h3 2
      _ = ((n : ℝ) ^ 2)⁻¹ := by rw [one_div, inv_pow]
  rw [h4, h5]
  calc ‖(t - ((n : ℝ) + 1)⁻¹) • A - (NormedSpace.exp (-(t • A)) - 1 - -(t • A))‖
      ≤ ‖(t - ((n : ℝ) + 1)⁻¹) • A‖ + ‖NormedSpace.exp (-(t • A)) - 1 - -(t • A)‖ :=
        norm_sub_le _ _
    _ ≤ (t - ((n : ℝ) + 1)⁻¹) * ‖A‖ + (t * ‖A‖) ^ 2 * Real.exp (t * ‖A‖) := by
        refine add_le_add (by rw [norm_smul, Real.norm_of_nonneg h8]) ?_
        have h := norm_exp_sub_one_sub_le (-(t • A))
        rwa [h6] at h
    _ ≤ ((n : ℝ) ^ 2)⁻¹ * ‖A‖ + (((n : ℝ) ^ 2)⁻¹ * ‖A‖ ^ 2) * Real.exp ‖A‖ := by
        refine add_le_add (mul_le_mul_of_nonneg_right h7 (norm_nonneg _)) ?_
        rw [mul_pow]
        exact mul_le_mul (mul_le_mul_of_nonneg_right h9 (sq_nonneg _))
          (Real.exp_le_exp.2 (mul_le_of_le_one_left (norm_nonneg _) ht1)) (Real.exp_nonneg _)
          (by positivity)
    _ = stepConst A * ((n : ℝ) ^ 2)⁻¹ := by
        rw [stepConst]
        ring

 
theorem norm_windowProd_sub_algPow_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (hj : 0 < j) (hjn : j ≤ n) :
    ‖windowProd A j n - algPow A ((j : ℝ) / n)‖ ≤
      stepConst A * ((n : ℝ) / j) ^ ‖A‖ * ∑ i ∈ Ico j n, ((i : ℝ) ^ 2)⁻¹ := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  induction n, hjn using Nat.le_induction with
  | base => simp [div_self hj'.ne']
  | succ n hjn ih =>
    have hn : 0 < n := hj.trans_le hjn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hC := stepConst_nonneg (A := A)
    have h2 : algPow A ((j : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        algPow A ((n : ℝ) / (n + 1)) * algPow A ((j : ℝ) / n) := by
      rw [← algPow_mul A (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
      congr 1
      field_simp
    have h3 : (1 - ((n : ℝ) + 1)⁻¹ • A) * windowProd A j n -
        algPow A ((n : ℝ) / (n + 1)) * algPow A ((j : ℝ) / n) =
        (1 - ((n : ℝ) + 1)⁻¹ • A) * (windowProd A j n - algPow A ((j : ℝ) / n)) +
          ((1 - ((n : ℝ) + 1)⁻¹ • A) - algPow A ((n : ℝ) / (n + 1))) *
            algPow A ((j : ℝ) / n) := by
      noncomm_ring
    have h4 : (((n + 1 : ℕ) : ℝ) / j) ^ ‖A‖ =
        (((n : ℝ) + 1) / n) ^ ‖A‖ * ((n : ℝ) / j) ^ ‖A‖ := by
      rw [← Real.mul_rpow (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
      congr 1
      field_simp
    have h5 : ‖algPow A ((j : ℝ) / n)‖ ≤ ((n : ℝ) / j) ^ ‖A‖ := by
      have h := norm_algPow_le (A := A) h1 (x := (j : ℝ) / n) (by positivity)
        (by rw [div_le_one hn']; exact_mod_cast hjn)
      rwa [inv_div] at h
    have h6 : ((n : ℝ) / j) ^ ‖A‖ ≤ (((n + 1 : ℕ) : ℝ) / j) ^ ‖A‖ := by
      refine Real.rpow_le_rpow (by positivity) ?_ (norm_nonneg _)
      refine div_le_div_of_nonneg_right ?_ hj'.le
      push_cast
      linarith
    rw [windowProd_succ A hjn, h2, h3, sum_Ico_succ_top hjn, mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖(1 - ((n : ℝ) + 1)⁻¹ • A) * (windowProd A j n - algPow A ((j : ℝ) / n))‖
          ≤ ‖1 - ((n : ℝ) + 1)⁻¹ • A‖ * ‖windowProd A j n - algPow A ((j : ℝ) / n)‖ :=
            norm_mul_le _ _
        _ ≤ (((n : ℝ) + 1) / n) ^ ‖A‖ *
              (stepConst A * ((n : ℝ) / j) ^ ‖A‖ * ∑ i ∈ Ico j n, ((i : ℝ) ^ 2)⁻¹) :=
            mul_le_mul (norm_one_sub_smul_le h1 hn) ih (norm_nonneg _) (by positivity)
        _ = _ := by
            rw [h4]
            ring
    · calc ‖((1 - ((n : ℝ) + 1)⁻¹ • A) - algPow A ((n : ℝ) / (n + 1))) * algPow A ((j : ℝ) / n)‖
          ≤ ‖(1 - ((n : ℝ) + 1)⁻¹ • A) - algPow A ((n : ℝ) / (n + 1))‖ *
              ‖algPow A ((j : ℝ) / n)‖ := norm_mul_le _ _
        _ ≤ (stepConst A * ((n : ℝ) ^ 2)⁻¹) * (((n + 1 : ℕ) : ℝ) / j) ^ ‖A‖ :=
            mul_le_mul (norm_one_sub_smul_sub_algPow_le hn) (h5.trans h6) (norm_nonneg _)
              (mul_nonneg hC (by positivity))
        _ = _ := by ring

end Power

section Window

variable {L : ℝ}

 
theorem half_div_le_floor (hL : 1 ≤ L) {n : ℕ} (hn : 2 * L ≤ n) :
    (n : ℝ) / (2 * L) ≤ (⌊(n : ℝ) / L⌋₊ : ℝ) := by
  have hL0 : 0 < L := by linarith
  have h1 := (Nat.lt_floor_add_one ((n : ℝ) / L)).le
  have h2 : 1 ≤ (n : ℝ) / (2 * L) := by rwa [one_le_div (by positivity)]
  have h3 : (n : ℝ) / L = (n : ℝ) / (2 * L) + (n : ℝ) / (2 * L) := by
    field_simp
    ring
  linarith

theorem floor_pos (hL : 1 ≤ L) {n : ℕ} (hn : 2 * L ≤ n) : 0 < ⌊(n : ℝ) / L⌋₊ := by
  have hL0 : 0 < L := by linarith
  refine Nat.floor_pos.2 ?_
  rw [one_le_div hL0]
  linarith

theorem floor_le_self (hL : 1 ≤ L) (n : ℕ) : ⌊(n : ℝ) / L⌋₊ ≤ n := by
  refine Nat.floor_le_of_le ?_
  exact div_le_self n.cast_nonneg hL

theorem tendsto_floor_div (hL : 1 ≤ L) :
    Tendsto (fun n : ℕ => ⌊(n : ℝ) / L⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by linarith))

theorem eventually_window (L : ℝ) : ∀ᶠ n : ℕ in atTop, 2 * L ≤ (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually_ge_atTop _

 
theorem div_le_of_floor_le (hL : 1 ≤ L) {n j : ℕ} (hn : 2 * L ≤ n) (hj : ⌊(n : ℝ) / L⌋₊ ≤ j) :
    (n : ℝ) / j ≤ 2 * L := by
  have hL0 : 0 < L := by linarith
  have h1 : 0 < j := (floor_pos hL hn).trans_le hj
  have h1' : (0 : ℝ) < j := by exact_mod_cast h1
  have h2 : (n : ℝ) / (2 * L) ≤ j := (half_div_le_floor hL hn).trans (by exact_mod_cast hj)
  rw [div_le_iff₀ h1']
  rw [div_le_iff₀ (by positivity)] at h2
  linarith

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {A : 𝔸}

 
theorem norm_windowProd_le_of_floor_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (hL : 1 ≤ L) {n j : ℕ}
    (hn : 2 * L ≤ n) (hj : ⌊(n : ℝ) / L⌋₊ ≤ j) (hjn : j ≤ n) :
    ‖windowProd A j n‖ ≤ (2 * L) ^ ‖A‖ := by
  have h2 : 0 < j := (floor_pos hL hn).trans_le hj
  exact (norm_windowProd_le h1 h2 hjn).trans
    (Real.rpow_le_rpow (by positivity) (div_le_of_floor_le hL hn hj) (norm_nonneg _))



theorem eventually_norm_windowProd_sub_algPow_le [CompleteSpace 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1)
    (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j, ⌊(n : ℝ) / L⌋₊ ≤ j → j ≤ n →
      ‖windowProd A j n - algPow A ((j : ℝ) / n)‖ ≤ ε := by
  have hC := stepConst_nonneg (A := A)
  have h2 : Tendsto (fun n : ℕ => stepConst A * (2 * L) ^ ‖A‖ * (2 / (⌊(n : ℝ) / L⌋₊ : ℝ))) atTop
      (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_floor_div hL))).const_mul
        (stepConst A * (2 * L) ^ ‖A‖)
    rwa [mul_zero] at h
  filter_upwards [h2.eventually (eventually_le_nhds hε), eventually_window L] with n h3 hn j hj hjn
  have hk := floor_pos hL hn
  have hj0 : 0 < j := hk.trans_le hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  have hk' : (0 : ℝ) < (⌊(n : ℝ) / L⌋₊ : ℝ) := by exact_mod_cast hk
  refine (norm_windowProd_sub_algPow_le h1 hj0 hjn).trans (le_trans ?_ h3)
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (div_le_of_floor_le hL hn hj) (norm_nonneg _)) hC) ?_ (sum_nonneg fun i _ => by positivity)
    (mul_nonneg hC (by positivity))
  have h4 : ∑ i ∈ Ico j n, ((i : ℝ) ^ 2)⁻¹ ≤ 2 / j := by
    have h5 : Ico j n = Ioo (j - 1) n := by
      ext i
      simp only [mem_Ico, mem_Ioo]
      omega
    have h6 := sum_Ioo_inv_sq_le (α := ℝ) (j - 1) n
    rw [← h5, Nat.cast_sub hj0] at h6
    simpa using h6
  refine h4.trans (div_le_div_of_nonneg_left (by norm_num) hk' ?_)
  exact_mod_cast hj

end Window

end CovarianceLoss.SpectralCollapse
