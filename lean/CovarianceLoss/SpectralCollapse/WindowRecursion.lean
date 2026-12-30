import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Module.Seminorm.Basic















namespace CovarianceLoss.SpectralCollapse

open Finset

section Localization

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (N : Seminorm ℝ V) {a m : ℝ} {k n : ℕ}
  {θ S L : ℕ → V}



theorem mul_le_of_window (ha : 0 ≤ a)
    (hrec : ∀ i, k ≤ i → i < n → θ (i + 1) = θ i + (S (i + 1) - S i) - (a + i + 1)⁻¹ • L i)
    (hL : ∀ i, k ≤ i → i < n → N (L i) ≤ N (θ i))
    (hS : ∀ i, k ≤ i → i ≤ n → N (S i - S n) ≤ m) {j : ℕ} (hkj : k ≤ j) (hjn : j ≤ n) :
    (a + j) * N (θ j) ≤ (a + n) * (N (θ n) + m) := by
  have hstep (i : ℕ) (h1 : k ≤ i) (h2 : i < n) :
      (a + i) * (N (θ i - S i + S n) + m) ≤
        (a + (i + 1 : ℕ)) * (N (θ (i + 1) - S (i + 1) + S n) + m) := by
    have hpos : (0 : ℝ) < a + i + 1 := by positivity
    have h3 : θ i - S i + S n = θ (i + 1) - S (i + 1) + S n + (a + i + 1)⁻¹ • L i := by
      rw [hrec i h1 h2]
      abel
    have h4 : θ i = θ i - S i + S n + (S i - S n) := by abel
    have h5 : N (θ i) ≤ N (θ i - S i + S n) + m := by
      calc N (θ i) = N (θ i - S i + S n + (S i - S n)) := by rw [← h4]
        _ ≤ N (θ i - S i + S n) + N (S i - S n) := map_add_le_add N _ _
        _ ≤ N (θ i - S i + S n) + m := by linarith [hS i h1 h2.le]
    have h6 : N (θ i - S i + S n) ≤ N (θ (i + 1) - S (i + 1) + S n) +
        (a + i + 1)⁻¹ * (N (θ i - S i + S n) + m) := by
      calc N (θ i - S i + S n)
          = N (θ (i + 1) - S (i + 1) + S n + (a + i + 1)⁻¹ • L i) := by rw [← h3]
        _ ≤ N (θ (i + 1) - S (i + 1) + S n) + N ((a + i + 1)⁻¹ • L i) := map_add_le_add N _ _
        _ = N (θ (i + 1) - S (i + 1) + S n) + (a + i + 1)⁻¹ * N (L i) := by
            rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
        _ ≤ _ := by
            gcongr
            exact (hL i h1 h2).trans h5
    have h7 : (a + i + 1) * (N (θ i - S i + S n)) ≤
        (a + i + 1) * N (θ (i + 1) - S (i + 1) + S n) + (N (θ i - S i + S n) + m) := by
      calc (a + i + 1) * (N (θ i - S i + S n))
          ≤ (a + i + 1) * (N (θ (i + 1) - S (i + 1) + S n) +
              (a + i + 1)⁻¹ * (N (θ i - S i + S n) + m)) := by gcongr
        _ = _ := by
            rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    push_cast
    linarith
  have hchain' (l : ℕ) (hl : j ≤ l) : l ≤ n → (a + j) * (N (θ j - S j + S n) + m) ≤
      (a + l) * (N (θ l - S l + S n) + m) := by
    induction l, hl using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ l hl ih => exact fun hln => (ih (by omega)).trans (hstep l (by omega) (by omega))
  have hchain := hchain' n hjn le_rfl
  rw [sub_add_cancel] at hchain
  refine le_trans ?_ hchain
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc N (θ j) = N (θ j - S j + S n + (S j - S n)) := by congr 1; abel
    _ ≤ N (θ j - S j + S n) + N (S j - S n) := map_add_le_add N _ _
    _ ≤ _ := by linarith [hS j hkj hjn]

end Localization

section Scalar

 
theorem eq_prod_mul_add_sum {A : Type*} [CommRing A] {z c w : ℕ → A} {k n : ℕ} (hkn : k ≤ n)
    (hrec : ∀ i, k ≤ i → i < n → z (i + 1) = c i * z i + w i) :
    z n = (∏ i ∈ Ico k n, c i) * z k + ∑ i ∈ Ico k n, (∏ j ∈ Ico (i + 1) n, c j) * w i := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    have h1 : ∑ i ∈ Ico k n, (∏ j ∈ Ico (i + 1) (n + 1), c j) * w i =
        c n * ∑ i ∈ Ico k n, (∏ j ∈ Ico (i + 1) n, c j) * w i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [prod_Ico_succ_top (by have := (mem_Ico.1 hi).2; omega)]
      ring
    rw [hrec n hkn (Nat.lt_succ_self n), ih fun i h1 h2 => hrec i h1 (h2.trans (Nat.lt_succ_self n)),
      sum_Ico_succ_top hkn, prod_Ico_succ_top hkn, h1, Ico_self, prod_empty]
    ring

 
noncomputable def transfer (a : ℝ) (lam : ℂ) (j n : ℕ) : ℂ :=
  ∏ i ∈ Ico j n, (1 - lam * ((a + i + 1)⁻¹ : ℝ))

variable {a : ℝ} {lam : ℂ}

 
theorem norm_one_sub_mul_le (h1 : ‖lam‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖1 - lam * (t : ℂ)‖ ≤ 1 + t := by
  calc ‖1 - lam * (t : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖lam * (t : ℂ)‖ := norm_sub_le _ _
    _ = 1 + ‖lam‖ * t := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    _ ≤ 1 + 1 * t := by gcongr
    _ = 1 + t := by rw [one_mul]

 
theorem one_sub_le_norm_one_sub_mul_sq (hre : lam.re ≤ 1 / 2) {t : ℝ} (ht : 0 ≤ t) :
    1 - t ≤ ‖1 - lam * (t : ℂ)‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, zero_add, zero_sub]
  nlinarith [sq_nonneg (lam.re * t), sq_nonneg (lam.im * t), mul_nonneg ht (sub_nonneg.2 hre)]

 
theorem norm_transfer_le (ha : 0 ≤ a) (h1 : ‖lam‖ ≤ 1) {j n : ℕ} (hjn : j ≤ n) :
    ‖transfer a lam j n‖ ≤ (a + n + 1) / (a + j + 1) := by
  induction n, hjn using Nat.le_induction with
  | base =>
    have : (0 : ℝ) < a + j + 1 := by positivity
    simp [transfer, div_self this.ne']
  | succ n hjn ih =>
    have hn : (0 : ℝ) < a + n + 1 := by positivity
    have hj : (0 : ℝ) < a + j + 1 := by positivity
    rw [transfer, prod_Ico_succ_top hjn, norm_mul]
    calc _ ≤ (a + n + 1) / (a + j + 1) * (1 + (a + n + 1)⁻¹) := by
          exact mul_le_mul ih (norm_one_sub_mul_le h1 (inv_nonneg.2 hn.le)) (norm_nonneg _)
            (by positivity)
      _ = (a + (n + 1 : ℕ) + 1) / (a + j + 1) := by
          push_cast
          field_simp
          ring

 
theorem le_norm_transfer_sq (hre : lam.re ≤ 1 / 2) {j n : ℕ} (hjn : j ≤ n) (hj : 0 < a + j) :
    (a + j) / (a + n) ≤ ‖transfer a lam j n‖ ^ 2 := by
  induction n, hjn using Nat.le_induction with
  | base => simp [transfer, div_self hj.ne']
  | succ n hjn ih =>
    have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
    have hn : (0 : ℝ) < a + n := by linarith
    have hn1 : (0 : ℝ) < a + n + 1 := by linarith
    have h2 : (1 : ℝ) - (a + n + 1)⁻¹ = (a + n) / (a + n + 1) := by
      rw [eq_div_iff hn1.ne', sub_mul, inv_mul_cancel₀ hn1.ne']
      ring
    rw [transfer, prod_Ico_succ_top hjn, norm_mul, mul_pow]
    calc (a + j) / (a + (n + 1 : ℕ)) = (a + j) / (a + n) * (1 - (a + n + 1)⁻¹) := by
          rw [h2, div_mul_div_cancel₀ hn.ne', Nat.cast_add, Nat.cast_one, add_assoc]
      _ ≤ _ := by
          refine mul_le_mul ih (one_sub_le_norm_one_sub_mul_sq hre (inv_nonneg.2 hn1.le)) ?_
            (sq_nonneg _)
          rw [h2]
          positivity

end Scalar

section Sums

variable {a : ℝ} {k n : ℕ}

 
theorem sum_gain_sq_le (hk : 0 < a + k) (hkn : k ≤ n) :
    ∑ i ∈ Ico k n, ((a + i + 1)⁻¹ : ℝ) ^ 2 ≤ (a + k)⁻¹ := by
  have h : ∑ i ∈ Ico k n, ((a + i + 1)⁻¹ : ℝ) ^ 2 ≤ (a + k)⁻¹ - (a + n)⁻¹ := by
    induction n, hkn using Nat.le_induction with
    | base => simp
    | succ n hkn ih =>
      have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
      have hn : (0 : ℝ) < a + n := by linarith
      have hn1 : (0 : ℝ) < a + n + 1 := by linarith
      rw [sum_Ico_succ_top hkn]
      have h1 : ((a + n + 1)⁻¹ : ℝ) ^ 2 ≤ (a + n)⁻¹ - (a + (n + 1 : ℕ))⁻¹ := by
        push_cast
        rw [← add_assoc, inv_sub_inv hn.ne' hn1.ne', inv_pow, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have : (0 : ℝ) ≤ (a + n)⁻¹ := inv_nonneg.2 (by linarith)
  linarith

 
theorem log_le_sum_gain (ha : 0 ≤ a) (hkn : k ≤ n) :
    Real.log ((a + n + 1) / (a + k + 1)) ≤ ∑ i ∈ Ico k n, ((a + i + 1)⁻¹ : ℝ) := by
  have hk : (0 : ℝ) < a + k + 1 := by positivity
  induction n, hkn using Nat.le_induction with
  | base => simp [div_self hk.ne']
  | succ n hkn ih =>
    have hn : (0 : ℝ) < a + n + 1 := by positivity
    rw [sum_Ico_succ_top hkn]
    have h1 : (a + (n + 1 : ℕ) + 1) / (a + k + 1) =
        (a + n + 1) / (a + k + 1) * (1 + (a + n + 1)⁻¹) := by
      push_cast
      field_simp
      ring
    rw [h1, Real.log_mul (by positivity) (by positivity)]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (a + n + 1)⁻¹ by positivity)
    linarith

 
theorem sum_gain_mul_le (ha : 0 ≤ a) (hkn : k ≤ n) :
    ∑ i ∈ Ico k n, ((a + i + 1)⁻¹ : ℝ) * ((a + n + 1) / (a + (i + 1 : ℕ) + 1)) ≤
      (a + n + 1) / (a + k + 1) := by
  have h (l : ℕ) (hl : k ≤ l) :
      ∑ i ∈ Ico k l, ((a + i + 1)⁻¹ : ℝ) * ((a + n + 1) / (a + (i + 1 : ℕ) + 1)) =
        (a + n + 1) / (a + k + 1) - (a + n + 1) / (a + l + 1) := by
    induction l, hl using Nat.le_induction with
    | base => simp
    | succ l hl ih =>
      have h1 : (0 : ℝ) < a + l + 1 := by positivity
      have h2 : (0 : ℝ) < a + (l + 1 : ℕ) + 1 := by positivity
      rw [sum_Ico_succ_top hl, ih]
      have h3 : ((a + l + 1)⁻¹ : ℝ) * ((a + n + 1) / (a + (l + 1 : ℕ) + 1)) =
          (a + n + 1) / (a + l + 1) - (a + n + 1) / (a + (l + 1 : ℕ) + 1) := by
        push_cast at h2 ⊢
        field_simp
        ring
      rw [h3]
      ring
  rw [h n hkn]
  have : (0 : ℝ) ≤ (a + n + 1) / (a + n + 1) := by positivity
  linarith

end Sums

end CovarianceLoss.SpectralCollapse
