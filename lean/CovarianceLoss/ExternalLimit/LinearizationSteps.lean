import CovarianceLoss.ExternalLimit.GeneralRows

































namespace CovarianceLoss.ExternalLimit

open Filter Finset
open scoped Topology RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {γ : ℕ → ℝ} {A : H →L[ℝ] H} {c κ K : ℝ} {N : ℕ}

 
theorem StepContraction.half (hS : StepContraction γ A c κ K N) :
    StepContraction γ A c (κ / 2) K N where
  pos := hS.pos
  tendsto_zero := hS.tendsto_zero
  diverge := hS.diverge
  ratio := hS.ratio
  rate_pos := half_pos hS.rate_pos
  one_le := hS.one_le
  contraction n hn := by
    have h := mul_nonneg hS.rate_pos.le (hS.pos n).le
    exact (hS.contraction n hn).trans (by linarith)
  ratio_bound := hS.ratio_bound
  le_two_mul := hS.le_two_mul
  le_two_mul' := hS.le_two_mul'

 
theorem StepContraction.stepRec_half_pos (hS : StepContraction γ A c κ K N) {ζ : ℕ → ℝ}
    (hζ : ∀ k, 0 ≤ ζ k) (n : ℕ) : 0 < stepRec γ (κ / 2) N 1 ζ n := by
  induction n with
  | zero =>
    rw [stepRec_of_le (Nat.zero_le N)]
    exact one_pos
  | succ n ih =>
    by_cases hn : N ≤ n
    · rw [stepRec_succ hn]
      have h1 := hS.rate_mul_le_one hn
      have h2 := mul_pos hS.rate_pos (hS.pos n)
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ih)
        (mul_nonneg (hS.pos n).le (hζ n))
    · rw [stepRec_of_le (by omega)]
      exact one_pos





theorem StepContraction.exists_le_mul_stepRec_half (hS : StepContraction γ A c κ K N)
    {x ζ : ℕ → ℝ} {M : ℝ} {N₁ : ℕ} (hN₁ : N ≤ N₁) (hζ : ∀ k, 0 ≤ ζ k)
    (h : ∀ n, N₁ ≤ n → x (n + 1) ≤ (1 - κ / 2 * γ (n + 1)) * x n + γ (n + 1) * (M * ζ n)) :
    ∃ M', M ≤ M' ∧ 0 ≤ M' ∧ ∀ n, N₁ ≤ n → x n ≤ M' * stepRec γ (κ / 2) N 1 ζ n := by
  have hs := hS.stepRec_half_pos hζ
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ,
      M' = max (max M 0) (x N₁ / stepRec γ (κ / 2) N 1 ζ N₁) := ⟨_, rfl⟩
  have hM : M ≤ M' := by
    rw [hM']
    exact (le_max_left _ _).trans (le_max_left _ _)
  have h0 : 0 ≤ M' := by
    rw [hM']
    exact (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨M', hM, h0, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : x N₁ / stepRec γ (κ / 2) N 1 ζ N₁ ≤ M' := by
      rw [hM']
      exact le_max_right _ _
    exact (div_le_iff₀ (hs N₁)).1 h1
  | succ n hn ih =>
    have hNn : N ≤ n := hN₁.trans hn
    have h1 := hS.rate_mul_le_one hNn
    have h2 := mul_pos hS.rate_pos (hS.pos n)
    have h3 : (0 : ℝ) ≤ 1 - κ / 2 * γ (n + 1) := by linarith
    have h4 := mul_le_mul_of_nonneg_left ih h3
    have h5 : γ (n + 1) * (M * ζ n) ≤ γ (n + 1) * (M' * ζ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (hζ n)) (hS.pos n).le
    rw [stepRec_succ hNn]
    calc x (n + 1) ≤ (1 - κ / 2 * γ (n + 1)) * x n + γ (n + 1) * (M * ζ n) := h n hn
      _ ≤ (1 - κ / 2 * γ (n + 1)) * (M' * stepRec γ (κ / 2) N 1 ζ n) +
            γ (n + 1) * (M' * ζ n) := add_le_add h4 h5
      _ = _ := by ring





theorem StepContraction.scaled_sub_sum_succ (hS : StepContraction γ A c κ K N) {y ξ r : ℕ → H}
    {n : ℕ} (hn : N ≤ n)
    (hrec : y (n + 1) = (1 - γ (n + 1) • A) (y n) + γ (n + 1) • (ξ n + r n)) :
    (√(γ (n + 1)))⁻¹ • y (n + 1) - ∑ k ∈ range (n + 1), rowOp γ A N (n + 1) k (ξ k) =
      √(γ n / γ (n + 1)) • (1 - γ (n + 1) • A)
        ((√(γ n))⁻¹ • y n - ∑ k ∈ range n, rowOp γ A N n k (ξ k)) + √(γ (n + 1)) • r n := by
  have hg := hS.pos n
  have hgn := hS.pos_of_le hn
  have e1 : (√(γ (n + 1)))⁻¹ = √(γ n / γ (n + 1)) * (√(γ n))⁻¹ := by
    rw [Real.sqrt_div hgn.le, div_mul_eq_mul_div, mul_inv_cancel₀ (Real.sqrt_pos.2 hgn).ne',
      one_div]
  have e2 : (√(γ (n + 1)))⁻¹ * γ (n + 1) = √(γ (n + 1)) := inv_sqrt_mul_self hg
  have e3 : ∑ k ∈ range (n + 1), rowOp γ A N (n + 1) k (ξ k) =
      √(γ n / γ (n + 1)) • (1 - γ (n + 1) • A) (∑ k ∈ range n, rowOp γ A N n k (ξ k)) +
        √(γ (n + 1)) • ξ n := by
    rw [sum_range_succ, rowOp_succ_self γ A hn, map_sum, smul_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [rowOp_succ_of_ne γ A N (mem_range.1 hk).ne]
    rfl
  rw [e3, hrec, map_sub, map_smul, smul_add, smul_smul, e2, e1, smul_sub, smul_smul, smul_add]
  abel







theorem StepContraction.exists_inv_sqrt_mul_norm_le (hS : StepContraction γ A c κ K N)
    {y ξ r G : ℕ → H} {ε d ζ : ℕ → ℝ} {M : ℝ} {N₁ : ℕ} (hN₁ : N ≤ N₁) (hζ : ∀ n, 0 ≤ ζ n)
    (hd0 : ∀ n, 0 ≤ d n)
    (hrec : ∀ n, N₁ ≤ n →
      y (n + 1) = (1 - γ (n + 1) • A) (y n) + γ (n + 1) • (ξ n + (r n + G n)))
    (hr : ∀ n, N₁ ≤ n → (√(γ (n + 1)))⁻¹ * ‖r n‖ ≤ M * ζ n)
    (hd : ∀ n, N₁ ≤ n → (√(γ n))⁻¹ * d n ≤ M * ζ n)
    (hZ : ∀ n, N₁ ≤ n → |ε n| * ‖∑ k ∈ range n, rowOp γ A N n k (ξ k)‖ ≤ M * ζ n)
    (hε : ∀ n, N₁ ≤ n → |ε n| ≤ κ / 4) (hε1 : ∀ n, N₁ ≤ n → |ε n| ≤ 1)
    (hG : ∀ n, N₁ ≤ n → ‖G n‖ ≤ |ε n| * (‖y n‖ + d n)) :
    ∃ M', ∀ n, N₁ ≤ n →
      (√(γ (n + 1)))⁻¹ * ‖G n‖ ≤ M' * (ζ n + stepRec γ (κ / 2) N 1 ζ n) := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℕ → H, Z = fun n => ∑ k ∈ range n, rowOp γ A N n k (ξ k) :=
    ⟨_, rfl⟩
  have hZn (n : ℕ) : Z n = ∑ k ∈ range n, rowOp γ A N n k (ξ k) := by rw [hZdef]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → H, ρ = fun n => (√(γ n))⁻¹ • y n - Z n := ⟨_, rfl⟩
  have hρn (n : ℕ) : ρ n = (√(γ n))⁻¹ • y n - Z n := by rw [hρ]
  have hMζ (n : ℕ) : M * ζ n ≤ |M| * ζ n :=
    mul_le_mul_of_nonneg_right (le_abs_self M) (hζ n)
  have hstar (n : ℕ) (hn : N₁ ≤ n) :
      (√(γ (n + 1)))⁻¹ * ‖G n‖ ≤ 2 * |ε n| * ‖ρ n‖ + 4 * (|M| * ζ n) := by
    have hNn : N ≤ n := hN₁.trans hn
    have hsn : 0 < √(γ n) := Real.sqrt_pos.2 (hS.pos_of_le hNn)
    have hsg : 0 < √(γ (n + 1)) := Real.sqrt_pos.2 (hS.pos n)
    have h2 := hS.sqrt_le_two_mul' hNn
    have he0 := abs_nonneg (ε n)
    have ha0 : 0 ≤ (√(γ (n + 1)))⁻¹ := inv_nonneg.2 hsg.le
    have ey : y n = √(γ n) • (ρ n + Z n) := by
      rw [hρn, sub_add_cancel, smul_smul, mul_inv_cancel₀ hsn.ne', one_smul]
    have hy : ‖y n‖ ≤ √(γ n) * (‖ρ n‖ + ‖Z n‖) := by
      have e : ‖y n‖ = √(γ n) * ‖ρ n + Z n‖ := by
        rw [← Real.norm_of_nonneg hsn.le, ← norm_smul, ← ey]
      rw [e]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hsn.le
    have h3 : (√(γ (n + 1)))⁻¹ * √(γ n) ≤ 2 := by
      rw [inv_mul_le_iff₀ hsg]
      linarith
    have h4 : (√(γ (n + 1)))⁻¹ ≤ 2 * (√(γ n))⁻¹ := by
      have h5 := mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 hsn.le)
      rwa [mul_assoc, mul_inv_cancel₀ hsn.ne', mul_one] at h5
    have k1 : ‖G n‖ ≤ |ε n| * (√(γ n) * (‖ρ n‖ + ‖Z n‖) + d n) :=
      (hG n hn).trans (mul_le_mul_of_nonneg_left (add_le_add_left hy _) he0)
    have k4 : |ε n| * ((√(γ (n + 1)))⁻¹ * √(γ n)) * (‖ρ n‖ + ‖Z n‖) ≤
        |ε n| * 2 * (‖ρ n‖ + ‖Z n‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 he0)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have k6 : (√(γ (n + 1)))⁻¹ * d n ≤ 2 * ((√(γ n))⁻¹ * d n) :=
      (mul_le_mul_of_nonneg_right h4 (hd0 n)).trans (le_of_eq (mul_assoc _ _ _))
    have k5 : |ε n| * ((√(γ (n + 1)))⁻¹ * d n) ≤ 1 * (2 * ((√(γ n))⁻¹ * d n)) :=
      mul_le_mul (hε1 n hn) k6 (mul_nonneg ha0 (hd0 n)) zero_le_one
    have q1 : |ε n| * ‖Z n‖ ≤ |M| * ζ n := by
      rw [hZn]
      exact (hZ n hn).trans (hMζ n)
    have q2 := (hd n hn).trans (hMζ n)
    calc (√(γ (n + 1)))⁻¹ * ‖G n‖
        ≤ (√(γ (n + 1)))⁻¹ * (|ε n| * (√(γ n) * (‖ρ n‖ + ‖Z n‖) + d n)) :=
          mul_le_mul_of_nonneg_left k1 ha0
      _ = |ε n| * ((√(γ (n + 1)))⁻¹ * √(γ n)) * (‖ρ n‖ + ‖Z n‖) +
            |ε n| * ((√(γ (n + 1)))⁻¹ * d n) := by ring
      _ ≤ |ε n| * 2 * (‖ρ n‖ + ‖Z n‖) + 1 * (2 * ((√(γ n))⁻¹ * d n)) := add_le_add k4 k5
      _ = 2 * |ε n| * ‖ρ n‖ + 2 * (|ε n| * ‖Z n‖) + 2 * ((√(γ n))⁻¹ * d n) := by ring
      _ ≤ 2 * |ε n| * ‖ρ n‖ + 4 * (|M| * ζ n) := by linarith
  have hnorm (n : ℕ) (hn : N₁ ≤ n) :
      ‖ρ (n + 1)‖ ≤ (1 - κ / 2 * γ (n + 1)) * ‖ρ n‖ + γ (n + 1) * (5 * |M| * ζ n) := by
    have hNn : N ≤ n := hN₁.trans hn
    have hg := hS.pos n
    have e2 : γ (n + 1) * (√(γ (n + 1)))⁻¹ = √(γ (n + 1)) := by
      rw [mul_comm, inv_sqrt_mul_self hg]
    have hstep : ρ (n + 1) = √(γ n / γ (n + 1)) • (1 - γ (n + 1) • A) (ρ n) +
        √(γ (n + 1)) • (r n + G n) := by
      rw [hρn, hρn, hZn, hZn]
      exact hS.scaled_sub_sum_succ (r := fun n => r n + G n) hNn (hrec n hn)
    have e4 : √(γ (n + 1)) * (‖r n‖ + ‖G n‖) =
        γ (n + 1) * ((√(γ (n + 1)))⁻¹ * ‖r n‖ + (√(γ (n + 1)))⁻¹ * ‖G n‖) := by
      rw [← mul_add, ← mul_assoc, e2]
    have hrn := (hr n hn).trans (hMζ n)
    have q1 : γ (n + 1) * (2 * |ε n| * ‖ρ n‖) ≤ γ (n + 1) * (2 * (κ / 4) * ‖ρ n‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hε n hn) zero_le_two) (norm_nonneg _)) hg.le
    rw [hstep]
    calc ‖√(γ n / γ (n + 1)) • (1 - γ (n + 1) • A) (ρ n) + √(γ (n + 1)) • (r n + G n)‖
        ≤ ‖√(γ n / γ (n + 1)) • (1 - γ (n + 1) • A) (ρ n)‖ + ‖√(γ (n + 1)) • (r n + G n)‖ :=
          norm_add_le _ _
      _ ≤ √(γ n / γ (n + 1)) * (‖1 - γ (n + 1) • A‖ * ‖ρ n‖) +
            √(γ (n + 1)) * (‖r n‖ + ‖G n‖) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact add_le_add (mul_le_mul_of_nonneg_left
            ((1 - γ (n + 1) • A).le_opNorm _) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _))
      _ = √(γ n / γ (n + 1)) * ‖1 - γ (n + 1) • A‖ * ‖ρ n‖ +
            γ (n + 1) * ((√(γ (n + 1)))⁻¹ * ‖r n‖ + (√(γ (n + 1)))⁻¹ * ‖G n‖) := by
          rw [e4, mul_assoc]
      _ ≤ (1 - κ * γ (n + 1)) * ‖ρ n‖ +
            γ (n + 1) * (|M| * ζ n + (2 * |ε n| * ‖ρ n‖ + 4 * (|M| * ζ n))) :=
          add_le_add (mul_le_mul_of_nonneg_right (hS.contraction n hNn) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (add_le_add hrn (hstar n hn)) hg.le)
      _ ≤ (1 - κ / 2 * γ (n + 1)) * ‖ρ n‖ + γ (n + 1) * (5 * |M| * ζ n) := by linarith
  obtain ⟨M', hMM', hM'0, hle⟩ := hS.exists_le_mul_stepRec_half hN₁ hζ
    (x := fun n => ‖ρ n‖) (M := 5 * |M|) hnorm
  refine ⟨2 * M', fun n hn => ?_⟩
  have p1 : |ε n| * ‖ρ n‖ ≤ 1 * (M' * stepRec γ (κ / 2) N 1 ζ n) :=
    mul_le_mul (hε1 n hn) (hle n hn) (norm_nonneg _) zero_le_one
  have p2 : 4 * |M| * ζ n ≤ M' * ζ n :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg M]) (hζ n)
  have p3 := mul_nonneg hM'0 (hζ n)
  have p4 := hstar n hn
  linarith



theorem exists_forall_le_mul_of_forall_ge {a b : ℕ → ℝ} (hb : ∀ n, 0 < b n) {M : ℝ} {N₁ : ℕ}
    (h : ∀ n, N₁ ≤ n → a n ≤ M * b n) : ∃ M', ∀ n, a n ≤ M' * b n := by
  induction N₁ generalizing M with
  | zero => exact ⟨M, fun n => h n (Nat.zero_le n)⟩
  | succ j ih =>
    refine ih (M := max M (a j / b j)) fun n hn => ?_
    rcases hn.eq_or_lt with rfl | hlt
    · calc a j = a j / b j * b j := (div_mul_cancel₀ _ (hb j).ne').symm
        _ ≤ max M (a j / b j) * b j :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (hb j).le
    · exact (h n hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb n).le)

end CovarianceLoss.ExternalLimit
