import CovarianceLoss.ExternalLimit.GeneralSteps
import CovarianceLoss.ExternalLimit.Conjugation






































namespace CovarianceLoss.ExternalLimit

open Filter Finset
open scoped Topology RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Weights

variable {γ : ℕ → ℝ} {A : H →L[ℝ] H} {c κ K : ℝ} {N : ℕ}




noncomputable def rowOp (γ : ℕ → ℝ) (A : H →L[ℝ] H) (N : ℕ) : ℕ → ℕ → H →L[ℝ] H
  | 0, _ => 0
  | n + 1, k =>
    if k = n then (if N ≤ n then √(γ (n + 1)) • 1 else 0)
    else √(γ n / γ (n + 1)) • ((1 - γ (n + 1) • A) * rowOp γ A N n k)

theorem rowOp_succ_self (γ : ℕ → ℝ) (A : H →L[ℝ] H) {N n : ℕ} (hn : N ≤ n) :
    rowOp γ A N (n + 1) n = √(γ (n + 1)) • 1 := by
  rw [rowOp, ite_eq_left rfl, ite_eq_left hn]

theorem rowOp_succ_of_ne (γ : ℕ → ℝ) (A : H →L[ℝ] H) (N : ℕ) {n k : ℕ} (h : k ≠ n) :
    rowOp γ A N (n + 1) k =
      √(γ n / γ (n + 1)) • ((1 - γ (n + 1) • A) * rowOp γ A N n k) := by
  rw [rowOp, ite_eq_right h]

theorem rowOp_of_le (γ : ℕ → ℝ) (A : H →L[ℝ] H) {N n : ℕ} (hn : n ≤ N) (k : ℕ) :
    rowOp γ A N n k = 0 := by
  induction n with
  | zero => rw [rowOp]
  | succ n ih =>
    by_cases hk : k = n
    · rw [hk, rowOp, ite_eq_left rfl, ite_eq_right (by omega)]
    · rw [rowOp_succ_of_ne γ A N hk, ih (by omega), mul_zero, smul_zero]

 
noncomputable def rowBound (γ : ℕ → ℝ) (κ : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if N ≤ n then max ((1 - κ * γ (n + 1)) * rowBound γ κ N n) (√(γ (n + 1))) else 0

theorem rowBound_nonneg (γ : ℕ → ℝ) (κ : ℝ) (N n : ℕ) : 0 ≤ rowBound γ κ N n := by
  cases n with
  | zero => rw [rowBound]
  | succ n =>
    rw [rowBound]
    split_ifs
    · exact le_max_of_le_right (Real.sqrt_nonneg _)
    · exact le_rfl

 
theorem StepContraction.norm_rowOp_succ_le (hS : StepContraction γ A c κ K N) {n k : ℕ}
    (hn : N ≤ n) (hk : k ≠ n) :
    ‖rowOp γ A N (n + 1) k‖ ≤ (1 - κ * γ (n + 1)) * ‖rowOp γ A N n k‖ := by
  rw [rowOp_succ_of_ne γ A N hk, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc √(γ n / γ (n + 1)) * ‖(1 - γ (n + 1) • A) * rowOp γ A N n k‖
      ≤ √(γ n / γ (n + 1)) * (‖1 - γ (n + 1) • A‖ * ‖rowOp γ A N n k‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Real.sqrt_nonneg _)
    _ = √(γ n / γ (n + 1)) * ‖1 - γ (n + 1) • A‖ * ‖rowOp γ A N n k‖ := (mul_assoc _ _ _).symm
    _ ≤ (1 - κ * γ (n + 1)) * ‖rowOp γ A N n k‖ :=
        mul_le_mul_of_nonneg_right (hS.contraction n hn) (norm_nonneg _)

 
theorem StepContraction.norm_rowOp_le (hS : StepContraction γ A c κ K N) (n k : ℕ) :
    ‖rowOp γ A N n k‖ ≤ rowBound γ κ N n := by
  induction n with
  | zero => rw [rowOp, rowBound, norm_zero]
  | succ n ih =>
    by_cases hn : N ≤ n
    · rw [rowBound, ite_eq_left hn]
      by_cases hk : k = n
      · rw [hk, rowOp_succ_self γ A hn, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact le_max_of_le_right
          (mul_le_of_le_one_right (Real.sqrt_nonneg _) ContinuousLinearMap.norm_id_le)
      · exact le_max_of_le_left ((hS.norm_rowOp_succ_le hn hk).trans
          (mul_le_mul_of_nonneg_left ih (by linarith [hS.rate_mul_le_one hn])))
    · rw [rowOp_of_le γ A (by omega) k, norm_zero]
      exact rowBound_nonneg _ _ _ _

 
theorem StepContraction.tendsto_rowBound (hS : StepContraction γ A c κ K N) :
    Tendsto (rowBound γ κ N) atTop (𝓝 0) := by
  refine hS.tendsto_zero_of_le_max (rowBound_nonneg γ κ N) (e := fun n => √(γ (n + 1))) ?_
    fun n hn => ?_
  · have h := (Real.continuous_sqrt.tendsto 0).comp hS.tendsto_succ
    rwa [Real.sqrt_zero] at h
  · rw [rowBound, ite_eq_left hn]

 
theorem StepContraction.sum_norm_rowOp_sq_le (hS : StepContraction γ A c κ K N) (n : ℕ) :
    ∑ k ∈ range n, ‖rowOp γ A N n k‖ ^ 2 ≤ κ⁻¹ := by
  have hκ := hS.rate_pos
  induction n with
  | zero =>
    rw [range_zero, sum_empty]
    exact inv_nonneg.2 hκ.le
  | succ n ih =>
    by_cases hn : N ≤ n
    · have h1 := hS.rate_mul_le_one hn
      have h0 : (0 : ℝ) ≤ 1 - κ * γ (n + 1) := by linarith
      have hp : 0 ≤ κ * γ (n + 1) := mul_nonneg hκ.le (hS.pos n).le
      have h2 : ∑ k ∈ range n, ‖rowOp γ A N (n + 1) k‖ ^ 2 ≤
          (1 - κ * γ (n + 1)) * ∑ k ∈ range n, ‖rowOp γ A N n k‖ ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun k hk => ?_
        have h3 := hS.norm_rowOp_succ_le hn (mem_range.1 hk).ne
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        have h5 : (0 : ℝ) ≤ ‖rowOp γ A N n k‖ ^ 2 := sq_nonneg _
        nlinarith [mul_nonneg (mul_nonneg h0 hp) h5]
      have h6 : ‖rowOp γ A N (n + 1) n‖ ^ 2 ≤ γ (n + 1) := by
        rw [rowOp_succ_self γ A hn, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (hS.pos n).le]
        exact mul_le_of_le_one_right (hS.pos n).le
          (pow_le_one₀ (norm_nonneg _) ContinuousLinearMap.norm_id_le)
      have h7 := mul_le_mul_of_nonneg_left ih h0
      have h8 : (1 - κ * γ (n + 1)) * κ⁻¹ + γ (n + 1) = κ⁻¹ := by
        rw [sub_mul, one_mul, mul_right_comm, mul_inv_cancel₀ hκ.ne', one_mul, sub_add_cancel]
      rw [sum_range_succ]
      linarith
    · rw [sum_eq_zero fun k _ => by
        rw [rowOp_of_le γ A (by omega) k, norm_zero, zero_pow two_ne_zero]]
      exact inv_nonneg.2 hκ.le



theorem StepContraction.rowOp_eq_mul (hS : StepContraction γ A c κ K N) {n k : ℕ} (hk : N ≤ k)
    (hkn : k + 1 < n) :
    rowOp γ A N n k =
      rowOp γ A N n (k + 1) * ((γ (k + 1) / γ (k + 1 + 1)) • (1 - γ (k + 1 + 1) • A)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + 1 + d := ⟨n - (k + 1 + 1), by omega⟩
  clear hkn
  induction d with
  | zero =>
    have hg1 := hS.pos k
    have hg2 := hS.pos (k + 1)
    have hs2 : 0 < √(γ (k + 1 + 1)) := Real.sqrt_pos.2 hg2
    have e : √(γ (k + 1) / γ (k + 1 + 1)) * √(γ (k + 1)) =
        √(γ (k + 1 + 1)) * (γ (k + 1) / γ (k + 1 + 1)) := by
      refine mul_right_cancel₀ hs2.ne' ?_
      rw [Real.sqrt_div hg1.le, div_mul_eq_mul_div, Real.mul_self_sqrt hg1.le,
        div_mul_cancel₀ _ hs2.ne', mul_right_comm, Real.mul_self_sqrt hg2.le, ← mul_div_assoc,
        mul_div_cancel_left₀ _ hg2.ne']
    rw [add_zero, rowOp_succ_of_ne γ A N (by omega : k ≠ k + 1), rowOp_succ_self γ A hk,
      rowOp_succ_self γ A (by omega : N ≤ k + 1)]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_smul]
    congr 1
    rw [e, mul_comm]
  | succ d ih =>
    rw [← add_assoc, rowOp_succ_of_ne γ A N (by omega), rowOp_succ_of_ne γ A N (by omega), ih,
      smul_mul_assoc, mul_assoc]





theorem sub_smul_sum_succ_eq_of_steps {y ξ r q : ℕ → H} {n : ℕ} (hg : γ (n + 1) ≠ 0)
    (hrec : y (n + 1) = (1 - γ (n + 1) • A) (y n) + γ (n + 1) • (ξ n + (r n + q n))) :
    y (n + 1) - γ (n + 1) • ∑ k ∈ range (n + 1), q k =
      (1 - γ (n + 1) • A) (y n - γ n • ∑ k ∈ range n, q k) +
        γ (n + 1) • (ξ n + (r n + ((γ n / γ (n + 1) - 1) • ∑ k ∈ range n, q k -
          γ n • A (∑ k ∈ range n, q k)))) := by
  obtain ⟨S, hS⟩ : ∃ S : H, S = ∑ k ∈ range n, q k := ⟨_, rfl⟩
  have e1 (x : H) : (1 - γ (n + 1) • A) x = x - γ (n + 1) • A x := rfl
  have e2 : γ (n + 1) • ((γ n / γ (n + 1) - 1) • S) = (γ n - γ (n + 1)) • S := by
    rw [smul_smul, mul_sub, mul_one, mul_div_cancel₀ _ hg]
  rw [sum_range_succ, ← hS, hrec, e1, e1, map_sub, map_smul]
  have e3 : γ (n + 1) • (ξ n + (r n + ((γ n / γ (n + 1) - 1) • S - γ n • A S))) =
      γ (n + 1) • ξ n + γ (n + 1) • r n + (γ n - γ (n + 1)) • S - γ (n + 1) • γ n • A S := by
    rw [smul_add, smul_add, smul_sub, e2]
    abel
  rw [e3]
  module

theorem inv_sqrt_mul_self {x : ℝ} (hx : 0 < x) : (√x)⁻¹ * x = √x := by
  nth_rw 2 [← Real.mul_self_sqrt hx.le]
  rw [inv_mul_cancel_left₀ (Real.sqrt_pos.2 hx).ne']



theorem StepContraction.inv_sqrt_mul_norm_le (hS : StepContraction γ A c κ K N) {n : ℕ}
    (hn : N ≤ n) (x : H) :
    (√(γ (n + 1)))⁻¹ * ‖(γ n / γ (n + 1) - 1) • x - γ n • A x‖ ≤
      2 * (K + ‖A‖) * (√(γ n) * ‖x‖) := by
  have hg := hS.pos n
  have hgn := hS.pos_of_le hn
  have hK := hS.bound_nonneg
  have h1 := hS.sqrt_le_two_mul hn
  have h2 := hS.sqrt_le_two_mul' hn
  have h3 : ‖(γ n / γ (n + 1) - 1) • x - γ n • A x‖ ≤ (K * γ (n + 1) + γ n * ‖A‖) * ‖x‖ := by
    calc ‖(γ n / γ (n + 1) - 1) • x - γ n • A x‖
        ≤ ‖(γ n / γ (n + 1) - 1) • x‖ + ‖γ n • A x‖ := norm_sub_le _ _
      _ ≤ K * γ (n + 1) * ‖x‖ + γ n * (‖A‖ * ‖x‖) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hgn.le]
          exact add_le_add (mul_le_mul_of_nonneg_right (hS.ratio_bound n hn) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (A.le_opNorm x) hgn.le)
      _ = _ := by ring
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(γ n) := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s' : ℝ, s' = √(γ (n + 1)) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  have hs'0 : 0 < s' := by
    rw [hs']
    exact Real.sqrt_pos.2 hg
  have e1 : γ (n + 1) = s' * s' := by rw [hs', Real.mul_self_sqrt hg.le]
  have e2 : γ n = s * s := by rw [hs, Real.mul_self_sqrt hgn.le]
  rw [← hs, ← hs'] at h1 h2 ⊢
  have h4 : s'⁻¹ * (K * γ (n + 1) + γ n * ‖A‖) ≤ 2 * (K + ‖A‖) * s := by
    rw [inv_mul_le_iff₀ hs'0, e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hK hs'0.le),
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hs0 (norm_nonneg A))]
  calc s'⁻¹ * ‖(γ n / γ (n + 1) - 1) • x - γ n • A x‖
      ≤ s'⁻¹ * ((K * γ (n + 1) + γ n * ‖A‖) * ‖x‖) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hs'0.le)
    _ = s'⁻¹ * (K * γ (n + 1) + γ n * ‖A‖) * ‖x‖ := (mul_assoc _ _ _).symm
    _ ≤ 2 * (K + ‖A‖) * s * ‖x‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    _ = _ := mul_assoc _ _ _

end Weights

variable [CompleteSpace H]




theorem cov_step_identity {𝔸 : Type*} [Ring 𝔸] [StarRing 𝔸] [Algebra ℝ 𝔸] [StarModule ℝ 𝔸]
    (A V X G : 𝔸) (g c cn : ℝ) :
    (1 + cn * g) • ((1 - g • A) * X * star (1 - g • A)) + g • G - V =
      (1 + cn * g) • ((1 - g • A) * (X - V) * star (1 - g • A)) +
        g • ((cn - c) • V - (cn * g) • (A * V + V * star A) +
          (G - (A * V + V * star A - c • V)) + ((1 + cn * g) * g) • (A * V * star A)) := by
  simp only [star_sub, star_one, star_smul, star_trivial, sub_mul, mul_sub, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, mul_assoc]
  module

section Covariance

variable {γ : ℕ → ℝ} {A : H →L[ℝ] H} {c κ K : ℝ} {N : ℕ}

theorem StepContraction.norm_star_rowOp_apply_le (hS : StepContraction γ A c κ K N) (u : H)
    (n k : ℕ) : ‖star (rowOp γ A N n k) u‖ ≤ rowBound γ κ N n * ‖u‖ := by
  refine ((star (rowOp γ A N n k)).le_opNorm u).trans ?_
  rw [norm_star_eq]
  exact mul_le_mul_of_nonneg_right (hS.norm_rowOp_le n k) (norm_nonneg _)

theorem StepContraction.sum_norm_star_rowOp_apply_sq_le (hS : StepContraction γ A c κ K N)
    (u : H) (n : ℕ) : ∑ k ∈ range n, ‖star (rowOp γ A N n k) u‖ ^ 2 ≤ κ⁻¹ * ‖u‖ ^ 2 := by
  have h1 : ∑ k ∈ range n, ‖star (rowOp γ A N n k) u‖ ^ 2 ≤
      ∑ k ∈ range n, ‖rowOp γ A N n k‖ ^ 2 * ‖u‖ ^ 2 := by
    refine sum_le_sum fun k _ => ?_
    have h := (star (rowOp γ A N n k)).le_opNorm u
    rw [norm_star_eq] at h
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← sum_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (hS.sum_norm_rowOp_sq_le n) (sq_nonneg _))

 
theorem StepContraction.norm_star_rowOp_sub_le (hS : StepContraction γ A c κ K N) (u : H)
    {n k : ℕ} (hk : N ≤ k) (hkn : k + 1 < n) :
    ‖star (rowOp γ A N n k) u - star (rowOp γ A N n (k + 1)) u‖ ≤
      (4 * K + 2 * ‖A‖) * γ k * ‖star (rowOp γ A N n (k + 1)) u‖ := by
  obtain ⟨Q, hQ⟩ : ∃ Q : H →L[ℝ] H,
      Q = (γ (k + 1) / γ (k + 1 + 1)) • (1 - γ (k + 1 + 1) • A) := ⟨_, rfl⟩
  have e1 : star (rowOp γ A N n k) u - star (rowOp γ A N n (k + 1)) u =
      star (Q - 1) (star (rowOp γ A N n (k + 1)) u) := by
    rw [hS.rowOp_eq_mul hk hkn, ← hQ, star_mul, star_sub, star_one]
    rfl
  have e2 : Q - 1 = (γ (k + 1) / γ (k + 1 + 1) - 1) • (1 : H →L[ℝ] H) - γ (k + 1) • A := by
    rw [hQ, smul_sub, smul_smul, div_mul_cancel₀ _ (hS.pos (k + 1)).ne', sub_smul, one_smul]
    abel
  have h1 : ‖Q - 1‖ ≤ (4 * K + 2 * ‖A‖) * γ k := by
    have hb := hS.ratio_bound (k + 1) (by omega)
    have h2 := hS.le_two_mul (k + 1) (by omega)
    have h3 := hS.le_two_mul k hk
    have hK := hS.bound_nonneg
    have a1 := mul_le_mul_of_nonneg_left h2 hK
    have a2 := mul_le_mul_of_nonneg_left h3 hK
    have a3 := mul_le_mul_of_nonneg_right h3 (norm_nonneg A)
    rw [e2]
    calc ‖(γ (k + 1) / γ (k + 1 + 1) - 1) • (1 : H →L[ℝ] H) - γ (k + 1) • A‖
        ≤ ‖(γ (k + 1) / γ (k + 1 + 1) - 1) • (1 : H →L[ℝ] H)‖ + ‖γ (k + 1) • A‖ :=
          norm_sub_le _ _
      _ ≤ |γ (k + 1) / γ (k + 1 + 1) - 1| + γ (k + 1) * ‖A‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hS.pos k).le]
          exact add_le_add_left
            (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le) _
      _ ≤ (4 * K + 2 * ‖A‖) * γ k := by linarith
  rw [e1]
  refine ((star (Q - 1)).le_opNorm _).trans ?_
  rw [norm_star_eq]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

 
theorem StepContraction.norm_star_rowOp_last_sq (hS : StepContraction γ A c κ K N) (u : H)
    {n : ℕ} (hn : N ≤ n) : ‖star (rowOp γ A N (n + 1) n) u‖ ^ 2 = γ (n + 1) * ‖u‖ ^ 2 := by
  have e : star (rowOp γ A N (n + 1) n) u = √(γ (n + 1)) • u := by
    rw [rowOp_succ_self γ A hn, star_smul, star_one, star_trivial]
    rfl
  rw [e, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hS.pos n).le]

 
noncomputable def rowCov (γ : ℕ → ℝ) (A : H →L[ℝ] H) (G : ℕ → H →L[ℝ] H) (N n : ℕ) :
    H →L[ℝ] H :=
  ∑ k ∈ range n, rowOp γ A N n k * G k * star (rowOp γ A N n k)

 
theorem inner_rowCov_apply (γ : ℕ → ℝ) (A : H →L[ℝ] H) (G : ℕ → H →L[ℝ] H) (N n : ℕ) (u : H) :
    ⟪u, rowCov γ A G N n u⟫ =
      ∑ k ∈ range n, ⟪star (rowOp γ A N n k) u, G k (star (rowOp γ A N n k) u)⟫ := by
  have e : rowCov γ A G N n u =
      ∑ k ∈ range n, rowOp γ A N n k (G k (star (rowOp γ A N n k) u)) :=
    map_sum (ContinuousLinearMap.apply ℝ H u) _ _
  rw [e, inner_sum]
  refine sum_congr rfl fun k _ => ?_
  exact (inner_star_apply (rowOp γ A N n k) u (G k (star (rowOp γ A N n k) u))).symm



theorem StepContraction.rowCov_succ (hS : StepContraction γ A c κ K N) (G : ℕ → H →L[ℝ] H)
    {n : ℕ} (hn : N ≤ n) :
    rowCov γ A G N (n + 1) =
      (γ n / γ (n + 1)) • ((1 - γ (n + 1) • A) * rowCov γ A G N n * star (1 - γ (n + 1) • A)) +
        γ (n + 1) • G n := by
  have ht : 0 ≤ γ n / γ (n + 1) := div_nonneg (hS.pos_of_le hn).le (hS.pos n).le
  unfold rowCov
  rw [sum_range_succ, rowOp_succ_self γ A hn, mul_sum, sum_mul, smul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    simp only [rowOp_succ_of_ne γ A N (mem_range.1 hk).ne, star_smul, star_trivial, star_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [Real.mul_self_sqrt ht]
  · simp only [star_smul, star_trivial, star_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul]
    rw [Real.mul_self_sqrt (hS.pos n).le]



theorem StepContraction.tendsto_rowCov (hS : StepContraction γ A c κ K N) {V Γ : H →L[ℝ] H}
    {G : ℕ → H →L[ℝ] H} (hV : A * V + V * star A - c • V = Γ) (hG : Tendsto G atTop (𝓝 Γ)) :
    Tendsto (rowCov γ A G N) atTop (𝓝 V) := by
  obtain ⟨cn, hcn⟩ : ∃ cn : ℕ → ℝ, cn = fun n => (γ n / γ (n + 1) - 1) / γ (n + 1) := ⟨_, rfl⟩
  have hcn' : Tendsto cn atTop (𝓝 c) := by
    rw [hcn]
    exact hS.ratio
  have hcnn (n : ℕ) : γ n / γ (n + 1) = 1 + cn n * γ (n + 1) := by
    rw [hcn]
    simp only
    rw [div_mul_cancel₀ _ (hS.pos n).ne']
    ring
  have h1 := hS.tendsto_succ
  obtain ⟨E, hE⟩ : ∃ E : ℕ → H →L[ℝ] H, E = fun n =>
      (cn n - c) • V - (cn n * γ (n + 1)) • (A * V + V * star A) + (G n - Γ) +
        ((1 + cn n * γ (n + 1)) * γ (n + 1)) • (A * V * star A) := ⟨_, rfl⟩
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have a1 : Tendsto (fun n => (cn n - c) • V) atTop (𝓝 0) := by
      have h := (hcn'.sub_const c).smul_const V
      rwa [sub_self, zero_smul] at h
    have a2 : Tendsto (fun n => (cn n * γ (n + 1)) • (A * V + V * star A)) atTop (𝓝 0) := by
      have h := (hcn'.mul h1).smul_const (A * V + V * star A)
      rwa [mul_zero, zero_smul] at h
    have a3 : Tendsto (fun n => G n - Γ) atTop (𝓝 0) := by
      have h := hG.sub_const Γ
      rwa [sub_self] at h
    have a4 : Tendsto (fun n => ((1 + cn n * γ (n + 1)) * γ (n + 1)) • (A * V * star A)) atTop
        (𝓝 0) := by
      have h := (((hcn'.mul h1).const_add 1).mul h1).smul_const (A * V * star A)
      rwa [mul_zero (1 + c * 0), zero_smul] at h
    have h := ((a1.sub a2).add a3).add a4
    rw [sub_zero, add_zero, add_zero] at h
    rw [hE]
    exact h
  have hstep (n : ℕ) (hn : N ≤ n) : rowCov γ A G N (n + 1) - V =
      (γ n / γ (n + 1)) • ((1 - γ (n + 1) • A) * (rowCov γ A G N n - V) *
        star (1 - γ (n + 1) • A)) + γ (n + 1) • E n := by
    rw [hS.rowCov_succ G hn, hcnn n, hE, ← hV]
    exact cov_step_identity A V _ (G n) (γ (n + 1)) c (cn n)
  have hnorm : Tendsto (fun n => ‖rowCov γ A G N n - V‖) atTop (𝓝 0) := by
    refine hS.tendsto_zero_of_le (fun _ => norm_nonneg _) (e := fun n => ‖E n‖) ?_ fun n hn => ?_
    · have h := hE0.norm
      rwa [norm_zero] at h
    · have ht : 0 ≤ γ n / γ (n + 1) := div_nonneg (hS.pos_of_le hn).le (hS.pos n).le
      rw [hstep n hn]
      calc ‖(γ n / γ (n + 1)) • ((1 - γ (n + 1) • A) * (rowCov γ A G N n - V) *
              star (1 - γ (n + 1) • A)) + γ (n + 1) • E n‖
          ≤ ‖(γ n / γ (n + 1)) • ((1 - γ (n + 1) • A) * (rowCov γ A G N n - V) *
              star (1 - γ (n + 1) • A))‖ + ‖γ (n + 1) • E n‖ := norm_add_le _ _
        _ ≤ γ n / γ (n + 1) * (‖1 - γ (n + 1) • A‖ * ‖rowCov γ A G N n - V‖ *
              ‖1 - γ (n + 1) • A‖) + γ (n + 1) * ‖E n‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht,
              Real.norm_of_nonneg (hS.pos n).le]
            refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ ht) _
            refine (norm_mul_le _ _).trans ?_
            rw [norm_star_eq]
            exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = γ n / γ (n + 1) * ‖1 - γ (n + 1) • A‖ ^ 2 * ‖rowCov γ A G N n - V‖ +
              γ (n + 1) * ‖E n‖ := by ring
        _ ≤ (1 - κ * γ (n + 1)) * ‖rowCov γ A G N n - V‖ + γ (n + 1) * ‖E n‖ :=
            add_le_add_left (mul_le_mul_of_nonneg_right (hS.ratio_mul_norm_sq_le hn)
              (norm_nonneg _)) _
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm



theorem StepContraction.tendsto_sum_inner_star_rowOp (hS : StepContraction γ A c κ K N)
    {V Γ : H →L[ℝ] H} {G : ℕ → H →L[ℝ] H} (hV : A * V + V * star A - c • V = Γ)
    (hG : Tendsto G atTop (𝓝 Γ)) (u : H) :
    Tendsto (fun n => ∑ k ∈ range n,
      ⟪star (rowOp γ A N n k) u, G k (star (rowOp γ A N n k) u)⟫) atTop (𝓝 ⟪u, V u⟫) := by
  have h1 : Tendsto (fun n => rowCov γ A G N n u) atTop (𝓝 (V u)) :=
    ((ContinuousLinearMap.apply ℝ H u).continuous.tendsto V).comp (hS.tendsto_rowCov hV hG)
  exact ((tendsto_const_nhds (x := u)).inner h1).congr fun n => inner_rowCov_apply γ A G N n u








theorem StepContraction.abs_scaled_inner_sub_sum_le (hS : StepContraction γ A c κ K N) (u : H)
    {y ξ r : ℕ → H} {ζ : ℕ → ℝ} {M : ℝ}
    (hrec : ∀ n, y (n + 1) = (1 - γ (n + 1) • A) (y n) + γ (n + 1) • (ξ n + r n))
    (h0 : ‖(√(γ N))⁻¹ • y N‖ ≤ M)
    (hr : ∀ n, N ≤ n → (√(γ (n + 1)))⁻¹ * ‖r n‖ ≤ M * ζ n) {n : ℕ} (hn : N ≤ n) :
    |(√(γ n))⁻¹ * ⟪u, y n⟫ - ∑ k ∈ range n, ⟪star (rowOp γ A N n k) u, ξ k⟫| ≤
      ‖u‖ * (M * stepRec γ κ N 1 ζ n) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → H, ρ = fun n =>
      (√(γ n))⁻¹ • y n - ∑ k ∈ range n, rowOp γ A N n k (ξ k) := ⟨_, rfl⟩
  have hρn (n : ℕ) : ρ n = (√(γ n))⁻¹ • y n - ∑ k ∈ range n, rowOp γ A N n k (ξ k) := by
    rw [hρ]
  have hstep (n : ℕ) (hn : N ≤ n) : ρ (n + 1) =
      √(γ n / γ (n + 1)) • (1 - γ (n + 1) • A) (ρ n) + √(γ (n + 1)) • r n := by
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
    rw [hρn, hρn, e3, hrec, map_sub, map_smul, smul_add, smul_smul, e2, e1, smul_sub, smul_smul,
      smul_add]
    abel
  have hnorm (n : ℕ) (hn : N ≤ n) :
      ‖ρ (n + 1)‖ ≤ (1 - κ * γ (n + 1)) * ‖ρ n‖ + γ (n + 1) * (M * ζ n) := by
    have hg := hS.pos n
    have e2 : √(γ (n + 1)) = γ (n + 1) * (√(γ (n + 1)))⁻¹ := by
      rw [mul_comm, inv_sqrt_mul_self hg]
    rw [hstep n hn]
    calc ‖√(γ n / γ (n + 1)) • (1 - γ (n + 1) • A) (ρ n) + √(γ (n + 1)) • r n‖
        ≤ ‖√(γ n / γ (n + 1)) • (1 - γ (n + 1) • A) (ρ n)‖ + ‖√(γ (n + 1)) • r n‖ :=
          norm_add_le _ _
      _ ≤ √(γ n / γ (n + 1)) * (‖1 - γ (n + 1) • A‖ * ‖ρ n‖) + √(γ (n + 1)) * ‖r n‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact add_le_add_left (mul_le_mul_of_nonneg_left
            ((1 - γ (n + 1) • A).le_opNorm _) (Real.sqrt_nonneg _)) _
      _ = √(γ n / γ (n + 1)) * ‖1 - γ (n + 1) • A‖ * ‖ρ n‖ +
            γ (n + 1) * ((√(γ (n + 1)))⁻¹ * ‖r n‖) := by
          rw [← mul_assoc (γ (n + 1)), ← e2, mul_assoc]
      _ ≤ (1 - κ * γ (n + 1)) * ‖ρ n‖ + γ (n + 1) * (M * ζ n) :=
          add_le_add (mul_le_mul_of_nonneg_right (hS.contraction n hn) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hr n hn) hg.le)
  have hρN : ‖ρ N‖ ≤ M := by
    rw [hρn, sum_eq_zero fun k _ => by
      rw [rowOp_of_le γ A le_rfl k]
      rfl, sub_zero]
    exact h0
  have hle := hS.le_mul_stepRec (x := fun n => ‖ρ n‖) (ζ := ζ) hρN hnorm hn
  have e4 : (√(γ n))⁻¹ * ⟪u, y n⟫ - ∑ k ∈ range n, ⟪star (rowOp γ A N n k) u, ξ k⟫ =
      ⟪u, ρ n⟫ := by
    rw [hρn, inner_sub_right, real_inner_smul_right, inner_sum]
    congr 1
    exact sum_congr rfl fun k _ => inner_star_apply (rowOp γ A N n k) u (ξ k)
  rw [e4]
  exact (abs_real_inner_le_norm u (ρ n)).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg _))

end Covariance

end CovarianceLoss.ExternalLimit
