import CovarianceLoss.BergerCorollary.Stability















namespace CovarianceLoss.BergerCorollary

open Finset Filter SpectralCollapse
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {Γ Λ : H →L[ℝ] H} {v t : ℕ → H}
  {a h α θ M : ℝ}

 
noncomputable def powerSum (Λ : H →L[ℝ] H) (v : ℕ → H) (n : ℕ) : H :=
  (√n)⁻¹ • ∑ k ∈ range n, algPow Λ (((k : ℝ) + 1) / n) (v (k + 1))

theorem powerSum_add (Λ : H →L[ℝ] H) (v t : ℕ → H) (n : ℕ) :
    powerSum Λ (fun k => v k + t k) n = powerSum Λ v n + powerSum Λ t n := by
  simp only [powerSum, map_add, sum_add_distrib, smul_add]

 
theorem sum_apply_sub (A : ℕ → H →L[ℝ] H) {S : ℕ → H} (h0 : S 0 = 0) (n : ℕ) :
    ∑ k ∈ range n, A (k + 1) (S (k + 1) - S k) =
      A n (S n) - ∑ k ∈ range n, (A (k + 1) - A k) (S k) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, map_sub, _root_.sub_apply]
    abel

 
theorem sum_div_rpow_le {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {m n : ℕ} (hn : 0 < n) (hmn : m ≤ n) :
    ∑ k ∈ range m, (((k : ℝ) + 1) / n) ^ (b - 1) ≤ n / b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∑ k ∈ range m, (((k : ℝ) + 1) / n) ^ (b - 1) =
      (n : ℝ) ^ (1 - b) * ∑ k ∈ range m, ((k : ℝ) + 1) ^ (b - 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Real.div_rpow (by positivity) hn'.le, show b - 1 = -(1 - b) by ring,
      Real.rpow_neg hn'.le, div_inv_eq_mul, mul_comm]
  have h1 : (m : ℝ) ^ b ≤ (n : ℝ) ^ b :=
    Real.rpow_le_rpow m.cast_nonneg (by exact_mod_cast hmn) hb.le
  rw [e]
  calc (n : ℝ) ^ (1 - b) * ∑ k ∈ range m, ((k : ℝ) + 1) ^ (b - 1)
      ≤ (n : ℝ) ^ (1 - b) * ((n : ℝ) ^ b / b) := by
        refine mul_le_mul_of_nonneg_left ((sum_rpow_sub_one_le hb hb1 m).trans ?_) (by positivity)
        exact div_le_div_of_nonneg_right h1 hb.le
    _ = (n : ℝ) ^ (1 - b) * (n : ℝ) ^ b / b := by ring
    _ = n / b := by rw [← Real.rpow_add hn', sub_add_cancel, Real.rpow_one]

variable [CompleteSpace H]



theorem rpow_smul_frozenSum (Γ : H →L[ℝ] H) (h : ℝ) (v : ℕ → H) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ h • frozenSum Γ (1 / 2 + h) v n = powerSum (Γ - (1 / 2 + h) • 1) v n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [frozenSum, powerSum, smul_sum, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [algPow_sub_smul_one Γ _ (by positivity), _root_.smul_apply, smul_smul, smul_smul]
  congr 1
  rw [Real.div_rpow hk.le hn'.le, Real.rpow_neg hn'.le, div_inv_eq_mul, Real.sqrt_eq_rpow,
    Real.rpow_add hn']
  field_simp




theorem norm_powerSum_le (hα : α ≤ 0) (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ α)
    (hθ : 0 < α + θ) (hθ1 : θ ≤ 1) (hM : 0 ≤ M) {N : ℕ}
    (hS : ∀ m : ℕ, 1 ≤ m → m ≤ N → ‖∑ k ∈ range m, v (k + 1)‖ ≤ M * (√N * ((m : ℝ) / N) ^ θ))
    {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    ‖powerSum Λ v n‖ ≤ (1 + ‖Λ‖ / (α + θ)) * M * ((N : ℝ) / n) ^ (1 / 2 - θ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hn.trans hnN
  set S : ℕ → H := fun m => ∑ k ∈ range m, v (k + 1) with hSdef
  set A : ℕ → H →L[ℝ] H := fun k => algPow Λ ((k : ℝ) / n) with hA
  set B := M * (√N * ((n : ℝ) / N) ^ θ) with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : ∑ k ∈ range n, algPow Λ (((k : ℝ) + 1) / n) (v (k + 1)) =
      A n (S n) - ∑ k ∈ range n, (A (k + 1) - A k) (S k) := by
    rw [← sum_apply_sub A (by simp [hSdef])]
    refine sum_congr rfl fun k _ => ?_
    have e : S (k + 1) - S k = v (k + 1) := by
      rw [hSdef]
      simp only
      rw [sum_range_succ, add_sub_cancel_left]
    rw [e, hA]
    push_cast
    rfl
  have h2 : ‖A n (S n)‖ ≤ B := by
    rw [hA]
    simp only
    rw [div_self hn'.ne', algPow_one]
    exact hS n hn hnN
  have h3 (j : ℕ) (hj : j + 1 < n) : ‖(A (j + 1 + 1) - A (j + 1)) (S (j + 1))‖ ≤
      ‖Λ‖ * B / n * (((j : ℝ) + 1) / n) ^ (α + θ - 1) := by
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hx : 0 < ((j : ℝ) + 1) / n := by positivity
    have hy : ((j : ℝ) + 1 + 1) / n ≤ 1 := by
      rw [div_le_one hn']
      exact_mod_cast hj
    have h4 : ‖A (j + 1 + 1) - A (j + 1)‖ ≤ ‖Λ‖ * (((j : ℝ) + 1) / n) ^ (α - 1) * (1 / n) := by
      have h5 := norm_algPow_sub_le hα hΛ hx
        (show ((j : ℝ) + 1) / n ≤ ((j : ℝ) + 1 + 1) / n by gcongr; linarith) hy
      have e : ((j : ℝ) + 1 + 1) / n - ((j : ℝ) + 1) / n = 1 / n := by
        field_simp
        ring
      rw [e] at h5
      rw [hA]
      push_cast
      exact h5
    have h5 : ‖S (j + 1)‖ ≤ B * (((j : ℝ) + 1) / n) ^ θ := by
      refine (hS (j + 1) (by omega) (by omega)).trans (le_of_eq ?_)
      have e : (((j + 1 : ℕ) : ℝ) / N) = (n : ℝ) / N * (((j : ℝ) + 1) / n) := by
        push_cast
        field_simp
      rw [e, Real.mul_rpow (by positivity) hx.le, hB]
      ring
    calc ‖(A (j + 1 + 1) - A (j + 1)) (S (j + 1))‖
        ≤ ‖A (j + 1 + 1) - A (j + 1)‖ * ‖S (j + 1)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖Λ‖ * (((j : ℝ) + 1) / n) ^ (α - 1) * (1 / n)) * (B * (((j : ℝ) + 1) / n) ^ θ) :=
          mul_le_mul h4 h5 (norm_nonneg _) (by positivity)
      _ = ‖Λ‖ * B / n * ((((j : ℝ) + 1) / n) ^ (α - 1) * (((j : ℝ) + 1) / n) ^ θ) := by ring
      _ = _ := by
          rw [← Real.rpow_add hx, show α - 1 + θ = α + θ - 1 by ring]
  have h4 : ‖∑ k ∈ range n, (A (k + 1) - A k) (S k)‖ ≤ ‖Λ‖ * B / (α + θ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [sum_range_succ', show S 0 = 0 by simp [hSdef], map_zero, add_zero]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj =>
      h3 j (by have := mem_range.1 hj; omega)).trans ?_)
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_div_rpow_le hθ (by linarith) (Nat.succ_pos m)
      m.le_succ) (by positivity)).trans (le_of_eq ?_)
    have := hn'.ne'
    field_simp
  have h5 : ‖powerSum Λ v n‖ ≤ (√n)⁻¹ * (B + ‖Λ‖ * B / (α + θ)) := by
    rw [powerSum, h1, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h2 h4)) (by positivity)
  refine h5.trans (le_of_eq ?_)
  have h6 : (√(n : ℝ))⁻¹ * (√N * ((n : ℝ) / N) ^ θ) = ((N : ℝ) / n) ^ (1 / 2 - θ) := by
    have h7 : ((n : ℝ) / N) ^ θ = ((N : ℝ) / n) ^ (-θ) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have h8 : (√(n : ℝ))⁻¹ * √N = ((N : ℝ) / n) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hN'.le, div_eq_mul_inv, mul_comm]
    rw [← mul_assoc, h7, h8, ← Real.rpow_add (by positivity), sub_eq_add_neg]
  rw [← h6, hB]
  ring

 
theorem rpow_succ_mul_norm_frozenSum_le (Γ : H →L[ℝ] H) (h0 : 0 ≤ h) (v : ℕ → H) (k : ℕ) :
    ((k : ℝ) + 1) ^ h * ‖frozenSum Γ (1 / 2 + h) v k‖ ≤
      2 ^ h * ‖powerSum (Γ - (1 / 2 + h) • 1) v k‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [frozenSum, powerSum]
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [← rpow_smul_frozenSum Γ h v hk, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      ← Real.mul_rpow zero_le_two (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) h0)
      (norm_nonneg _)



theorem pastAverage_le (h0 : 0 ≤ h) (hα : α ≤ 0)
    (hΛ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow (Γ - (1 / 2 + h) • 1) s‖ ≤ s ^ α) (hθ : 0 < α + θ)
    (hθ1 : θ ≤ 1 / 2) (haθ : 1 / 2 - θ < a) (ha1 : a ≤ 1) (hM : 0 ≤ M) {n : ℕ}
    (hS : ∀ m : ℕ, 1 ≤ m → m ≤ n → ‖∑ k ∈ range m, t (k + 1)‖ ≤ M * (√n * ((m : ℝ) / n) ^ θ)) :
    pastAverage a h (frozenSum Γ (1 / 2 + h) fun k => v k + t k) n ≤
      ((n : ℝ) + 1) ^ (-a) * ∑ k ∈ range n, ((k : ℝ) + 1) ^ (a - 1) *
        (1 + 2 ^ h * ‖powerSum (Γ - (1 / 2 + h) • 1) v k‖) +
      2 ^ h * (2 * ((1 + ‖Γ - (1 / 2 + h) • 1‖ / (α + θ)) * M)) / (a - (1 / 2 - θ)) := by
  set Λ := Γ - (1 / 2 + h) • 1 with hΛdef
  set K := (1 + ‖Λ‖ / (α + θ)) * M with hK
  have hK0 : 0 ≤ K := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 (k : ℕ) (hk : k ∈ range n) : ((k : ℝ) + 1) ^ (a - 1) *
      (1 + ((k : ℝ) + 1) ^ h * ‖frozenSum Γ (1 / 2 + h) (fun k => v k + t k) k‖) ≤
      ((k : ℝ) + 1) ^ (a - 1) * (1 + 2 ^ h * ‖powerSum Λ v k‖) +
        2 ^ h * (2 * K) * (n : ℝ) ^ (1 / 2 - θ) * ((k : ℝ) + 1) ^ (a - (1 / 2 - θ) - 1) := by
    have hkn := mem_range.1 hk
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hkn
    have h2 : ‖powerSum Λ t k‖ ≤ 2 * K * ((n : ℝ) / (k + 1)) ^ (1 / 2 - θ) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp only [powerSum, range_zero, sum_empty, smul_zero, norm_zero]
        positivity
      · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        refine (norm_powerSum_le hα hΛ hθ (by linarith) hM hS hk0 hkn.le).trans ?_
        have h3 : ((n : ℝ) / k) ^ (1 / 2 - θ) ≤ 2 * ((n : ℝ) / (k + 1)) ^ (1 / 2 - θ) := by
          have h4 : (n : ℝ) / k ≤ 2 * ((n : ℝ) / (k + 1)) := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hk1]
            nlinarith
          have h5 : (2 : ℝ) ^ (1 / 2 - θ) ≤ 2 := by
            calc (2 : ℝ) ^ (1 / 2 - θ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
              _ = 2 := Real.rpow_one 2
          refine (Real.rpow_le_rpow (by positivity) h4 (by linarith)).trans ?_
          rw [Real.mul_rpow zero_le_two (by positivity)]
          exact mul_le_mul_of_nonneg_right h5 (by positivity)
        calc K * ((n : ℝ) / k) ^ (1 / 2 - θ) ≤ K * (2 * ((n : ℝ) / (k + 1)) ^ (1 / 2 - θ)) :=
              mul_le_mul_of_nonneg_left h3 hK0
          _ = _ := by ring
    have h3 := rpow_succ_mul_norm_frozenSum_le Γ h0 (fun k => v k + t k) k
    rw [← hΛdef, powerSum_add] at h3
    have h4 : ((k : ℝ) + 1) ^ h * ‖frozenSum Γ (1 / 2 + h) (fun k => v k + t k) k‖ ≤
        2 ^ h * ‖powerSum Λ v k‖ + 2 ^ h * (2 * K * ((n : ℝ) / (k + 1)) ^ (1 / 2 - θ)) := by
      refine h3.trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl h2))
        (by positivity)
    have h5 : ((k : ℝ) + 1) ^ (a - 1) * ((n : ℝ) / (k + 1)) ^ (1 / 2 - θ) =
        (n : ℝ) ^ (1 / 2 - θ) * ((k : ℝ) + 1) ^ (a - (1 / 2 - θ) - 1) := by
      rw [Real.div_rpow hn'.le hk1.le, show a - (1 / 2 - θ) - 1 = a - 1 - (1 / 2 - θ) by ring,
        Real.rpow_sub hk1 (a - 1)]
      ring
    calc _ ≤ ((k : ℝ) + 1) ^ (a - 1) * (1 + (2 ^ h * ‖powerSum Λ v k‖ +
          2 ^ h * (2 * K * ((n : ℝ) / (k + 1)) ^ (1 / 2 - θ)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((k : ℝ) + 1) ^ (a - 1) * (1 + 2 ^ h * ‖powerSum Λ v k‖) + 2 ^ h * (2 * K) *
          (((k : ℝ) + 1) ^ (a - 1) * ((n : ℝ) / (k + 1)) ^ (1 / 2 - θ)) := by ring
      _ = _ := by
          rw [h5]
          ring
  have h2 : ((n : ℝ) + 1) ^ (-a) * ((n : ℝ) ^ (1 / 2 - θ) *
      ∑ k ∈ range n, ((k : ℝ) + 1) ^ (a - (1 / 2 - θ) - 1)) ≤ 1 / (a - (1 / 2 - θ)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [range_zero, sum_empty, mul_zero]
      exact div_nonneg zero_le_one (by linarith)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha' : 0 < a - (1 / 2 - θ) := by linarith
    have h3 := sum_rpow_sub_one_le ha' (by linarith) n
    have h4 : (n : ℝ) ^ (1 / 2 - θ) * (n : ℝ) ^ (a - (1 / 2 - θ)) = (n : ℝ) ^ a := by
      rw [← Real.rpow_add hn']
      congr 1
      ring
    have h5 : ((n : ℝ) + 1) ^ (-a) * (n : ℝ) ^ a ≤ 1 := by
      rw [Real.rpow_neg hn1.le, inv_mul_le_iff₀ (by positivity), mul_one]
      exact Real.rpow_le_rpow hn'.le (by linarith) (by linarith)
    calc _ ≤ ((n : ℝ) + 1) ^ (-a) * ((n : ℝ) ^ (1 / 2 - θ) *
          ((n : ℝ) ^ (a - (1 / 2 - θ)) / (a - (1 / 2 - θ)))) := by gcongr
      _ = ((n : ℝ) + 1) ^ (-a) * ((n : ℝ) ^ (1 / 2 - θ) * (n : ℝ) ^ (a - (1 / 2 - θ))) /
          (a - (1 / 2 - θ)) := by ring
      _ ≤ _ := by
          rw [h4]
          exact div_le_div_of_nonneg_right h5 ha'.le
  rw [pastAverage]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h1) (by positivity)).trans ?_
  rw [sum_add_distrib, mul_add, ← mul_sum]
  refine add_le_add le_rfl ?_
  calc ((n : ℝ) + 1) ^ (-a) * (2 ^ h * (2 * K) * (n : ℝ) ^ (1 / 2 - θ) *
        ∑ k ∈ range n, ((k : ℝ) + 1) ^ (a - (1 / 2 - θ) - 1))
      = 2 ^ h * (2 * K) * (((n : ℝ) + 1) ^ (-a) * ((n : ℝ) ^ (1 / 2 - θ) *
        ∑ k ∈ range n, ((k : ℝ) + 1) ^ (a - (1 / 2 - θ) - 1))) := by ring
    _ ≤ 2 ^ h * (2 * K) * (1 / (a - (1 / 2 - θ))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end CovarianceLoss.BergerCorollary
