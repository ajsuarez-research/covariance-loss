import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics








namespace CovarianceLoss.CollapseRate

open Filter
open scoped Topology

 
theorem rpow_succ_mul_exp_le {ρ ρ' x : ℝ} (hρ' : 0 ≤ ρ') (hx : 0 < x)
    (h : ρ' ≤ (ρ - ρ') * x) :
    (x + 1) ^ ρ' * Real.exp (-ρ * (x + 1)⁻¹) ≤ x ^ ρ' := by
  have h1 : (0 : ℝ) < x + 1 := by linarith
  rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos hx, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : Real.log (x + 1) - Real.log x ≤ x⁻¹ := by
    rw [← Real.log_div h1.ne' hx.ne']
    have := Real.log_le_sub_one_of_pos (div_pos h1 hx)
    have e : (x + 1) / x - 1 = x⁻¹ := by field_simp; ring
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 hρ'
  have h4 : x⁻¹ * ρ' ≤ ρ * (x + 1)⁻¹ := by
    rw [inv_mul_eq_div, ← div_eq_mul_inv, div_le_div_iff₀ hx h1]
    nlinarith
  linarith

theorem exists_le_rpow {u : ℕ → ℝ} {a ρ ρ' c K : ℝ} (ha : 0 < a) (hρ' : 0 ≤ ρ') (hρ : ρ' < ρ)
    (hc : 0 < c) (hK : 0 ≤ K) (hu : ∀ n, 0 ≤ u n)
    (h : ∀ᶠ n : ℕ in atTop,
      u (n + 1) ≤ Real.exp (-ρ * (a + n + 1)⁻¹) * u n + K * Real.exp (-c * (a + n + 1))) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, u n ≤ C * (a + n) ^ (-ρ') := by
  have hx (n : ℕ) : (0 : ℝ) < a + n := by positivity
  have ht : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ n : ℕ in atTop, ρ' ≤ (ρ - ρ') * (a + n) :=
    (ht.const_mul_atTop (sub_pos.2 hρ)).eventually_ge_atTop ρ'
  have h2 : ∀ᶠ n : ℕ in atTop,
      (a + n + 1) ^ ρ' * Real.exp (-(c / 2) * (a + n + 1)) ≤ 1 :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ρ' (c / 2) (by positivity)).comp
      (tendsto_atTop_add_const_right _ (1 : ℝ) ht)).eventually_le_const one_pos
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (h.and (h1.and h2))
  set w : ℕ → ℝ := fun n => (a + n) ^ ρ' * u n with hw
  have hw0 (n : ℕ) : 0 ≤ w n := mul_nonneg (Real.rpow_nonneg (hx n).le _) (hu n)
  set q : ℝ := Real.exp (-(c / 2)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hstep (n : ℕ) (hn : n₁ ≤ n) : w (n + 1) ≤ w n + K * q ^ n := by
    obtain ⟨b1, b2, b3⟩ := hn₁ n hn
    have hx1 : (0 : ℝ) < a + n + 1 := by linarith [hx n]
    have e1 : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
    have e2 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by rw [e1]; ring
    have b4 := rpow_succ_mul_exp_le hρ' (hx n) b2
    have b5 : Real.exp (-c * (a + n + 1)) =
        Real.exp (-(c / 2) * (a + n + 1)) * Real.exp (-(c / 2) * (a + n + 1)) := by
      rw [← Real.exp_add]
      ring_nf
    have b6 : Real.exp (-(c / 2) * (a + n + 1)) ≤ q ^ n := by
      rw [hq, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    calc w (n + 1) = (a + n + 1) ^ ρ' * u (n + 1) := by simp only [hw, e2]
      _ ≤ (a + n + 1) ^ ρ' * (Real.exp (-ρ * (a + n + 1)⁻¹) * u n +
            K * Real.exp (-c * (a + n + 1))) :=
          mul_le_mul_of_nonneg_left b1 (Real.rpow_nonneg hx1.le _)
      _ = (a + n + 1) ^ ρ' * Real.exp (-ρ * (a + n + 1)⁻¹) * u n +
            K * ((a + n + 1) ^ ρ' * Real.exp (-(c / 2) * (a + n + 1)) *
              Real.exp (-(c / 2) * (a + n + 1))) := by rw [b5]; ring
      _ ≤ (a + n) ^ ρ' * u n + K * (1 * q ^ n) := by
          have := hu n
          gcongr
      _ = w n + K * q ^ n := by rw [one_mul]
  have hanti (n : ℕ) (hn : n₁ ≤ n) : w n + K * q ^ n / (1 - q) ≤ w n₁ + K * q ^ n₁ / (1 - q) := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      refine le_trans ?_ ih
      have b1 := hstep n hn
      have hq2 : 0 < 1 - q := by linarith
      have b2 : K * q ^ (n + 1) / (1 - q) + K * q ^ n = K * q ^ n / (1 - q) := by
        rw [pow_succ]
        field_simp
        ring
      linarith
  have hq2 : 0 < 1 - q := by linarith
  refine ⟨w n₁ + K * q ^ n₁ / (1 - q) + ∑ n ∈ Finset.range n₁, w n, ?_, fun n => ?_⟩
  · have := Finset.sum_nonneg fun n (_ : n ∈ Finset.range n₁) => hw0 n
    have := hw0 n₁
    positivity
  · have hs := Finset.sum_nonneg fun n (_ : n ∈ Finset.range n₁) => hw0 n
    have hr : 0 ≤ K * q ^ n₁ / (1 - q) := by positivity
    have b : w n ≤ w n₁ + K * q ^ n₁ / (1 - q) + ∑ n ∈ Finset.range n₁, w n := by
      rcases le_or_gt n₁ n with hn | hn
      · have b1 := hanti n hn
        have b2 : 0 ≤ K * q ^ n / (1 - q) := by positivity
        linarith
      · have b1 := Finset.single_le_sum (fun n _ => hw0 n) (Finset.mem_range.2 hn)
        have := hw0 n₁
        linarith
    have e : u n = w n * (a + n) ^ (-ρ') := by
      simp only [hw]
      rw [mul_right_comm, ← Real.rpow_add (hx n), add_neg_cancel, Real.rpow_zero, one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_right b (Real.rpow_nonneg (hx n).le _)

end CovarianceLoss.CollapseRate
