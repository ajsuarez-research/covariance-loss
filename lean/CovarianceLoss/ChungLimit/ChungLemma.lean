import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics






















namespace CovarianceLoss.ChungLimit

open Filter Asymptotics
open scoped Topology

 
theorem mul_rpow_neg_le {p t : ℝ} (hp : 0 ≤ p) (ht : 0 < t) :
    (1 - p / t) * t ^ (-p) ≤ (t + 1) ^ (-p) := by
  have h0 : 0 < 1 + 1 / t := by positivity
  have h1 : 1 - p / t ≤ (1 + 1 / t) ^ (-p) := by
    have h2 : Real.log (1 + 1 / t) ≤ 1 / t := by linarith [Real.log_le_sub_one_of_pos h0]
    have h3 := mul_le_mul_of_nonneg_left h2 hp
    have h4 := Real.add_one_le_exp (Real.log (1 + 1 / t) * -p)
    rw [Real.rpow_def_of_pos h0]
    have h5 : p * (1 / t) = p / t := by ring
    linarith
  have h2 : t + 1 = t * (1 + 1 / t) := by field_simp
  rw [h2, Real.mul_rpow ht.le h0.le, mul_comm (t ^ (-p))]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht.le _)

variable {b : ℕ → ℝ} {c c₁ p : ℝ} {n₀ : ℕ}




theorem exists_le_add_rpow_neg (hp : 0 ≤ p) (hc : p < c) (hc₁ : 0 ≤ c₁)
    (h : ∀ n : ℕ, n₀ ≤ n → 1 ≤ n →
      b (n + 1) ≤ (1 - c / n) * b n + c₁ * (n : ℝ) ^ (-(p + 1))) :
    ∃ D, 0 ≤ D ∧ ∀ n : ℕ, n₀ ≤ n → 1 ≤ n → c ≤ n →
      b n ≤ c₁ / (c - p) * (n : ℝ) ^ (-p) + D * (n : ℝ) ^ (-c) := by
  have hcp : 0 < c - p := by linarith
  have hc0 : 0 ≤ c := by linarith
  set A : ℝ := c₁ / (c - p) with hA
  have hA0 : 0 ≤ A := div_nonneg hc₁ hcp.le
  have hstep : ∀ n : ℕ, n₀ ≤ n → 1 ≤ n → b (n + 1) - A * ((n + 1 : ℕ) : ℝ) ^ (-p) ≤
      (1 - c / n) * (b n - A * (n : ℝ) ^ (-p)) := by
    intro n hn hn1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 := mul_le_mul_of_nonneg_left (mul_rpow_neg_le hp hn') hA0
    have h2 : (n : ℝ) ^ (-(p + 1)) = (n : ℝ) ^ (-p) / n := by
      rw [neg_add, Real.rpow_add hn', Real.rpow_neg_one]
      ring
    have h3 := h n hn hn1
    have h4 : c₁ = A * (c - p) := by rw [hA, div_mul_cancel₀ _ hcp.ne']
    rw [h2, h4] at h3
    push_cast
    have h5 : (1 - c / n) * b n + A * (c - p) * ((n : ℝ) ^ (-p) / n) -
        A * ((1 - p / n) * (n : ℝ) ^ (-p)) = (1 - c / n) * (b n - A * (n : ℝ) ^ (-p)) := by
      ring
    linarith
  set n₁ : ℕ := max (max n₀ 1) ⌈c⌉₊ with hn₁
  have h1 : ∀ n, n₁ ≤ n → n₀ ≤ n ∧ 1 ≤ n ∧ c ≤ n := fun n hn => by
    refine ⟨by omega, by omega, (Nat.le_ceil c).trans ?_⟩
    exact_mod_cast (show ⌈c⌉₊ ≤ n by omega)
  have hn₁0 : (0 : ℝ) < n₁ := by exact_mod_cast (h1 n₁ le_rfl).2.1
  refine ⟨max (b n₁ - A * (n₁ : ℝ) ^ (-p)) 0 * (n₁ : ℝ) ^ c, by positivity, ?_⟩
  have h2 : ∀ n, n₁ ≤ n → b n - A * (n : ℝ) ^ (-p) ≤
      max (b n₁ - A * (n₁ : ℝ) ^ (-p)) 0 * (n₁ : ℝ) ^ c * (n : ℝ) ^ (-c) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [mul_assoc, ← Real.rpow_add hn₁0, add_neg_cancel, Real.rpow_zero, mul_one]
      exact le_max_left _ _
    | succ n hn ih =>
      obtain ⟨h3, h4, h5⟩ := h1 n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast h4
      have h6 : 0 ≤ 1 - c / n := by
        rw [sub_nonneg, div_le_one hn']
        exact h5
      have h7 := mul_le_mul_of_nonneg_left (mul_rpow_neg_le hc0 hn')
        (by positivity : 0 ≤ max (b n₁ - A * (n₁ : ℝ) ^ (-p)) 0 * (n₁ : ℝ) ^ c)
      have h8 := mul_le_mul_of_nonneg_left ih h6
      have h9 := hstep n h3 h4
      push_cast at h9 ⊢
      linarith
  intro n hn hn1 hcn
  have h3 : n₁ ≤ n := by
    have h4 : ⌈c⌉₊ ≤ n := Nat.ceil_le.2 hcn
    omega
  linarith [h2 n h3]

 
theorem chung_lemma_one (hp : 0 < p) (hc : p < c) (hc₁ : 0 < c₁)
    (h : ∀ n : ℕ, n₀ ≤ n → 1 ≤ n → b (n + 1) ≤ (1 - c / n) * b n + c₁ * (n : ℝ) ^ (-(p + 1))) :
    ∃ ε : ℕ → ℝ, (ε =O[atTop] fun n : ℕ => (n : ℝ) ^ (-(p + 1)) + (n : ℝ) ^ (-c)) ∧
      ∀ᶠ n : ℕ in atTop, b n ≤ c₁ / (c - p) * (n : ℝ) ^ (-p) + ε n := by
  obtain ⟨D, hD, h1⟩ := exists_le_add_rpow_neg hp.le hc hc₁.le h
  refine ⟨fun n => D * (n : ℝ) ^ (-c), ?_, ?_⟩
  · refine IsBigO.of_bound D (Eventually.of_forall fun n => ?_)
    have h2 : 0 ≤ (n : ℝ) ^ (-(p + 1)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have h3 : 0 ≤ (n : ℝ) ^ (-c) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [Real.norm_of_nonneg (mul_nonneg hD h3), Real.norm_of_nonneg (add_nonneg h2 h3)]
    exact mul_le_mul_of_nonneg_left (by linarith) hD
  · filter_upwards [eventually_ge_atTop (max (max n₀ 1) ⌈c⌉₊)] with n hn
    refine h1 n (by omega) (by omega) ((Nat.le_ceil c).trans ?_)
    exact_mod_cast (show ⌈c⌉₊ ≤ n by omega)

 
theorem exists_le_mul_rpow_neg (hp : 0 ≤ p) (hc : p < c) (hc₁ : 0 ≤ c₁)
    (h : ∀ n : ℕ, n₀ ≤ n → 1 ≤ n → b (n + 1) ≤ (1 - c / n) * b n + c₁ * (n : ℝ) ^ (-(p + 1))) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, n₀ ≤ n → 1 ≤ n → c ≤ n → b n ≤ C * (n : ℝ) ^ (-p) := by
  obtain ⟨D, hD, h1⟩ := exists_le_add_rpow_neg hp hc hc₁ h
  refine ⟨c₁ / (c - p) + D, add_nonneg (div_nonneg hc₁ (by linarith)) hD, fun n hn hn1 hcn => ?_⟩
  have h2 : (n : ℝ) ^ (-c) ≤ (n : ℝ) ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 hD
  linarith [h1 n hn hn1 hcn]

end CovarianceLoss.ChungLimit
