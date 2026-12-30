import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic





















namespace CovarianceLoss.ExternalLimit

open Filter Finset
open scoped Topology

 
noncomputable def harmonicSum (n : ℕ) : ℝ := ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹

theorem harmonicSum_succ (n : ℕ) : harmonicSum (n + 1) = harmonicSum n + ((n : ℝ) + 1)⁻¹ := by
  rw [harmonicSum, sum_range_succ, harmonicSum]

theorem tendsto_harmonicSum : Tendsto harmonicSum atTop atTop := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  simp only [one_div] at h
  exact h

theorem tendsto_inv_succ : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simp only [one_div] at h
  exact h

theorem eventually_mul_inv_succ_le_one (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * ((n : ℝ) + 1)⁻¹ ≤ 1 := by
  refine eventually_atTop.2 ⟨⌈c⌉₊, fun n hn => ?_⟩
  have h1 : c ≤ n := (Nat.le_ceil c).trans (by exact_mod_cast hn)
  rw [mul_inv_le_iff₀ (by positivity)]
  linarith



theorem le_exp_of_decay {y : ℕ → ℝ} {c : ℝ} {n₁ : ℕ}
    (hc1 : ∀ n, n₁ ≤ n → c * ((n : ℝ) + 1)⁻¹ ≤ 1)
    (h : ∀ n, n₁ ≤ n → y (n + 1) ≤ (1 - c * ((n : ℝ) + 1)⁻¹) * y n) :
    ∀ n, n₁ ≤ n →
      y n ≤ max (y n₁) 0 * Real.exp (-(c * (harmonicSum n - harmonicSum n₁))) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h1 : 0 ≤ 1 - c * ((n : ℝ) + 1)⁻¹ := by linarith [hc1 n hn]
    have h2 : 1 - c * ((n : ℝ) + 1)⁻¹ ≤ Real.exp (-(c * ((n : ℝ) + 1)⁻¹)) :=
      Real.one_sub_le_exp_neg _
    have h3 : 0 ≤ max (y n₁) 0 * Real.exp (-(c * (harmonicSum n - harmonicSum n₁))) :=
      mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    calc y (n + 1) ≤ (1 - c * ((n : ℝ) + 1)⁻¹) * y n := h n hn
      _ ≤ (1 - c * ((n : ℝ) + 1)⁻¹) *
          (max (y n₁) 0 * Real.exp (-(c * (harmonicSum n - harmonicSum n₁)))) :=
        mul_le_mul_of_nonneg_left ih h1
      _ ≤ Real.exp (-(c * ((n : ℝ) + 1)⁻¹)) *
          (max (y n₁) 0 * Real.exp (-(c * (harmonicSum n - harmonicSum n₁)))) :=
        mul_le_mul_of_nonneg_right h2 h3
      _ = max (y n₁) 0 * Real.exp (-(c * (harmonicSum (n + 1) - harmonicSum n₁))) := by
        rw [harmonicSum_succ, mul_left_comm, ← Real.exp_add]
        congr 2
        ring



theorem le_max_of_recursion {x : ℕ → ℝ} {c e : ℝ} {n₀ : ℕ} (hc : 0 < c)
    (hc1 : ∀ n, n₀ ≤ n → c * ((n : ℝ) + 1)⁻¹ ≤ 1)
    (h : ∀ n, n₀ ≤ n → x (n + 1) ≤ (1 - c * ((n : ℝ) + 1)⁻¹) * x n + ((n : ℝ) + 1)⁻¹ * e) :
    ∀ n, n₀ ≤ n → x n ≤ max (x n₀) (e / c) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_max_left _ _
  | succ n hn ih =>
    have h1 : 0 ≤ 1 - c * ((n : ℝ) + 1)⁻¹ := by linarith [hc1 n hn]
    have h2 : e ≤ c * max (x n₀) (e / c) := by
      have := mul_le_mul_of_nonneg_left (le_max_right (x n₀) (e / c)) hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    have h3 : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    calc x (n + 1) ≤ (1 - c * ((n : ℝ) + 1)⁻¹) * x n + ((n : ℝ) + 1)⁻¹ * e := h n hn
      _ ≤ (1 - c * ((n : ℝ) + 1)⁻¹) * max (x n₀) (e / c) +
          ((n : ℝ) + 1)⁻¹ * (c * max (x n₀) (e / c)) :=
        add_le_add (mul_le_mul_of_nonneg_left ih h1) (mul_le_mul_of_nonneg_left h2 h3)
      _ = max (x n₀) (e / c) := by ring



theorem tendsto_zero_of_recursion {x η : ℕ → ℝ} {c : ℝ} {n₀ : ℕ} (hc : 0 < c)
    (hx : ∀ n, 0 ≤ x n) (hη : Tendsto η atTop (𝓝 0))
    (h : ∀ n, n₀ ≤ n → x (n + 1) ≤ (1 - c * ((n : ℝ) + 1)⁻¹) * x n + ((n : ℝ) + 1)⁻¹ * η n) :
    Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  have h1 : ∀ᶠ n in atTop, η n ≤ c * (ε / 3) := hη.eventually_le_const (by positivity)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
    ((h1.and (eventually_mul_inv_succ_le_one c)).and (eventually_ge_atTop n₀))
  have hy := le_exp_of_decay (y := fun n => x n - ε / 3) (c := c) (n₁ := n₁)
    (fun n hn => (hn₁ n hn).1.2) fun n hn => by
      have e1 := h n (hn₁ n hn).2
      have e2 : ((n : ℝ) + 1)⁻¹ * η n ≤ ((n : ℝ) + 1)⁻¹ * (c * (ε / 3)) :=
        mul_le_mul_of_nonneg_left (hn₁ n hn).1.1 (by positivity)
      calc x (n + 1) - ε / 3
          ≤ (1 - c * ((n : ℝ) + 1)⁻¹) * x n + ((n : ℝ) + 1)⁻¹ * (c * (ε / 3)) - ε / 3 := by
            linarith
        _ = (1 - c * ((n : ℝ) + 1)⁻¹) * (x n - ε / 3) := by ring
  have h3 : Tendsto (fun n => max (x n₁ - ε / 3) 0 *
      Real.exp (-(c * (harmonicSum n - harmonicSum n₁)))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => c * (harmonicSum n - harmonicSum n₁)) atTop atTop := by
      refine Tendsto.const_mul_atTop hc ?_
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-harmonicSum n₁) tendsto_harmonicSum
    have h5 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h4).const_mul (max (x n₁ - ε / 3) 0)
    simpa using h5
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (h3.eventually_lt_const hδ)
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  have e1 := hy n (le_of_max_le_left hn)
  have e2 := hn₂ n (le_of_max_le_right hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx n)]
  linarith

 
noncomputable def startTime (ρ : ℝ) : ℕ := ⌈ρ ^ 2 / (ρ - 1 / 2)⌉₊ + ⌈ρ⌉₊ + 1

theorem startTime_spec {ρ : ℝ} (hρ : 1 / 2 < ρ) {n : ℕ} (hn : startTime ρ ≤ n) :
    0 < n ∧ ρ ^ 2 ≤ (ρ - 1 / 2) * (n + 1) ∧ ρ * ((n : ℝ) + 1)⁻¹ ≤ 1 := by
  have hκ : 0 < ρ - 1 / 2 := by linarith
  have a1 : (⌈ρ ^ 2 / (ρ - 1 / 2)⌉₊ : ℝ) ≤ n := by
    exact_mod_cast (show ⌈ρ ^ 2 / (ρ - 1 / 2)⌉₊ ≤ n by unfold startTime at hn; omega)
  have a2 : (⌈ρ⌉₊ : ℝ) ≤ n := by
    exact_mod_cast (show ⌈ρ⌉₊ ≤ n by unfold startTime at hn; omega)
  have a3 : ρ ^ 2 / (ρ - 1 / 2) ≤ n := (Nat.le_ceil _).trans a1
  have a4 : ρ ≤ n := (Nat.le_ceil _).trans a2
  refine ⟨by unfold startTime at hn; omega, ?_, ?_⟩
  · rw [div_le_iff₀ hκ] at a3
    nlinarith
  · rw [mul_inv_le_iff₀ (by positivity)]
    linarith



theorem weighted_contraction_le {ρ : ℝ} (hρ : 1 / 2 < ρ) {n : ℕ} (hn : startTime ρ ≤ n) :
    ((n : ℝ) + 1) / n * (1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 ≤ 1 - (ρ - 1 / 2) * ((n : ℝ) + 1)⁻¹ := by
  obtain ⟨hn0, h1, -⟩ := startTime_spec hρ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have key : ((n : ℝ) + 1 - ρ) ^ 2 ≤ n * ((n : ℝ) + 1 - (ρ - 1 / 2)) := by nlinarith
  have e1 : ((n : ℝ) + 1) / n * (1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 =
      ((n : ℝ) + 1 - ρ) ^ 2 / (n * ((n : ℝ) + 1)) := by
    field_simp
  have e2 : 1 - (ρ - 1 / 2) * ((n : ℝ) + 1)⁻¹ =
      n * ((n : ℝ) + 1 - (ρ - 1 / 2)) / (n * ((n : ℝ) + 1)) := by
    field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right key (by positivity)

theorem contraction_nonneg {ρ : ℝ} (hρ : 1 / 2 < ρ) {n : ℕ} (hn : startTime ρ ≤ n) :
    0 ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹ := by
  linarith [(startTime_spec hρ hn).2.2]

theorem rate_mul_inv_succ_le_one {ρ : ℝ} (hρ : 1 / 2 < ρ) {n : ℕ} (hn : startTime ρ ≤ n) :
    (ρ - 1 / 2) * ((n : ℝ) + 1)⁻¹ ≤ 1 := by
  have h1 := (startTime_spec hρ hn).2.2
  have h2 : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  nlinarith



theorem mul_le_of_sq_recursion {b : ℕ → ℝ} {ρ e : ℝ} {n₀ : ℕ} (hρ : 1 / 2 < ρ)
    (hn₀ : startTime ρ ≤ n₀) (hb : ∀ n, 0 ≤ b n)
    (h : ∀ n, n₀ ≤ n →
      b (n + 1) ≤ (1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 * b n + (((n : ℝ) + 1)⁻¹) ^ 2 * e) :
    ∀ n, n₀ ≤ n → n * b n ≤ max (n₀ * b n₀) (e / (ρ - 1 / 2)) := by
  have hκ : 0 < ρ - 1 / 2 := by linarith
  refine le_max_of_recursion (x := fun n : ℕ => (n : ℝ) * b n) hκ
    (fun n hn => rate_mul_inv_succ_le_one hρ (hn₀.trans hn)) fun n hn => ?_
  obtain ⟨hn0, -, -⟩ := startTime_spec hρ (hn₀.trans hn)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := weighted_contraction_le hρ (hn₀.trans hn)
  have h2 := mul_le_mul_of_nonneg_left (h n hn) hs.le
  have h3 : ((n : ℝ) + 1) * ((1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 * b n) =
      ((n : ℝ) + 1) / n * (1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 * (n * b n) := by
    field_simp
  have h4 : ((n : ℝ) + 1) * ((((n : ℝ) + 1)⁻¹) ^ 2 * e) = ((n : ℝ) + 1)⁻¹ * e := by
    field_simp
  have h5 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hn'.le (hb n))
  push_cast
  rw [mul_add, h3, h4] at h2
  linarith

 
theorem sqrt_succ_mul_contraction_le {ρ : ℝ} (hρ : 1 / 2 < ρ) {n : ℕ} (hn : startTime ρ ≤ n) :
    √((n : ℝ) + 1) * (1 - ρ * ((n : ℝ) + 1)⁻¹) ≤
      (1 - (ρ - 1 / 2) / 2 * ((n : ℝ) + 1)⁻¹) * √(n : ℝ) := by
  obtain ⟨hn0, -, -⟩ := startTime_spec hρ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h0 := contraction_nonneg hρ hn
  have h1 := weighted_contraction_le hρ hn
  have h2 := rate_mul_inv_succ_le_one hρ hn
  have h3 : 0 ≤ (ρ - 1 / 2) * ((n : ℝ) + 1)⁻¹ := mul_nonneg (by linarith) (by positivity)
  have h4 : 0 ≤ 1 - (ρ - 1 / 2) / 2 * ((n : ℝ) + 1)⁻¹ := by linarith
  refine (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) h0)
    (mul_nonneg h4 (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt hn'.le]
  have h5 : ((n : ℝ) + 1) * (1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 =
      ((n : ℝ) + 1) / n * (1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 * n := by
    field_simp
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_right h1 hn'.le
  have h7 : 1 - (ρ - 1 / 2) * ((n : ℝ) + 1)⁻¹ ≤ (1 - (ρ - 1 / 2) / 2 * ((n : ℝ) + 1)⁻¹) ^ 2 := by
    nlinarith [sq_nonneg ((ρ - 1 / 2) / 2 * ((n : ℝ) + 1)⁻¹)]
  exact h6.trans (mul_le_mul_of_nonneg_right h7 hn'.le)




theorem tendsto_sqrt_mul_of_recursion {m e : ℕ → ℝ} {ρ : ℝ} {n₀ : ℕ} (hρ : 1 / 2 < ρ)
    (hn₀ : startTime ρ ≤ n₀) (hm : ∀ n, 0 ≤ m n) (he : ∀ n, 0 ≤ e n)
    (he0 : Tendsto (fun n : ℕ => √(n : ℝ) * e n) atTop (𝓝 0))
    (h : ∀ n, n₀ ≤ n → m (n + 1) ≤ (1 - ρ * ((n : ℝ) + 1)⁻¹) * m n + ((n : ℝ) + 1)⁻¹ * e n) :
    Tendsto (fun n : ℕ => √(n : ℝ) * m n) atTop (𝓝 0) := by
  have hκ : 0 < (ρ - 1 / 2) / 2 := by linarith
  have hη : Tendsto (fun n : ℕ => 2 * (√(n : ℝ) * e n)) atTop (𝓝 0) := by
    simpa using he0.const_mul 2
  refine tendsto_zero_of_recursion (x := fun n : ℕ => √(n : ℝ) * m n) (n₀ := n₀) hκ
    (fun n => mul_nonneg (Real.sqrt_nonneg _) (hm n)) hη fun n hn => ?_
  obtain ⟨hn0, -, -⟩ := startTime_spec hρ (hn₀.trans hn)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have h1 := sqrt_succ_mul_contraction_le hρ (hn₀.trans hn)
  have h2 := mul_le_mul_of_nonneg_left (h n hn) (Real.sqrt_nonneg ((n : ℝ) + 1))
  have h3 := mul_le_mul_of_nonneg_right h1 (hm n)
  have h4 : √((n : ℝ) + 1) ≤ 2 * √(n : ℝ) := by
    have h5 : √((n : ℝ) + 1) ≤ √(4 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have h6 : √(4 * (n : ℝ)) = 2 * √(n : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rwa [h6] at h5
  have h7 : 0 ≤ ((n : ℝ) + 1)⁻¹ * e n := mul_nonneg (by positivity) (he n)
  have h8 := mul_le_mul_of_nonneg_right h4 h7
  push_cast
  nlinarith



noncomputable def incBound (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max ((1 - c * ((n : ℝ) + 1)⁻¹) * incBound c n) ((n : ℝ) + 1)⁻¹

theorem incBound_nonneg (c : ℝ) (n : ℕ) : 0 ≤ incBound c n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_of_le_right (by positivity)

theorem tendsto_incBound {c : ℝ} (hc : 0 < c) : Tendsto (incBound c) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => incBound c n ^ 2) atTop (𝓝 0) := by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_mul_inv_succ_le_one c)
    refine tendsto_zero_of_recursion (η := fun n : ℕ => ((n : ℝ) + 1)⁻¹) (n₀ := n₀) hc
      (fun n => sq_nonneg _) tendsto_inv_succ fun n hn => ?_
    have h2 : 0 ≤ 1 - c * ((n : ℝ) + 1)⁻¹ := by linarith [hn₀ n hn]
    have h3 : 1 - c * ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      have : 0 ≤ c * ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    have h4 := incBound_nonneg c n
    have h5 : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    change max ((1 - c * ((n : ℝ) + 1)⁻¹) * incBound c n) ((n : ℝ) + 1)⁻¹ ^ 2 ≤ _
    rcases max_cases ((1 - c * ((n : ℝ) + 1)⁻¹) * incBound c n) ((n : ℝ) + 1)⁻¹ with
      ⟨h6, -⟩ | ⟨h6, -⟩
    · rw [h6, mul_pow]
      have h7 : (1 - c * ((n : ℝ) + 1)⁻¹) ^ 2 ≤ 1 - c * ((n : ℝ) + 1)⁻¹ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h7 (sq_nonneg (incBound c n)), mul_nonneg h5 h5]
    · rw [h6]
      nlinarith [mul_nonneg h2 (sq_nonneg (incBound c n))]
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  simp only [Real.sqrt_zero] at h2
  refine h2.congr fun n => ?_
  simp [Real.sqrt_sq (incBound_nonneg c n)]

end CovarianceLoss.ExternalLimit
