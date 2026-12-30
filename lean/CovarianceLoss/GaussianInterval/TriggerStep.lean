import CovarianceLoss.GaussianInterval.ExitStep
import CovarianceLoss.GaussianInterval.UrnMoments











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set

section Rising

 
theorem mul_rising_add_one (r : ℕ) (x : ℝ) :
    x * (ascPochhammer ℝ r).eval (x + 1) = (ascPochhammer ℝ r).eval x * (x + r) := by
  rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

 
noncomputable def clockWeight (r : ℕ) (e N T : ℝ) : ℝ :=
  (ascPochhammer ℝ r).eval e * ((ascPochhammer ℝ r).eval N / (ascPochhammer ℝ r).eval T)

variable {r : ℕ} {e N T : ℝ}

theorem clockWeight_nonneg (he : 0 ≤ e) (hN : 0 ≤ N) (hT : 0 ≤ T) : 0 ≤ clockWeight r e N T :=
  mul_nonneg (rising_nonneg r he) (div_nonneg (rising_nonneg r hN) (rising_nonneg r hT))

theorem rising_ratio_le_one (hN : 0 < N) (hT : N ≤ T) :
    (ascPochhammer ℝ r).eval N / (ascPochhammer ℝ r).eval T ≤ 1 :=
  (div_le_one (ascPochhammer_pos r T (hN.trans_le hT))).2 (rising_mono r hN.le hT)

theorem clockWeight_le (he : 0 ≤ e) (hN : 0 < N) (hT : N ≤ T) :
    clockWeight r e N T ≤ (ascPochhammer ℝ r).eval e :=
  mul_le_of_le_one_right (rising_nonneg r he) (rising_ratio_le_one hN hT)

theorem clockWeight_self (hN : 0 < N) : clockWeight r e N N = (ascPochhammer ℝ r).eval e := by
  rw [clockWeight, div_self (ascPochhammer_pos r N hN).ne', mul_one]

 
theorem clockWeight_add_one_right (hT : 0 < T) :
    clockWeight r e N (T + 1) = clockWeight r e N T * (T / (T + r)) := by
  have h1 := mul_rising_add_one r T
  have h2 := (ascPochhammer_pos r T hT).ne'
  have h3 := (ascPochhammer_pos r (T + 1) (by linarith)).ne'
  have h4 : T + r ≠ 0 := by positivity
  rw [clockWeight, clockWeight]
  field_simp
  linear_combination (-(ascPochhammer ℝ r).eval e * (ascPochhammer ℝ r).eval N) * h1

 
theorem clockWeight_add_one_left (he : 0 < e) :
    clockWeight r (e + 1) N T = clockWeight r e N T * (1 + r / e) := by
  have h1 := mul_rising_add_one r e
  have h2 : (ascPochhammer ℝ r).eval (e + 1) = (ascPochhammer ℝ r).eval e * (1 + r / e) := by
    field_simp
    linarith
  rw [clockWeight, clockWeight, h2]
  ring

 
theorem abs_rising_ratio_sub_pow_le (hN : 0 < N) (hT : N ≤ T) (r : ℕ) :
    |(ascPochhammer ℝ r).eval N / (ascPochhammer ℝ r).eval T - (N / T) ^ r| ≤ r ^ 2 / N := by
  have hT0 : 0 < T := hN.trans_le hT
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 0 ≤ (N + r) / (T + r) := by positivity
    have h2 : (N + r) / (T + r) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h3 : (N / T) ^ r ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hT0).2 hT)
    have h4 : 0 ≤ (N / T) ^ r := by positivity
    have h5 : |(N + r) / (T + r) - N / T| ≤ r / N := by
      have h6 : (N + r) / (T + r) - N / T = r * (T - N) / (T * (T + r)) := by
        field_simp
        ring
      rw [h6, abs_of_nonneg (div_nonneg (mul_nonneg r.cast_nonneg (sub_nonneg.2 hT))
        (by positivity)), div_le_div_iff₀ (by positivity) hN]
      have h7 : (T - N) * N ≤ T * (T + r) :=
        mul_le_mul (by linarith) (by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)]) hN.le hT0.le
      calc r * (T - N) * N = r * ((T - N) * N) := by ring
        _ ≤ r * (T * (T + r)) := mul_le_mul_of_nonneg_left h7 r.cast_nonneg
    have h6 : (ascPochhammer ℝ (r + 1)).eval N / (ascPochhammer ℝ (r + 1)).eval T -
        (N / T) ^ (r + 1) =
          ((ascPochhammer ℝ r).eval N / (ascPochhammer ℝ r).eval T - (N / T) ^ r) *
            ((N + r) / (T + r)) + (N / T) ^ r * ((N + r) / (T + r) - N / T) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, pow_succ]
      ring
    rw [h6]
    calc |((ascPochhammer ℝ r).eval N / (ascPochhammer ℝ r).eval T - (N / T) ^ r) *
            ((N + r) / (T + r)) + (N / T) ^ r * ((N + r) / (T + r) - N / T)|
        ≤ |(ascPochhammer ℝ r).eval N / (ascPochhammer ℝ r).eval T - (N / T) ^ r| *
            ((N + r) / (T + r)) + (N / T) ^ r * |(N + r) / (T + r) - N / T| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h4]
      _ ≤ r ^ 2 / N * 1 + 1 * (r / N) := by gcongr
      _ ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / N := by
          rw [mul_one, one_mul, ← add_div]
          gcongr
          push_cast
          nlinarith [(r.cast_nonneg : (0 : ℝ) ≤ r)]

 
theorem rising_ratio_le (hN : 0 < N) (hT : N ≤ T) (hr : r ≠ 0) :
    (ascPochhammer ℝ r).eval N / (ascPochhammer ℝ r).eval T ≤ N / T := by
  have hT0 : 0 < T := hN.trans_le hT
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : ((N : ℝ) + (r + 1 : ℕ)) / (T + (r + 1 : ℕ)) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    rw [ascPochhammer_succ_eval (r + 1) N, ascPochhammer_succ_eval (r + 1) T, mul_div_mul_comm]
    exact (mul_le_of_le_one_right (div_nonneg (rising_nonneg _ hN.le) (rising_nonneg _ hT0.le))
      h1).trans (ih (Nat.succ_ne_zero r))

end Rising

section Sine

variable {E : Type*} [MeasurableSpace E] {Q : Measure E} [IsProbabilityMeasure Q] {f : E → ℝ}
  {B : ℝ}

 
theorem abs_integral_sin_sub_le (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (u s : ℝ) :
    |∫ y, Real.sin (u + s * (f y - ∫ t, f t ∂Q)) ∂Q -
      Real.sin u * (1 - s ^ 2 * Var[f; Q] / 2)| ≤ 4 * (2 * B * |s|) ^ 3 := by
  have hfi : Integrable f Q := integrable_of_abs_le hf hB
  set c : ℝ := ∫ t, f t ∂Q with hc
  have hc1 : |c| ≤ B := abs_integral_le_of_abs_le hB
  have hv (y : E) : |s * (f y - c)| ≤ 2 * B * |s| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hB y])) (abs_nonneg s)
  have h1i : Integrable (fun y => f y - c) Q := hfi.sub (integrable_const c)
  have h2i : Integrable (fun y => (f y - c) ^ 2) Q :=
    ((memLp_two_of_abs_le hf hB).sub (memLp_const c)).integrable_sq
  have h2 (y : E) : Real.sin u * (1 - (s * (f y - c)) ^ 2 / 2) + s * (f y - c) * Real.cos u =
      (Real.sin u + s * Real.cos u * (f y - c)) - Real.sin u * s ^ 2 / 2 * (f y - c) ^ 2 := by
    ring
  have h3i : Integrable (fun y => Real.sin u + s * Real.cos u * (f y - c)) Q :=
    (integrable_const _).add (h1i.const_mul _)
  have hpol : Integrable (fun y => Real.sin u * (1 - (s * (f y - c)) ^ 2 / 2) +
      s * (f y - c) * Real.cos u) Q := by
    simp only [h2]
    exact h3i.sub (h2i.const_mul _)
  have h1 : ∫ y, (Real.sin u * (1 - (s * (f y - c)) ^ 2 / 2) + s * (f y - c) * Real.cos u) ∂Q =
      Real.sin u * (1 - s ^ 2 * Var[f; Q] / 2) := by
    simp only [h2]
    rw [integral_sub h3i (h2i.const_mul _),
      integral_add (integrable_const _) (h1i.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul, integral_sub hfi (integrable_const c),
      integral_const, probReal_univ, one_smul, ← hc, sub_self, variance_eq_integral
        hf.aemeasurable]
    ring
  have hsin : Integrable (fun y => Real.sin (u + s * (f y - c))) Q :=
    integrable_of_abs_le (by fun_prop) fun y => Real.abs_sin_le_one _
  rw [← h1, ← integral_sub hsin hpol]
  have h8 := norm_integral_le_of_norm_le_const (μ := Q) (C := 4 * (2 * B * |s|) ^ 3)
    (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le
      ((abs_sin_add_sub_le u (s * (f y - c))).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hv y) 3) (by norm_num))))
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h8

 
theorem abs_integral_weighted_sin_sub_le (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {A : Set E}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {ρ : ℝ} (hρ : 0 ≤ ρ) (u s : ℝ) :
    |∫ y, (1 + if y ∈ A then ρ else 0) * Real.sin (u + s * (f y - ∫ t, f t ∂Q)) ∂Q -
      Real.sin u * (1 + ρ * Q.real A - s ^ 2 * Var[f; Q] / 2)| ≤
        4 * (2 * B * |s|) ^ 3 + ρ * Q.real A * (2 * B * |s|) := by
  have hB0 : 0 ≤ B := by
    have h := abs_integral_le_of_abs_le (q := Q) hB
    exact (abs_nonneg _).trans h
  set c : ℝ := ∫ t, f t ∂Q with hc
  have hc1 : |c| ≤ B := abs_integral_le_of_abs_le hB
  have hsin : Integrable (fun y => Real.sin (u + s * (f y - c))) Q :=
    integrable_of_abs_le (by fun_prop) fun y => Real.abs_sin_le_one _
  have h1 (y : E) : (1 + if y ∈ A then ρ else 0) * Real.sin (u + s * (f y - c)) =
      Real.sin (u + s * (f y - c)) + A.indicator (fun y => ρ * Real.sin (u + s * (f y - c))) y := by
    by_cases hy : y ∈ A
    · rw [ite_eq_left hy, indicator_of_mem hy]
      ring
    · rw [ite_eq_right hy, indicator_of_notMem hy]
      ring
  have h2 : ∫ y, (1 + if y ∈ A then ρ else 0) * Real.sin (u + s * (f y - c)) ∂Q =
      ∫ y, Real.sin (u + s * (f y - c)) ∂Q + ∫ y in A, ρ * Real.sin (u + s * (f y - c)) ∂Q := by
    simp only [h1]
    rw [integral_add hsin ((hsin.const_mul ρ).indicator hA), integral_indicator hA]
  have h3 : |∫ y in A, ρ * Real.sin (u + s * (f y - c)) ∂Q - ρ * Q.real A * Real.sin u| ≤
      ρ * Q.real A * (2 * B * |s|) := by
    have h4 : ρ * Q.real A * Real.sin u = ∫ _ in A, ρ * Real.sin u ∂Q := by
      rw [setIntegral_const, smul_eq_mul]
      ring
    rw [h4, ← integral_sub (hsin.const_mul ρ).integrableOn (integrable_const _)]
    have h5 := norm_setIntegral_le_of_norm_le_const (μ := Q) (s := A) (C := ρ * (2 * B * |s|))
      (f := fun y => ρ * Real.sin (u + s * (f y - c)) - ρ * Real.sin u) (measure_lt_top Q A)
      fun y _ => by
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hρ]
        refine mul_le_mul_of_nonneg_left ?_ hρ
        have h6 := Real.lipschitzWith_sin.dist_le_mul (u + s * (f y - c)) u
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul,
          mul_comm |s|] at h6
        exact h6.trans (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hB y]))
          (abs_nonneg s))
    rw [Real.norm_eq_abs] at h5
    linarith
  have h4 := abs_integral_sin_sub_le (Q := Q) hf hB u s
  rw [← hc] at h4
  rw [h2]
  have h5 : ∫ y, Real.sin (u + s * (f y - c)) ∂Q + ∫ y in A, ρ * Real.sin (u + s * (f y - c)) ∂Q -
      Real.sin u * (1 + ρ * Q.real A - s ^ 2 * Var[f; Q] / 2) =
        (∫ y, Real.sin (u + s * (f y - c)) ∂Q - Real.sin u * (1 - s ^ 2 * Var[f; Q] / 2)) +
          (∫ y in A, ρ * Real.sin (u + s * (f y - c)) ∂Q - ρ * Q.real A * Real.sin u) := by ring
  rw [h5]
  exact (abs_add_le _ _).trans (add_le_add h4 h3)

end Sine

section Scalar

 
noncomputable def triggerError (a θ v B : ℝ) (r : ℕ) (n : ℝ) : ℝ :=
  θ ^ 2 / 2 * (B ^ 2 * ((a + r + 1) / (a + n))) + (θ ^ 2 / 2 * v) ^ 2 / (a + n) +
    32 * B ^ 3 * |θ| ^ 3 * (√n / (a + n)) + 2 * r * B * |θ| * (√n / (a + n))

variable {a n m : ℝ}

theorem triggerError_nonneg (ha : 0 < a) (hn : 0 ≤ n) {B : ℝ} (hB : 0 ≤ B) (θ v : ℝ) (r : ℕ) :
    0 ≤ triggerError a θ v B r n := by
  unfold triggerError
  positivity

theorem clockStep_sub_tilted_le (ha : 0 < a) (hn : 0 ≤ n) (hm : n ≤ m) (r : ℕ) :
    clockStep a n m - (a + m) / (a + m + r) * (n / (a + m + 1) ^ 2) ≤
      clockStep a n m * ((a + r + 1) / (a + n)) := by
  have h1 : 0 < a + n := by linarith
  have h2 : 0 < a + m := by linarith
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have h3 : clockStep a n m - clockStep a n m * ((a + r + 1) / (a + n)) =
      (n - r - 1) / ((a + m) * (a + m + 1)) := by
    unfold clockStep
    field_simp
    ring
  have h4 : (n - r - 1) / ((a + m) * (a + m + 1)) ≤
      (a + m) / (a + m + r) * (n / (a + m + 1) ^ 2) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : (n - r - 1) * ((a + m + r) * (a + m + 1)) ≤ (a + m) * n * (a + m) := by
      rcases le_or_gt (n - r - 1) 0 with h6 | h6
      · exact (mul_nonpos_of_nonpos_of_nonneg h6 (by positivity)).trans (by positivity)
      · have h7 : n - r - 1 ≤ a + m - 1 := by linarith
        have h8 : (n - r - 1) * (a + m + 1) ≤ (a + m) ^ 2 := by nlinarith
        nlinarith [mul_nonneg hr (sub_nonneg.2 h8), mul_pos h6 h2]
    calc (n - r - 1) * ((a + m + r) * (a + m + 1) ^ 2)
        = (n - r - 1) * ((a + m + r) * (a + m + 1)) * (a + m + 1) := by ring
      _ ≤ (a + m) * n * (a + m) * (a + m + 1) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = (a + m) * n * ((a + m) * (a + m + 1)) := by ring
  linarith

 
theorem abs_trigger_step_le (ha : 0 < a) (hn : 0 ≤ n) (hm : n ≤ m) {θ v V B x J : ℝ} {r : ℕ}
    (hB : 0 ≤ B) (hv : 0 ≤ v) (hV0 : 0 ≤ V) (hV : V ≤ B ^ 2) (hx : |x| ≤ 1)
    (hJ : |J - x * (1 + r / (a + m) - (θ * (√n / (a + m + 1))) ^ 2 * V / 2)| ≤
      4 * (2 * B * |θ * (√n / (a + m + 1))|) ^ 3 +
        r / (a + m) * (2 * B * |θ * (√n / (a + m + 1))|)) :
    |Real.exp (-(θ ^ 2 / 2 * v * ((a + n) / (a + m + 1)))) * ((a + m) / (a + m + r) * J) -
      Real.exp (-(θ ^ 2 / 2 * v * ((a + n) / (a + m)))) * x| ≤
        clockStep a n m * (θ ^ 2 / 2 * |V - v| + triggerError a θ v B r n) := by
  have h1 : 0 < a + n := by linarith
  have h2 : 0 < a + m := by linarith
  have h3 : 0 < a + m + 1 := by linarith
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  set Δ := clockStep a n m with hΔ
  have hΔ0 : 0 ≤ Δ := clockStep_nonneg ha hn hm
  set l := θ ^ 2 / 2 with hl
  have hl0 : 0 ≤ l := by positivity
  set κ := (a + m) / (a + m + r) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  set g := κ * (n / (a + m + 1) ^ 2) with hg
  have hg0 : 0 ≤ g := by positivity
  have hs2 : (√n / (a + m + 1)) ^ 2 = n / (a + m + 1) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn]
  have hgΔ : g ≤ Δ :=
    (mul_le_of_le_one_left (by positivity) hκ1).trans (sq_gain_le_clockStep ha hn hm)
  have hsplit : Real.exp (-(l * v * ((a + n) / (a + m)))) =
      Real.exp (-(l * v * ((a + n) / (a + m + 1)))) * Real.exp (-(l * v * Δ)) := by
    rw [← Real.exp_add, hΔ, ← clockStep_eq ha hn hm]
    congr 1
    ring
  have he1 : Real.exp (-(l * v * ((a + n) / (a + m + 1)))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hκr : κ * (1 + r / (a + m) - (θ * (√n / (a + m + 1))) ^ 2 * V / 2) = 1 - l * (V * g) := by
    rw [mul_pow, hs2, hg, hl, hκ]
    field_simp
  have hs0 : 0 ≤ √n / (a + m + 1) := by positivity
  have hs1 : √n / (a + m + 1) ≤ √n / (a + n) :=
    div_le_div_of_nonneg_left (by positivity) h1 (by linarith)
  have hcube : 4 * (2 * B * |θ * (√n / (a + m + 1))|) ^ 3 ≤
      Δ * (32 * B ^ 3 * |θ| ^ 3 * (√n / (a + n))) := by
    have h6 : (√n / (a + m + 1)) ^ 2 ≤ Δ := hs2.trans_le (sq_gain_le_clockStep ha hn hm)
    rw [abs_mul, abs_of_nonneg hs0]
    calc 4 * (2 * B * (|θ| * (√n / (a + m + 1)))) ^ 3
        = 32 * B ^ 3 * |θ| ^ 3 * ((√n / (a + m + 1)) ^ 2 * (√n / (a + m + 1))) := by ring
      _ ≤ 32 * B ^ 3 * |θ| ^ 3 * (Δ * (√n / (a + n))) := by gcongr
      _ = Δ * (32 * B ^ 3 * |θ| ^ 3 * (√n / (a + n))) := by ring
  have hset : r / (a + m) * (2 * B * |θ * (√n / (a + m + 1))|) =
      Δ * (2 * r * B * |θ| * (√n / (a + n))) := by
    rw [abs_mul, abs_of_nonneg hs0, hΔ, clockStep]
    field_simp
  have hlin : |1 - l * (V * g) - Real.exp (-(l * v * Δ))| ≤
      Δ * (l * |V - v| + (l * (B ^ 2 * ((a + r + 1) / (a + n))) + (l * v) ^ 2 / (a + n))) := by
    have h4 := abs_exp_neg_sub_linear_le (mul_nonneg (mul_nonneg hl0 hv) hΔ0)
    have h5 : (l * v * Δ) ^ 2 ≤ Δ * ((l * v) ^ 2 / (a + n)) := by
      have h6 : Δ * Δ ≤ Δ * (a + n)⁻¹ :=
        mul_le_mul_of_nonneg_left (clockStep_le ha hn hm) hΔ0
      calc (l * v * Δ) ^ 2 = (l * v) ^ 2 * (Δ * Δ) := by ring
        _ ≤ (l * v) ^ 2 * (Δ * (a + n)⁻¹) := by gcongr
        _ = Δ * ((l * v) ^ 2 / (a + n)) := by ring
    have h7 : |v * Δ - V * g| ≤ Δ * |V - v| + Δ * (B ^ 2 * ((a + r + 1) / (a + n))) := by
      have h8 : v * Δ - V * g = (v - V) * Δ + V * (Δ - g) := by ring
      have h9 : 0 ≤ Δ - g := sub_nonneg.2 hgΔ
      have h10 : V * (Δ - g) ≤ B ^ 2 * (Δ * ((a + r + 1) / (a + n))) :=
        mul_le_mul hV (clockStep_sub_tilted_le ha hn hm r) h9 (by positivity)
      rw [h8]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hΔ0, abs_of_nonneg (mul_nonneg hV0 h9), abs_sub_comm v V]
      linarith
    have h8 : 1 - l * (V * g) - Real.exp (-(l * v * Δ)) =
        -(Real.exp (-(l * v * Δ)) - (1 - l * v * Δ)) + l * (v * Δ - V * g) := by ring
    rw [h8]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg hl0]
    have h9 := mul_le_mul_of_nonneg_left h7 hl0
    have h10 : 0 ≤ (l * v * Δ) ^ 2 := sq_nonneg _
    linarith
  rw [hsplit, mul_assoc (Real.exp _) (Real.exp _) x, ← mul_sub, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) he1).trans ?_
  have h4 : κ * J - Real.exp (-(l * v * Δ)) * x =
      κ * (J - x * (1 + r / (a + m) - (θ * (√n / (a + m + 1))) ^ 2 * V / 2)) +
        x * (1 - l * (V * g) - Real.exp (-(l * v * Δ))) := by
    rw [← hκr]
    ring
  rw [h4]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hκ0]
  have h5 := (mul_le_of_le_one_left (abs_nonneg _) hx).trans hlin
  have h6 := (mul_le_of_le_one_left (abs_nonneg _) hκ1).trans hJ
  rw [hset] at h6
  have h7 : triggerError a θ v B r n =
      l * (B ^ 2 * ((a + r + 1) / (a + n))) + (l * v) ^ 2 / (a + n) +
      32 * B ^ 3 * |θ| ^ 3 * (√n / (a + n)) + 2 * r * B * |θ| * (√n / (a + n)) := rfl
  rw [h7]
  linarith

end Scalar

end CovarianceLoss.GaussianInterval
