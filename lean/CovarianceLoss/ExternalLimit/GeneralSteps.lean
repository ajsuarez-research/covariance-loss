import CovarianceLoss.ExternalLimit.Contraction
import CovarianceLoss.SpectralCollapse.GainAsymptotics

































namespace CovarianceLoss.ExternalLimit

open Filter Finset CovarianceLoss.SpectralCollapse
open scoped Topology RealInnerProductSpace



theorem tendsto_zero_of_max_contraction {x p e : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hp : ∀ᶠ i in atTop, 0 ≤ p i ∧ p i ≤ 1)
    (hsum : Tendsto (fun n => ∑ i ∈ range n, p i) atTop atTop) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, x (i + 1) ≤ max ((1 - p i) * x i) (e i)) : Tendsto x atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (hx i), fun ε hε => ?_⟩
  have hd : Tendsto (fun i => max (x i - ε / 2) 0) atTop (𝓝 0) := by
    refine tendsto_zero_of_contraction (e := fun _ => 0) (fun i => le_max_right _ _) hp hsum
      tendsto_const_nhds ?_
    filter_upwards [hp, h, he.eventually_le_const (half_pos hε)] with i hpi hi hei
    have h0 : (0 : ℝ) ≤ 1 - p i := by linarith [hpi.2]
    have h2 : x i - ε / 2 ≤ max (x i - ε / 2) 0 := le_max_left _ _
    have h3 := mul_le_mul_of_nonneg_left h2 h0
    have h4 : (0 : ℝ) ≤ (1 - p i) * max (x i - ε / 2) 0 := mul_nonneg h0 (le_max_right _ _)
    have h5 : 0 ≤ p i * ε := mul_nonneg hpi.1 hε.le
    rw [mul_zero, add_zero]
    refine max_le ?_ h4
    rcases le_max_iff.1 hi with h1 | h1
    · nlinarith
    · linarith
  filter_upwards [hd.eventually_lt_const (half_pos hε)] with i hi
  have h1 := le_max_left (x i - ε / 2) 0
  linarith



theorem tendsto_ratio_of_tendsto_log {γ : ℕ → ℝ} {c : ℝ} (hpos : ∀ k, 0 < γ (k + 1))
    (h0 : Tendsto γ atTop (𝓝 0))
    (hlog : Tendsto (fun k => Real.log (γ k / γ (k + 1)) / γ (k + 1)) atTop (𝓝 c)) :
    Tendsto (fun k => (γ k / γ (k + 1) - 1) / γ (k + 1)) atTop (𝓝 c) := by
  have h1 : Tendsto (fun k => γ (k + 1)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).2 h0
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, x = fun k => Real.log (γ k / γ (k + 1)) := ⟨_, rfl⟩
  have hxk (k : ℕ) : x k = Real.log (γ k / γ (k + 1)) := by rw [hx]
  have hlog' : Tendsto (fun k => x k / γ (k + 1)) atTop (𝓝 c) := by
    rw [hx]
    exact hlog
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have h := hlog'.mul h1
    rw [mul_zero] at h
    refine h.congr fun k => ?_
    rw [div_mul_cancel₀ _ (hpos k).ne']
  have h2 : Tendsto (fun k => (x k / γ (k + 1)) ^ 2 * γ (k + 1)) atTop (𝓝 0) := by
    have h := (hlog'.pow 2).mul h1
    rwa [mul_zero] at h
  have h3 : Tendsto (fun k => (Real.exp (x k) - 1 - x k) / γ (k + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    have hx1 : ∀ᶠ k in atTop, |x k| ≤ 1 := by
      have h := hx0.abs
      rw [abs_zero] at h
      exact h.eventually_le_const zero_lt_one
    filter_upwards [hx1] with k hk
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos k)]
    calc |Real.exp (x k) - 1 - x k| / γ (k + 1)
        ≤ x k ^ 2 / γ (k + 1) :=
          div_le_div_of_nonneg_right (Real.abs_exp_sub_one_sub_id_le hk) (hpos k).le
      _ = (x k / γ (k + 1)) ^ 2 * γ (k + 1) := by
          have := (hpos k).ne'
          field_simp
  have h4 := hlog'.add h3
  rw [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [hxk, Real.exp_log (div_pos (hpos j) (hpos (j + 1)))]
  ring

 
theorem tendsto_ratio_one {γ : ℕ → ℝ} {c : ℝ} (hpos : ∀ k, 0 < γ (k + 1))
    (h0 : Tendsto γ atTop (𝓝 0))
    (hratio : Tendsto (fun n => (γ n / γ (n + 1) - 1) / γ (n + 1)) atTop (𝓝 c)) :
    Tendsto (fun n => γ n / γ (n + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k => γ (k + 1)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).2 h0
  have h := (hratio.mul h1).const_add 1
  rw [mul_zero, add_zero] at h
  refine h.congr fun n => ?_
  rw [div_mul_cancel₀ _ (hpos n).ne']
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]





structure StepContraction (γ : ℕ → ℝ) (A : H →L[ℝ] H) (c κ K : ℝ) (N : ℕ) : Prop where
  pos : ∀ k, 0 < γ (k + 1)
  tendsto_zero : Tendsto γ atTop (𝓝 0)
  diverge : Tendsto (fun n => ∑ k ∈ range n, γ (k + 1)) atTop atTop
  ratio : Tendsto (fun n => (γ n / γ (n + 1) - 1) / γ (n + 1)) atTop (𝓝 c)
  rate_pos : 0 < κ
  one_le : 1 ≤ N
  contraction : ∀ n, N ≤ n → √(γ n / γ (n + 1)) * ‖1 - γ (n + 1) • A‖ ≤ 1 - κ * γ (n + 1)
  ratio_bound : ∀ n, N ≤ n → |γ n / γ (n + 1) - 1| ≤ K * γ (n + 1)
  le_two_mul : ∀ n, N ≤ n → γ (n + 1) ≤ 2 * γ n
  le_two_mul' : ∀ n, N ≤ n → γ n ≤ 2 * γ (n + 1)




theorem exists_stepContraction {γ : ℕ → ℝ} {A : H →L[ℝ] H} {c ρ' : ℝ}
    (hpos : ∀ k, 0 < γ (k + 1)) (h0 : Tendsto γ atTop (𝓝 0))
    (hdiv : Tendsto (fun n => ∑ k ∈ range n, γ (k + 1)) atTop atTop)
    (hratio : Tendsto (fun n => (γ n / γ (n + 1) - 1) / γ (n + 1)) atTop (𝓝 c))
    (hA : ∀ x, ρ' * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (hc : c / 2 < ρ') :
    ∃ (κ K : ℝ) (N : ℕ), StepContraction γ A c κ K N := by
  obtain ⟨ρ, hρc, hρρ'⟩ := exists_between hc
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (ρ - c / 2) / 2 := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    rw [hκdef]
    linarith
  obtain ⟨cn, hcn⟩ : ∃ cn : ℕ → ℝ, cn = fun n => (γ n / γ (n + 1) - 1) / γ (n + 1) := ⟨_, rfl⟩
  have hcnn (n : ℕ) : cn n * γ (n + 1) = γ n / γ (n + 1) - 1 := by
    rw [hcn]
    exact div_mul_cancel₀ _ (hpos n).ne'
  have hcn' : Tendsto cn atTop (𝓝 c) := by
    rw [hcn]
    exact hratio
  have h1 : Tendsto (fun n => γ (n + 1)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).2 h0
  have e1 : ∀ᶠ n in atTop, γ (n + 1) * ‖A‖ ^ 2 ≤ 2 * (ρ' - ρ) ∧ ρ * γ (n + 1) ≤ 1 := by
    have ha := h1.mul_const (‖A‖ ^ 2)
    rw [zero_mul] at ha
    have hb := h1.const_mul ρ
    rw [mul_zero] at hb
    exact (ha.eventually_le_const (by linarith)).and (hb.eventually_le_const zero_lt_one)
  have e2 : ∀ᶠ n in atTop, κ ≤ ρ - cn n / 2 + cn n * ρ / 2 * γ (n + 1) := by
    have h := ((hcn'.div_const 2).const_sub ρ).add (((hcn'.mul_const ρ).div_const 2).mul h1)
    rw [mul_zero, add_zero] at h
    refine h.eventually_const_le ?_
    rw [hκdef]
    linarith
  have e3 : ∀ᶠ n in atTop, |cn n| ≤ |c| + 1 :=
    hcn'.abs.eventually_le_const (lt_add_one _)
  have e4 : ∀ᶠ n in atTop, 1 / 2 ≤ γ n / γ (n + 1) ∧ γ n / γ (n + 1) ≤ 2 := by
    have h := tendsto_ratio_one hpos h0 hratio
    exact (h.eventually_const_le (by norm_num)).and (h.eventually_le_const (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and e4)))
  have hgn (n : ℕ) (hn : max N 1 ≤ n) : 0 < γ n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := le_of_max_le_right hn; omega⟩
    exact hpos k
  refine ⟨κ, |c| + 1, max N 1, hpos, h0, hdiv, hratio, hκ, le_max_right _ _, fun n hn => ?_,
    fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨⟨h1a, h1b⟩, h2, -, -⟩ := hN n (le_of_max_le_left hn)
    have hg := hpos n
    have hF : ‖1 - γ (n + 1) • A‖ ≤ 1 - ρ * γ (n + 1) :=
      norm_one_sub_smul_le hA le_rfl hg.le h1a h1b
    have ht : 0 ≤ γ n / γ (n + 1) := (div_pos (hgn n hn) hg).le
    have hx : -1 ≤ cn n * γ (n + 1) := by
      rw [hcnn]
      linarith
    have hs : √(γ n / γ (n + 1)) ≤ 1 + cn n * γ (n + 1) / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      have e : γ n / γ (n + 1) = 1 + cn n * γ (n + 1) := by
        rw [hcnn]
        ring
      rw [e]
      nlinarith [sq_nonneg (cn n * γ (n + 1))]
    have h3 := mul_le_mul_of_nonneg_right h2 hg.le
    calc √(γ n / γ (n + 1)) * ‖1 - γ (n + 1) • A‖
        ≤ (1 + cn n * γ (n + 1) / 2) * (1 - ρ * γ (n + 1)) :=
          mul_le_mul hs hF (norm_nonneg _) (by linarith)
      _ ≤ 1 - κ * γ (n + 1) := by nlinarith
  · obtain ⟨-, -, h3, -⟩ := hN n (le_of_max_le_left hn)
    rw [← hcnn, abs_mul, abs_of_pos (hpos n)]
    exact mul_le_mul_of_nonneg_right h3 (hpos n).le
  · obtain ⟨-, -, -, h4, -⟩ := hN n (le_of_max_le_left hn)
    rw [le_div_iff₀ (hpos n)] at h4
    linarith
  · obtain ⟨-, -, -, -, h4⟩ := hN n (le_of_max_le_left hn)
    rwa [div_le_iff₀ (hpos n)] at h4

namespace StepContraction

variable {γ : ℕ → ℝ} {A : H →L[ℝ] H} {c κ K : ℝ} {N : ℕ}

theorem pos_of_le (hS : StepContraction γ A c κ K N) {n : ℕ} (hn : N ≤ n) : 0 < γ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hS.one_le; omega⟩
  exact hS.pos k

theorem rate_mul_le_one (hS : StepContraction γ A c κ K N) {n : ℕ} (hn : N ≤ n) :
    κ * γ (n + 1) ≤ 1 := by
  have h := hS.contraction n hn
  have h0 : 0 ≤ √(γ n / γ (n + 1)) * ‖1 - γ (n + 1) • A‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  linarith

theorem bound_nonneg (hS : StepContraction γ A c κ K N) : 0 ≤ K := by
  have h := (abs_nonneg _).trans (hS.ratio_bound N le_rfl)
  exact nonneg_of_mul_nonneg_left h (hS.pos N)



theorem ratio_mul_norm_sq_le (hS : StepContraction γ A c κ K N) {n : ℕ} (hn : N ≤ n) :
    γ n / γ (n + 1) * ‖1 - γ (n + 1) • A‖ ^ 2 ≤ 1 - κ * γ (n + 1) := by
  have h := hS.contraction n hn
  have h0 : 0 ≤ √(γ n / γ (n + 1)) * ‖1 - γ (n + 1) • A‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have h1 := hS.rate_mul_le_one hn
  have h2 : 0 ≤ κ * γ (n + 1) := mul_nonneg hS.rate_pos.le (hS.pos n).le
  have ht : 0 ≤ γ n / γ (n + 1) := div_nonneg (hS.pos_of_le hn).le (hS.pos n).le
  have e : γ n / γ (n + 1) * ‖1 - γ (n + 1) • A‖ ^ 2 =
      (√(γ n / γ (n + 1)) * ‖1 - γ (n + 1) • A‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ht]
  have h3 := pow_le_pow_left₀ h0 h 2
  have h4 := mul_nonneg h2 (sub_nonneg.2 h1)
  rw [e]
  nlinarith

theorem sqrt_le_two_mul (hS : StepContraction γ A c κ K N) {n : ℕ} (hn : N ≤ n) :
    √(γ (n + 1)) ≤ 2 * √(γ n) := by
  have h0 := (hS.pos_of_le hn).le
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt h0]
  linarith [hS.le_two_mul n hn]

theorem sqrt_le_two_mul' (hS : StepContraction γ A c κ K N) {n : ℕ} (hn : N ≤ n) :
    √(γ n) ≤ 2 * √(γ (n + 1)) := by
  have h0 := (hS.pos n).le
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt h0]
  linarith [hS.le_two_mul' n hn]

theorem tendsto_succ (hS : StepContraction γ A c κ K N) :
    Tendsto (fun n => γ (n + 1)) atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).2 hS.tendsto_zero

theorem eventually_rate (hS : StepContraction γ A c κ K N) :
    ∀ᶠ i in atTop, 0 ≤ κ * γ (i + 1) ∧ κ * γ (i + 1) ≤ 1 := by
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ⟨mul_nonneg hS.rate_pos.le (hS.pos n).le, hS.rate_mul_le_one hn⟩

theorem tendsto_sum_rate (hS : StepContraction γ A c κ K N) :
    Tendsto (fun n => ∑ i ∈ range n, κ * γ (i + 1)) atTop atTop := by
  refine (hS.diverge.const_mul_atTop hS.rate_pos).congr fun n => ?_
  rw [mul_sum]



theorem tendsto_zero_of_le (hS : StepContraction γ A c κ K N) {x e : ℕ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, N ≤ n → x (n + 1) ≤ (1 - κ * γ (n + 1)) * x n + γ (n + 1) * e n) :
    Tendsto x atTop (𝓝 0) := by
  refine tendsto_zero_of_contraction (p := fun i => κ * γ (i + 1)) (e := fun i => e i / κ) hx
    hS.eventually_rate hS.tendsto_sum_rate ?_ ?_
  · have h1 := he.div_const κ
    rwa [zero_div] at h1
  · filter_upwards [eventually_ge_atTop N] with n hn
    refine (h n hn).trans (le_of_eq ?_)
    have := hS.rate_pos.ne'
    field_simp



theorem tendsto_zero_of_le_max (hS : StepContraction γ A c κ K N) {x e : ℕ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, N ≤ n → x (n + 1) ≤ max ((1 - κ * γ (n + 1)) * x n) (e n)) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_max_contraction (p := fun i => κ * γ (i + 1)) hx hS.eventually_rate
    hS.tendsto_sum_rate he ((eventually_ge_atTop N).mono h)

end StepContraction

section Comparison

variable {γ : ℕ → ℝ} {A : H →L[ℝ] H} {c κ K x₀ : ℝ} {N : ℕ} {ζ : ℕ → ℝ}



noncomputable def stepRec (γ : ℕ → ℝ) (κ : ℝ) (N : ℕ) (x₀ : ℝ) (ζ : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
    if N ≤ n then (1 - κ * γ (n + 1)) * stepRec γ κ N x₀ ζ n + γ (n + 1) * ζ n else x₀

theorem stepRec_succ {n : ℕ} (hn : N ≤ n) : stepRec γ κ N x₀ ζ (n + 1) =
    (1 - κ * γ (n + 1)) * stepRec γ κ N x₀ ζ n + γ (n + 1) * ζ n := by
  rw [stepRec, ite_eq_left hn]

theorem stepRec_of_le {n : ℕ} (hn : n ≤ N) : stepRec γ κ N x₀ ζ n = x₀ := by
  cases n with
  | zero => rfl
  | succ n => rw [stepRec, ite_eq_right (by omega)]

theorem stepRec_nonneg (hS : StepContraction γ A c κ K N) (hx₀ : 0 ≤ x₀) (hζ : ∀ k, 0 ≤ ζ k)
    (n : ℕ) : 0 ≤ stepRec γ κ N x₀ ζ n := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    by_cases hn : N ≤ n
    · rw [stepRec_succ hn]
      have h1 := hS.rate_mul_le_one hn
      exact add_nonneg (mul_nonneg (by linarith) ih) (mul_nonneg (hS.pos n).le (hζ n))
    · rw [stepRec_of_le (by omega)]
      exact hx₀



theorem StepContraction.le_mul_stepRec (hS : StepContraction γ A c κ K N) {x : ℕ → ℝ} {M : ℝ}
    (h0 : x N ≤ M)
    (h : ∀ n, N ≤ n → x (n + 1) ≤ (1 - κ * γ (n + 1)) * x n + γ (n + 1) * (M * ζ n)) {n : ℕ}
    (hn : N ≤ n) : x n ≤ M * stepRec γ κ N 1 ζ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [stepRec_of_le le_rfl, mul_one]
    exact h0
  | succ n hn ih =>
    rw [stepRec_succ hn]
    have h1 := hS.rate_mul_le_one hn
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 - κ * γ (n + 1))
    calc x (n + 1) ≤ (1 - κ * γ (n + 1)) * x n + γ (n + 1) * (M * ζ n) := h n hn
      _ ≤ (1 - κ * γ (n + 1)) * (M * stepRec γ κ N 1 ζ n) + γ (n + 1) * (M * ζ n) := by linarith
      _ = _ := by ring

end Comparison

end CovarianceLoss.ExternalLimit
