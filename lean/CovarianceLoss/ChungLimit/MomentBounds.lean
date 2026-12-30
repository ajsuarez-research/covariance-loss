import CovarianceLoss.ChungLimit.MomentRecursion
import CovarianceLoss.ChungLimit.ResponseMoments














namespace CovarianceLoss.ChungLimit

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.DriftConvergence
open scoped Topology ENNReal NNReal Nat

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}



structure RobbinsMonro (μ : Measure Ω) (κ : Kernel ℝ ℝ) (α c : ℝ) (x y : ℕ → Ω → ℝ) : Prop where
  law : ∀ n, HasCondDistrib (y n) (x n) κ μ
  step : ∀ n : ℕ, ∀ᵐ ω ∂μ, x (n + 1) ω = x n ω - c / ((n : ℝ) + 1) * (y n ω - α)

 
noncomputable def normalizedError (x : ℕ → Ω → ℝ) (θ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  √((n : ℝ) + 1) * (x n ω - θ)

theorem inv_sqrt_sq (n : ℕ) : (√((n : ℝ) + 1))⁻¹ ^ 2 = ((n : ℝ) + 1)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]

theorem inv_sqrt_le_one (n : ℕ) : (√((n : ℝ) + 1))⁻¹ ≤ 1 := by
  refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

variable {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] {α θ K L c : ℝ} {x y : ℕ → Ω → ℝ}

namespace RobbinsMonro

omit [IsMarkovKernel κ] in
theorem aemeasurable_state (hx : RobbinsMonro μ κ α c x y) (n : ℕ) : AEMeasurable (x n) μ :=
  (hx.law n).aemeasurable_fst

omit [IsMarkovKernel κ] in
theorem aemeasurable_normalizedError (hx : RobbinsMonro μ κ α c x y) (θ : ℝ) (n : ℕ) :
    AEMeasurable (normalizedError x θ n) μ :=
  ((hx.aemeasurable_state n).sub_const θ).const_mul _

variable [IsFiniteMeasure μ]

 
theorem memLp_error (hx : RobbinsMonro μ κ α c x y) (h : ResponseBounds κ α θ K L)
    (h0 : ∀ p : ℕ, MemLp (x 0) p μ) (n p : ℕ) : MemLp (fun ω => x n ω - θ) p μ := by
  induction n generalizing p with
  | zero => exact (h0 p).sub (memLp_const θ)
  | succ n ih =>
    refine ((ih p).sub ((h.memLp_response (hx.law n) ih p).const_mul
      (c / ((n : ℝ) + 1)))).ae_eq ?_
    filter_upwards [hx.step n] with ω hω
    rw [hω]
    simp only [Pi.sub_apply]
    ring

theorem memLp_normalizedError (hx : RobbinsMonro μ κ α c x y) (h : ResponseBounds κ α θ K L)
    (h0 : ∀ p : ℕ, MemLp (x 0) p μ) (n p : ℕ) : MemLp (normalizedError x θ n) p μ :=
  (hx.memLp_error h h0 n p).const_mul _

omit [IsMarkovKernel κ] [IsFiniteMeasure μ] in
theorem normalizedError_succ (hx : RobbinsMonro μ κ α c x y) (θ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂μ, normalizedError x θ (n + 1) ω = normRatio 1 n *
      (√((n : ℝ) + 1) * (x n ω - θ) - c * (√((n : ℝ) + 1))⁻¹ * (y n ω - α)) := by
  filter_upwards [hx.step n] with ω hω
  have h1 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [normalizedError, hω, normRatio, pow_one, div_eq_mul_inv c, ← inv_sqrt_sq]
  field_simp
  ring

 
theorem integral_normalizedError_succ_pow (hx : RobbinsMonro μ κ α c x y)
    (h : ResponseBounds κ α θ K L) (h0 : ∀ p : ℕ, MemLp (x 0) p μ) (n r : ℕ) :
    ∫ ω, normalizedError x θ (n + 1) ω ^ r ∂μ = normRatio r n * ∑ m ∈ range (r + 1),
      (r.choose m : ℝ) * (-(c * (√((n : ℝ) + 1))⁻¹)) ^ m *
        ∫ ω, normalizedError x θ n ω ^ (r - m) * responseMoment κ α m (x n ω) ∂μ := by
  have h1 : ∫ ω, normalizedError x θ (n + 1) ω ^ r ∂μ = ∫ ω, normRatio r n *
      (√((n : ℝ) + 1) * (x n ω - θ) - c * (√((n : ℝ) + 1))⁻¹ * (y n ω - α)) ^ r ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hx.normalizedError_succ θ n] with ω hω
    rw [hω, mul_pow, normRatio_eq_pow r]
  rw [h1, integral_const_mul, h.integral_step_pow (hx.law n) (hx.memLp_error h h0 n)]
  rfl

 
theorem mul_integral_pow_le (hx : RobbinsMonro μ κ α c x y) (h : ResponseBounds κ α θ K L)
    (h0 : ∀ p : ℕ, MemLp (x 0) p μ) (n s : ℕ) :
    K * (√((n : ℝ) + 1))⁻¹ * ∫ ω, normalizedError x θ n ω ^ (2 * s + 2) ∂μ ≤
      ∫ ω, normalizedError x θ n ω ^ (2 * s + 1) * responseMoment κ α 1 (x n ω) ∂μ := by
  obtain ⟨A, -, hA⟩ := h.exists_integral_abs_sub_pow_le 1
  have h1 : Integrable (fun ω => normalizedError x θ n ω ^ (2 * s + 2)) μ := by
    simpa using integrable_pow_mul_pow (hx.memLp_normalizedError h h0 n)
      (hx.memLp_normalizedError h h0 n) (2 * s + 2) 0
  rw [← integral_const_mul]
  refine integral_mono (h1.const_mul _) (integrable_pow_mul_responseMoment hA
    (hx.memLp_error h h0 n) (hx.aemeasurable_state n) _ _) fun ω => ?_
  have hs : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 ≤ (normalizedError x θ n ω ^ s) ^ 2 * √((n : ℝ) + 1) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (h.lower (x n ω)) h2
  simp only
  rw [h.responseMoment_one]
  refine (le_of_eq ?_).trans (h3.trans (le_of_eq ?_))
  · rw [show normalizedError x θ n ω ^ (2 * s + 2) =
      (normalizedError x θ n ω ^ s) ^ 2 * (normalizedError x θ n ω) ^ 2 by ring]
    rw [show (normalizedError x θ n ω) ^ 2 = √((n : ℝ) + 1) ^ 2 * (x n ω - θ) ^ 2 by
      rw [normalizedError, mul_pow]]
    field_simp
  · rw [show normalizedError x θ n ω ^ (2 * s + 1) =
      (normalizedError x θ n ω ^ s) ^ 2 * normalizedError x θ n ω by ring]
    rw [show (normalizedError x θ n ω ^ s) ^ 2 * normalizedError x θ n ω =
      (normalizedError x θ n ω ^ s) ^ 2 * (√((n : ℝ) + 1) * (x n ω - θ)) from rfl]
    ring

 
theorem exists_integral_pow_succ_le (hx : RobbinsMonro μ κ α c x y)
    (h : ResponseBounds κ α θ K L) (h0 : ∀ p : ℕ, MemLp (x 0) p μ) (hc : 0 < c) (s : ℕ)
    {B : ℕ → ℝ} (hB : ∀ k ≤ 2 * s, ∀ n, ∫ ω, |normalizedError x θ n ω| ^ k ∂μ ≤ B k) :
    ∃ A, ∀ n : ℕ, ∫ ω, normalizedError x θ (n + 1) ω ^ (2 * s + 2) ∂μ ≤
      normRatio (2 * s + 2) n *
        ((1 - (2 * s + 2) * (c * K) * ((n : ℝ) + 1)⁻¹ + A * (((n : ℝ) + 1)⁻¹) ^ 2) *
          ∫ ω, normalizedError x θ n ω ^ (2 * s + 2) ∂μ + A * ((n : ℝ) + 1)⁻¹) := by
  choose A hA0 hA using h.exists_integral_abs_sub_pow_le
  refine ⟨∑ m ∈ range (2 * s + 1), ((2 * s + 2).choose (m + 2) : ℝ) * c ^ (m + 2) *
    (A (m + 2) * (|B (2 * s - m)| + 1)), fun n => ?_⟩
  rw [hx.integral_normalizedError_succ_pow h h0]
  refine mul_le_mul_of_nonneg_left ?_ (normRatio_nonneg _ _)
  set ν : ℝ := (√((n : ℝ) + 1))⁻¹ with hν
  have hν0 : 0 < ν := by positivity
  have hν1 : ν ≤ 1 := inv_sqrt_le_one n
  have hν2 : ν ^ 2 = ((n : ℝ) + 1)⁻¹ := inv_sqrt_sq n
  set Z : ℝ := ∫ ω, normalizedError x θ n ω ^ (2 * s + 2) ∂μ with hZ
  have hZa : ∫ ω, |normalizedError x θ n ω| ^ (2 * s + 2) ∂μ = Z := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact Even.pow_abs ⟨s + 1, by ring⟩ _
  have hZ0 : 0 ≤ Z := by
    rw [← hZa]
    exact integral_nonneg fun ω => by positivity
  rw [show 2 * s + 2 + 1 = 2 * s + 1 + 1 + 1 by ring, sum_range_succ', sum_range_succ']
  have h1 : ∀ m ∈ range (2 * s + 1), ((2 * s + 2).choose (m + 1 + 1) : ℝ) *
      (-(c * ν)) ^ (m + 1 + 1) * ∫ ω, normalizedError x θ n ω ^ (2 * s + 2 - (m + 1 + 1)) *
        responseMoment κ α (m + 1 + 1) (x n ω) ∂μ ≤
      ((2 * s + 2).choose (m + 2) : ℝ) * c ^ (m + 2) *
        (A (m + 2) * (|B (2 * s - m)| + 1)) * (ν ^ 2 + ν ^ 4 * Z) := by
    intro m hm
    have hm' : m ≤ 2 * s := by
      have := mem_range.1 hm
      omega
    have h2 := abs_integral_pow_mul_responseMoment_le (hA (m + 2)) (hx.memLp_error h h0 n)
      (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)) (2 * s - m)
    have h3 : (2 * s - m) + (m + 2) = 2 * s + 2 := by omega
    rw [h3] at h2
    have h4 : |∫ ω, normalizedError x θ n ω ^ (2 * s - m) *
        responseMoment κ α (m + 2) (x n ω) ∂μ| ≤
        A (m + 2) * (∫ ω, |normalizedError x θ n ω| ^ (2 * s - m) ∂μ + ν ^ (m + 2) * Z) := by
      rw [← hZa]
      exact h2
    have h5 : ν ^ (m + 2) ≤ ν ^ 2 := pow_le_pow_of_le_one hν0.le hν1 (by omega)
    have h6 : ∫ ω, |normalizedError x θ n ω| ^ (2 * s - m) ∂μ ≤ |B (2 * s - m)| + 1 :=
      (hB (2 * s - m) (by omega) n).trans (by linarith [le_abs_self (B (2 * s - m))])
    have h7 : A (m + 2) * (∫ ω, |normalizedError x θ n ω| ^ (2 * s - m) ∂μ + ν ^ (m + 2) * Z) ≤
        A (m + 2) * ((|B (2 * s - m)| + 1) * (1 + ν ^ 2 * Z)) := by
      refine mul_le_mul_of_nonneg_left ?_ (hA0 _)
      have h8 : ν ^ (m + 2) * Z ≤ ν ^ 2 * Z := mul_le_mul_of_nonneg_right h5 hZ0
      have h9 : 0 ≤ |B (2 * s - m)| * (ν ^ 2 * Z) := by positivity
      nlinarith
    have h8 : (2 * s + 2 - (m + 1 + 1)) = 2 * s - m := by omega
    rw [h8]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos (mul_pos hc hν0), Nat.abs_cast, mul_pow]
    calc ((2 * s + 2).choose (m + 1 + 1) : ℝ) * (c ^ (m + 1 + 1) * ν ^ (m + 1 + 1)) *
          |∫ ω, normalizedError x θ n ω ^ (2 * s - m) *
            responseMoment κ α (m + 1 + 1) (x n ω) ∂μ|
        ≤ ((2 * s + 2).choose (m + 2) : ℝ) * (c ^ (m + 2) * ν ^ 2) *
          (A (m + 2) * ((|B (2 * s - m)| + 1) * (1 + ν ^ 2 * Z))) := by
          refine mul_le_mul ?_ (h4.trans h7) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by positivity))
            (by positivity)
      _ = _ := by ring
  have h2 : ((2 * s + 2).choose (0 + 1) : ℝ) * (-(c * ν)) ^ (0 + 1) *
      ∫ ω, normalizedError x θ n ω ^ (2 * s + 2 - (0 + 1)) *
        responseMoment κ α (0 + 1) (x n ω) ∂μ ≤ -((2 * s + 2) * (c * K) * ν ^ 2 * Z) := by
    have h3 := mul_le_mul_of_nonneg_left (hx.mul_integral_pow_le h h0 n s)
      (by positivity : 0 ≤ (2 * (s : ℝ) + 2) * (c * ν))
    have h4 : (2 * s + 2 - (0 + 1)) = 2 * s + 1 := by omega
    rw [h4, zero_add, Nat.choose_one_right, pow_one]
    push_cast
    nlinarith
  have h3 : ((2 * s + 2).choose 0 : ℝ) * (-(c * ν)) ^ 0 *
      ∫ ω, normalizedError x θ n ω ^ (2 * s + 2 - 0) * responseMoment κ α 0 (x n ω) ∂μ = Z := by
    simp [responseMoment_zero, hZ]
  refine (add_le_add (add_le_add (sum_le_sum h1) h2) h3.le).trans (le_of_eq ?_)
  rw [← sum_mul, ← hν2]
  ring




theorem exists_integral_abs_normalizedError_pow_le [IsProbabilityMeasure μ]
    (hx : RobbinsMonro μ κ α c x y) (h : ResponseBounds κ α θ K L)
    (h0 : ∀ p : ℕ, MemLp (x 0) p μ) (hc : 1 / 2 < c * K) (k : ℕ) :
    ∃ B, ∀ n, ∫ ω, |normalizedError x θ n ω| ^ k ∂μ ≤ B := by
  have hc0 : 0 < c := pos_of_mul_pos_left (by linarith : 0 < c * K) h.lower_pos.le
  suffices H : ∀ s : ℕ, ∀ k ≤ 2 * s, ∃ B, ∀ n, ∫ ω, |normalizedError x θ n ω| ^ k ∂μ ≤ B from
    H k k (by omega)
  intro s
  induction s with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    exact ⟨1, fun n => by simp⟩
  | succ s ih =>
    have h1 : ∃ B, ∀ n, ∫ ω, |normalizedError x θ n ω| ^ (2 * s + 2) ∂μ ≤ B := by
      choose! B hB using ih
      obtain ⟨A, hA⟩ := hx.exists_integral_pow_succ_le h h0 hc0 s hB
      have h2 : ∀ n, ∫ ω, |normalizedError x θ n ω| ^ (2 * s + 2) ∂μ =
          ∫ ω, normalizedError x θ n ω ^ (2 * s + 2) ∂μ := fun n =>
        integral_congr_ae (ae_of_all _ fun ω => Even.pow_abs ⟨s + 1, by ring⟩ _)
      obtain ⟨B', hB'⟩ := exists_le_of_moment_recursion
        (Z := fun n => ∫ ω, normalizedError x θ n ω ^ (2 * s + 2) ∂μ)
        (C := (2 * s + 2) * (c * K)) (A := A) (r := 2 * s + 2)
        (by push_cast; nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
        (fun n => by
          rw [← h2]
          exact integral_nonneg fun ω => by positivity) hA
      exact ⟨B', fun n => (h2 n).trans_le (hB' n)⟩
    intro k hk
    rcases Nat.lt_or_ge (2 * s) k with h2 | h2
    · rcases Nat.lt_or_ge (2 * s + 1) k with h3 | h3
      · obtain rfl : k = 2 * s + 2 := by omega
        exact h1
      · obtain rfl : k = 2 * s + 1 := by omega
        obtain ⟨B₁, hB₁⟩ := ih (2 * s) le_rfl
        obtain ⟨B₂, hB₂⟩ := h1
        refine ⟨(B₁ + B₂) / 2, fun n => ?_⟩
        have hm := hx.memLp_normalizedError h h0 n
        have h4 := integral_mono (integrable_abs_pow hm (2 * s + 1))
          (((integrable_abs_pow hm (2 * s)).add
            (integrable_abs_pow hm (2 * s + 2))).div_const 2) fun ω => by
            simp only [Pi.add_apply]
            have h5 := sq_nonneg (|normalizedError x θ n ω| ^ s -
              |normalizedError x θ n ω| ^ (s + 1))
            have h6 : |normalizedError x θ n ω| ^ (2 * s) =
              (|normalizedError x θ n ω| ^ s) ^ 2 := by ring
            have h7 : |normalizedError x θ n ω| ^ (2 * s + 2) =
              (|normalizedError x θ n ω| ^ (s + 1)) ^ 2 := by ring
            have h8 : |normalizedError x θ n ω| ^ (2 * s + 1) =
              |normalizedError x θ n ω| ^ s * |normalizedError x θ n ω| ^ (s + 1) := by ring
            rw [h6, h7, h8]
            linarith
        rw [integral_div] at h4
        simp only [Pi.add_apply] at h4
        rw [integral_add (integrable_abs_pow hm (2 * s)) (integrable_abs_pow hm (2 * s + 2))] at h4
        linarith [hB₁ n, hB₂ n]
    · exact ih k h2

end RobbinsMonro

end CovarianceLoss.ChungLimit
