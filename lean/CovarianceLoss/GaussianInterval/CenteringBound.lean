import CovarianceLoss.Intervention.BlockCentering














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.Intervention CovarianceLoss.Intervention.BudgetedRecursion
open scoped ENNReal Topology

section Deterministic



theorem exp_next_prefix_le {κ ρ t u S : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ) (hu : 0 ≤ u)
    (hS : 2 * κ * (S + u) ≤ ρ * (t + 1)) :
    Real.exp (-(2 * κ * (S + u) / (t + 1))) * (1 + κ * u / t) ^ 2 ≤
      Real.exp (ρ / t) * Real.exp (-(2 * κ * S / t)) := by
  have h1 : (1 + κ * u / t) ^ 2 ≤ Real.exp (2 * (κ * u / t)) := by
    rw [two_mul, Real.exp_add, ← pow_two]
    have h2 : 0 ≤ κ * u / t := by positivity
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (κ * u / t)]) 2
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h3 : 2 * κ * (S + u) / t - 2 * κ * (S + u) / (t + 1) =
      2 * κ * (S + u) / (t * (t + 1)) := by
    field_simp
    ring
  have h4 : 2 * κ * (S + u) / (t * (t + 1)) ≤ ρ / t := by
    rw [div_le_div_iff₀ (by positivity) ht]
    nlinarith [mul_le_mul_of_nonneg_right hS ht.le]
  have h5 : 2 * κ * (S + u) / t = 2 * κ * S / t + 2 * (κ * u / t) := by ring
  linarith



theorem log_next_prefix_le {κ ρ t u S : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ) (hu : 0 ≤ u)
    (hS : 2 * κ * (S + u) ≤ ρ * (t + 1)) :
    Real.log (Real.exp (-(2 * κ * (S + u) / (t + 1))) / Real.exp (-(2 * κ * S / t)) *
        (1 + κ * u / t) ^ 2) ≤ 2 * κ * (S + u) / (t * (t + 1)) ∧
      2 * κ * (S + u) / (t * (t + 1)) ≤ ρ / t := by
  have h1 : 0 < 1 + κ * u / t := by positivity
  constructor
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_div (Real.exp_pos _).ne'
      (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos h1
    have h3 : 2 * κ * (S + u) / (t * (t + 1)) =
        2 * κ * S / t + 2 * (κ * u / t) - 2 * κ * (S + u) / (t + 1) := by
      field_simp
      ring
    rw [h3]
    push_cast
    linarith
  · rw [div_le_div_iff₀ (by positivity) ht]
    nlinarith [mul_le_mul_of_nonneg_right hS ht.le]

 
theorem exp_div_mul_sub_le {ρ t : ℝ} (ht : 0 < t) : Real.exp (ρ / t) * (t - ρ) ≤ t := by
  have h1 : Real.exp (ρ / t) * (1 - ρ / t) ≤ 1 := by
    calc Real.exp (ρ / t) * (1 - ρ / t) ≤ Real.exp (ρ / t) * Real.exp (-(ρ / t)) :=
          mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : t - ρ = t * (1 - ρ / t) := by field_simp
  rw [h2]
  nlinarith

 
theorem sub_one_mul_exp_le {ρ t : ℝ} (ht : 2 ≤ t) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    (t - 1) * Real.exp (ρ / t) ≤ t - 1 + ρ := by
  have h2 := exp_div_mul_sub_le (ρ := ρ) (by linarith : 0 < t)
  have h3 : 0 < t - ρ := by linarith
  refine le_of_mul_le_mul_right ?_ h3
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ t - 1),
    mul_nonneg h0 (by linarith : 0 ≤ 1 - ρ)]

 
theorem exp_div_mul_sq_le {ρ t : ℝ} (ht : 2 ≤ t) (h1 : ρ ≤ 1) :
    Real.exp (ρ / t) * t ^ 2 ≤ (t + 1) ^ 2 := by
  have h2 := exp_div_mul_sub_le (ρ := 1) (by linarith : 0 < t)
  have h3 : Real.exp (ρ / t) ≤ Real.exp (1 / t) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right h1 (by linarith))
  refine (mul_le_mul_of_nonneg_right h3 (sq_nonneg t)).trans ?_
  refine le_of_mul_le_mul_right ?_ (by linarith : 0 < t - 1)
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg t),
    mul_nonneg (by linarith : 0 ≤ t - 2) (by linarith : 0 ≤ t + 1)]

 
noncomputable def gapConstant (ρ t : ℝ) : ℝ :=
  max (t ^ 2 / (t - 1)) (1 / (1 - ρ))

theorem sq_le_gapConstant_mul {ρ t : ℝ} (ht : 2 ≤ t) : t ^ 2 ≤ gapConstant ρ t * (t - 1) := by
  have h1 : 0 < t - 1 := by linarith
  rw [← div_le_iff₀ h1]
  exact le_max_left _ _

theorem one_le_gapConstant_mul {ρ t : ℝ} (h1 : ρ < 1) : 1 ≤ gapConstant ρ t * (1 - ρ) := by
  rw [← div_le_iff₀ (by linarith)]
  exact le_max_right _ _

theorem gapConstant_nonneg {ρ t : ℝ} (h1 : ρ < 1) : 0 ≤ gapConstant ρ t :=
  le_max_of_le_right (div_nonneg zero_le_one (by linarith))

 
theorem sum_inv_sqrt_natCast_le {p q : ℕ} (hp : 1 ≤ p) (hq : p ≤ q) :
    ∑ i ∈ Ico p q, (√(i : ℝ))⁻¹ ≤ 2 * √((q : ℝ) - 1) := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.trans hq
    rw [sum_Ico_succ_top hq]
    have h0 : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by linarith)
    have h1 : √(q : ℝ) ^ 2 = q := Real.sq_sqrt (by linarith)
    have h2 : √((q : ℝ) - 1) ^ 2 = q - 1 := Real.sq_sqrt (by linarith)
    have h3 : 0 ≤ √((q : ℝ) - 1) := Real.sqrt_nonneg _
    have h4 : (√(q : ℝ))⁻¹ ≤ 2 * (√(q : ℝ) - √((q : ℝ) - 1)) := by
      rw [inv_le_iff_one_le_mul₀' h0]
      nlinarith [sq_nonneg (√(q : ℝ) - √((q : ℝ) - 1))]
    have h5 : ((q + 1 : ℕ) : ℝ) - 1 = q := by push_cast; ring
    rw [h5]
    linarith

end Deterministic

section Process

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℕ m₀}
  {a κ β ρ : ℝ} {m : ℕ → ℝ} {u : ℕ → Ω → ℝ} {g ζ U : ℕ → Ω → H} {N : ℕ}



theorem integral_mul_budgetWeight_succ_le (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (ha : 0 < a)
    (hκ : 0 ≤ κ) {i : ℕ} (hU : MemLp (U i) 2 μ)
    (hs : ∀ ω, 2 * κ * spent u (i + 1) ω ≤ ρ * (a + (i + 1 : ℕ))) {G : Ω → ℝ}
    (hG : StronglyMeasurable[ℱ i] G) (h0 : ∀ ω, 0 ≤ G ω) {r : ℝ} (hr : ∀ ω, G ω ≤ r) :
    ∫ ω, G ω * budgetWeight (2 * κ) a u (i + 1) ω * ‖U (i + 1) ω‖ ^ 2 ∂μ ≤
      Real.exp (ρ / (a + i)) * ∫ ω, G ω * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2 ∂μ +
        β ^ 2 * ∫ ω, G ω ∂μ := by
  have ht : 0 < a + i := by positivity
  have hw0 (j : ℕ) (ω : Ω) : 0 ≤ budgetWeight (2 * κ) a u j ω := (Real.exp_pos _).le
  have hw1 (j : ℕ) (ω : Ω) := h.budgetWeight_le_one ha (by positivity : 0 ≤ 2 * κ) j ω
  have hG0 (j : ℕ) (ω : Ω) : 0 ≤ G ω * budgetWeight (2 * κ) a u j ω := mul_nonneg (h0 ω) (hw0 j ω)
  have hG1 (j : ℕ) (ω : Ω) : G ω * budgetWeight (2 * κ) a u j ω ≤ r :=
    (mul_le_of_le_one_right (h0 ω) (hw1 j ω)).trans (hr ω)
  have hGm {j : ℕ} (hj : j ≤ i + 1) :
      StronglyMeasurable[ℱ i] fun ω => G ω * budgetWeight (2 * κ) a u j ω :=
    hG.mul (h.adapted_budgetWeight _ hj)
  have h1 := h.integral_weight_sq_succ_le ha hκ hU (hGm le_rfl) (hG0 (i + 1)) (hG1 (i + 1))
  have h2 : ∫ ω, G ω * budgetWeight (2 * κ) a u (i + 1) ω * (1 + κ * u i ω / (a + i)) ^ 2 *
      ‖U i ω‖ ^ 2 ∂μ ≤ Real.exp (ρ / (a + i)) *
        ∫ ω, G ω * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω =>
      mul_nonneg (mul_nonneg (hG0 _ ω) (sq_nonneg _)) (sq_nonneg _))
      ((integrable_weight_sq ((hGm (Nat.le_succ i)).mono (ℱ.le i)).aestronglyMeasurable (hG0 i)
        (hG1 i) hU).const_mul _) (ae_of_all _ fun ω => ?_)
    have h3 : 2 * κ * (spent u i ω + u i ω) ≤ ρ * (a + i + 1) := by
      have h4 := hs ω
      rw [spent_succ, Nat.cast_succ, ← add_assoc] at h4
      exact h4
    have h5 : budgetWeight (2 * κ) a u (i + 1) ω * (1 + κ * u i ω / (a + i)) ^ 2 ≤
        Real.exp (ρ / (a + i)) * budgetWeight (2 * κ) a u i ω := by
      rw [budgetWeight, budgetWeight, spent_succ, Nat.cast_succ, ← add_assoc]
      exact exp_next_prefix_le ht hκ (h.weight_nonneg i ω) h3
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (h0 ω))
      (sq_nonneg ‖U i ω‖)
    beta_reduce
    calc _ = G ω * (budgetWeight (2 * κ) a u (i + 1) ω * (1 + κ * u i ω / (a + i)) ^ 2) *
          ‖U i ω‖ ^ 2 := by ring
      _ ≤ _ := h6
      _ = _ := by ring
  have h7 : ∫ ω, G ω * budgetWeight (2 * κ) a u (i + 1) ω ∂μ ≤ ∫ ω, G ω ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ (hG0 (i + 1)))
      (Integrable.of_bound (hG.mono (ℱ.le i)).aestronglyMeasurable r (ae_of_all _ fun ω => ?_))
      (ae_of_all _ fun ω => mul_le_of_le_one_right (h0 ω) (hw1 (i + 1) ω))
    rw [Real.norm_of_nonneg (h0 ω)]
    exact hr ω
  linarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg β)]



theorem condExp_budgetWeight_succ_le (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (ha : 0 < a)
    (hκ : 0 ≤ κ) {i : ℕ} (hU : MemLp (U i) 2 μ)
    (hs : ∀ ω, 2 * κ * spent u (i + 1) ω ≤ ρ * (a + (i + 1 : ℕ))) :
    μ[fun ω => budgetWeight (2 * κ) a u (i + 1) ω * ‖U (i + 1) ω‖ ^ 2 | ℱ i] ≤ᵐ[μ] fun ω =>
      Real.exp (ρ / (a + i)) * (budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2) + β ^ 2 := by
  have hw0 (j : ℕ) (ω : Ω) : 0 ≤ budgetWeight (2 * κ) a u j ω := (Real.exp_pos _).le
  have hw1 (j : ℕ) (ω : Ω) := h.budgetWeight_le_one ha (by positivity : 0 ≤ 2 * κ) j ω
  have hU1 : MemLp (U (i + 1)) 2 μ := by
    rw [show U (i + 1) = fun ω => U i ω + g i ω + ζ i ω from funext (h.step i)]
    exact (h.memLp_position ha hκ hU).add (h.memLp_noise i 2)
  have hwm {j : ℕ} (hj : j ≤ i + 1) : StronglyMeasurable[ℱ i] (budgetWeight (2 * κ) a u j) :=
    h.adapted_budgetWeight _ hj
  have hi1 : Integrable (fun ω => budgetWeight (2 * κ) a u (i + 1) ω * ‖U (i + 1) ω‖ ^ 2) μ :=
    integrable_weight_sq ((hwm le_rfl).mono (ℱ.le i)).aestronglyMeasurable (hw0 _) (hw1 _) hU1
  have hi0 : Integrable (fun ω => budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2) μ :=
    integrable_weight_sq ((hwm (Nat.le_succ i)).mono (ℱ.le i)).aestronglyMeasurable (hw0 _)
      (hw1 _) hU
  have hi2 : Integrable (fun ω =>
      Real.exp (ρ / (a + i)) * (budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2) + β ^ 2) μ :=
    (hi0.const_mul _).add (integrable_const _)
  have hm2 : StronglyMeasurable[ℱ i] fun ω =>
      Real.exp (ρ / (a + i)) * (budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2) + β ^ 2 :=
    (((hwm (Nat.le_succ i)).mul ((h.adapted i).norm.pow 2)).const_mul _).add
      stronglyMeasurable_const
  refine ae_le_of_ae_le_trim (hm := ℱ.le i) (ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim (ℱ.le i) stronglyMeasurable_condExp) (hi2.trim (ℱ.le i) hm2)
      fun s hs' _ => ?_)
  rw [← setIntegral_trim (ℱ.le i) stronglyMeasurable_condExp hs',
    ← setIntegral_trim (ℱ.le i) hm2 hs', setIntegral_condExp (ℱ.le i) hi1 hs']
  have hs0 := ℱ.le i _ hs'
  have h1 := integral_mul_budgetWeight_succ_le h ha hκ hU hs (G := s.indicator fun _ => 1)
    (stronglyMeasurable_const.indicator hs') (fun ω => Set.indicator_nonneg
      (fun _ _ => zero_le_one) ω) (r := 1) (fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one)
        ω)
  have h2 (f : Ω → ℝ) : ∫ ω, s.indicator (fun _ => (1 : ℝ)) ω * f ω ∂μ = ∫ ω in s, f ω ∂μ := by
    rw [← integral_indicator hs0]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ s <;> simp [hω]
  simp only [mul_assoc] at h1
  rw [h2, h2, integral_indicator hs0] at h1
  rw [integral_add (hi0.const_mul _).integrableOn (integrable_const _).integrableOn,
    integral_const_mul]
  refine h1.trans_eq ?_
  simp [mul_comm]

 
theorem integral_budgetWeight_sq_le (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (ha : 0 < a)
    (hκ : 0 ≤ κ) (hU : ∀ i, MemLp (U i) 2 μ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hN : 2 ≤ a + N)
    (hs : ∀ i, N ≤ i → ∀ ω, 2 * κ * spent u i ω ≤ ρ * (a + i))
    (hstart : ∀ ω, ‖U N ω‖ ≤ β * (a + N)) {i : ℕ} (hi : N ≤ i) :
    ∫ ω, budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2 ∂μ ≤
      β ^ 2 * gapConstant ρ (a + N) * (a + i - 1) := by
  induction i, hi using Nat.le_induction with
  | base =>
    have h1 := integral_mono_of_nonneg (μ := μ)
      (f := fun ω => budgetWeight (2 * κ) a u N ω * ‖U N ω‖ ^ 2)
      (g := fun _ => (β * (a + N)) ^ 2)
      (ae_of_all _ fun ω => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (integrable_const _)
      (ae_of_all _ fun ω => (mul_le_of_le_one_left (sq_nonneg _)
        (h.budgetWeight_le_one ha (by positivity) N ω)).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hstart ω) 2))
    rw [integral_const, probReal_univ, one_smul] at h1
    refine h1.trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sq_le_gapConstant_mul hN) (sq_nonneg β)
  | succ i hi ih =>
    have ht : 2 ≤ a + i := hN.trans (by
      have : (N : ℝ) ≤ i := by exact_mod_cast hi
      linarith)
    have h1 := integral_mul_budgetWeight_succ_le h ha hκ (hU i) (hs (i + 1) (by omega))
      (G := fun _ => 1) stronglyMeasurable_const (fun _ => zero_le_one) (r := 1) fun _ => le_rfl
    simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one] at h1
    have h2 := sub_one_mul_exp_le ht hρ0 hρ1.le
    have h3 : 0 ≤ β ^ 2 * gapConstant ρ (a + N) :=
      mul_nonneg (sq_nonneg _) (gapConstant_nonneg hρ1)
    have h4 := mul_le_mul_of_nonneg_left ih (Real.exp_pos (ρ / (a + i))).le
    have h5 := mul_le_mul_of_nonneg_left h2 h3
    have h6 := mul_le_mul_of_nonneg_left (one_le_gapConstant_mul (t := a + N) hρ1) (sq_nonneg β)
    have h7 : a + ((i + 1 : ℕ) : ℝ) - 1 = a + i := by push_cast; ring
    rw [h7]
    nlinarith



theorem gap_potential_step (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (ha : 0 < a)
    (hκ : 0 ≤ κ) (hU : ∀ i, MemLp (U i) 2 μ) (hρ1 : ρ < 1) {i : ℕ} (ht : 2 ≤ a + i)
    (hs : ∀ ω, 2 * κ * spent u (i + 1) ω ≤ ρ * (a + (i + 1 : ℕ))) {r : ℝ}
    (hr : ∀ ω, spent u (i + 1) ω ≤ r) :
    (∫ ω, u i ω * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2 ∂μ) / (a + i) ^ 2 +
        (∫ ω, (r - spent u (i + 1) ω) * budgetWeight (2 * κ) a u (i + 1) ω *
          ‖U (i + 1) ω‖ ^ 2 ∂μ) / (a + (i + 1 : ℕ)) ^ 2 ≤
      (∫ ω, (r - spent u i ω) * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2 ∂μ) / (a + i) ^ 2 +
        (r * β ^ 2 / (a + i) - r * β ^ 2 / (a + (i + 1 : ℕ))) := by
  have hc : 0 < a + i := by linarith
  have hc1 : 0 < a + i + 1 := by linarith
  have hw0 (ω : Ω) : 0 ≤ budgetWeight (2 * κ) a u i ω := (Real.exp_pos _).le
  have hw1 (ω : Ω) := h.budgetWeight_le_one ha (by positivity : 0 ≤ 2 * κ) i ω
  have hwm : StronglyMeasurable[ℱ i] (budgetWeight (2 * κ) a u i) :=
    h.adapted_budgetWeight _ (Nat.le_succ i)
  have hGm : StronglyMeasurable[ℱ i] fun ω => r - spent u (i + 1) ω :=
    stronglyMeasurable_const.sub (h.adapted_spent le_rfl)
  have hG0 (ω : Ω) : 0 ≤ r - spent u (i + 1) ω := by linarith [hr ω]
  have hG1 (ω : Ω) : r - spent u (i + 1) ω ≤ r := by linarith [h.spent_nonneg (i + 1) ω]
  have hr0 : 0 ≤ r := by
    obtain ⟨ω⟩ := (μ.nonempty_of_neZero : Nonempty Ω)
    exact (hG0 ω).trans (hG1 ω)
  have h1 := (integral_mul_budgetWeight_succ_le h ha hκ (hU i) hs hGm hG0 hG1).trans
    (add_le_add_right (c := r * β ^ 2) ?_ _)
  swap
  · have h7 := integral_mono_of_nonneg (μ := μ) (ae_of_all _ hG0) (integrable_const r)
      (ae_of_all _ hG1)
    rw [integral_const, probReal_univ, one_smul] at h7
    linarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg β)]
  have hiG : Integrable (fun ω => (r - spent u (i + 1) ω) * budgetWeight (2 * κ) a u i ω *
      ‖U i ω‖ ^ 2) μ :=
    integrable_weight_sq ((hGm.mul hwm).mono (ℱ.le i)).aestronglyMeasurable
      (fun ω => mul_nonneg (hG0 ω) (hw0 ω)) (R := r)
      (fun ω => (mul_le_of_le_one_right (hG0 ω) (hw1 ω)).trans (hG1 ω)) (hU i)
  have hiD : Integrable (fun ω => u i ω * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2) μ :=
    integrable_weight_sq (((h.adapted_weight i).mul hwm).mono (ℱ.le i)).aestronglyMeasurable
      (fun ω => mul_nonneg (h.weight_nonneg i ω) (hw0 ω)) (R := 1)
      (fun ω => (mul_le_of_le_one_left (hw0 ω) (h.weight_le_one i ω)).trans (hw1 ω)) (hU i)
  have h2 : ∫ ω, (r - spent u i ω) * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2 ∂μ =
      ∫ ω, (r - spent u (i + 1) ω) * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2 ∂μ +
        ∫ ω, u i ω * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2 ∂μ := by
    rw [← integral_add hiG hiD]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [spent_succ]
    ring
  have hA0 : 0 ≤ ∫ ω, (r - spent u (i + 1) ω) * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2 ∂μ :=
    integral_nonneg fun ω => mul_nonneg (mul_nonneg (hG0 ω) (hw0 ω)) (sq_nonneg _)
  rw [h2]
  set A := ∫ ω, (r - spent u (i + 1) ω) * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2 ∂μ
  set D := ∫ ω, u i ω * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2 ∂μ
  set V := ∫ ω, (r - spent u (i + 1) ω) * budgetWeight (2 * κ) a u (i + 1) ω *
    ‖U (i + 1) ω‖ ^ 2 ∂μ
  have h3 : a + ((i + 1 : ℕ) : ℝ) = a + i + 1 := by push_cast; ring
  rw [h3]
  have h4 : Real.exp (ρ / (a + i)) * A / (a + i + 1) ^ 2 ≤ A / (a + i) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (exp_div_mul_sq_le ht hρ1.le) hA0]
  have h5 : V / (a + i + 1) ^ 2 ≤ Real.exp (ρ / (a + i)) * A / (a + i + 1) ^ 2 +
      r * β ^ 2 / (a + i + 1) ^ 2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have h6 : r * β ^ 2 / (a + i + 1) ^ 2 ≤ r * β ^ 2 / (a + i) - r * β ^ 2 / (a + i + 1) := by
    rw [div_sub_div _ _ hc.ne' hc1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hr0 (sq_nonneg β)) hc1.le]
  rw [add_div]
  linarith




theorem sum_integral_weight_sq_le (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (ha : 0 < a)
    (hκ : 0 ≤ κ) (hU : ∀ i, MemLp (U i) 2 μ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hN : 2 ≤ a + N)
    (hs : ∀ i, N ≤ i → ∀ ω, 2 * κ * spent u i ω ≤ ρ * (a + i))
    (hstart : ∀ ω, ‖U N ω‖ ≤ β * (a + N)) {j n : ℕ} (hj : N ≤ j) (hn : j ≤ n) {r : ℝ}
    (hr : ∀ ω, spent u n ω ≤ r) :
    ∑ i ∈ Ico j n, (∫ ω, u i ω * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2 ∂μ) / (a + i) ^ 2 ≤
      r * (β ^ 2 * (gapConstant ρ (a + N) + 1)) / (a + j) := by
  have hr0 : 0 ≤ r := by
    obtain ⟨ω⟩ := (μ.nonempty_of_neZero : Nonempty Ω)
    exact (h.spent_nonneg n ω).trans (hr ω)
  have hS {i : ℕ} (hi : i ≤ n) (ω : Ω) : spent u i ω ≤ r := (h.spent_mono hi ω).trans (hr ω)
  have ht {i : ℕ} (hi : N ≤ i) : 2 ≤ a + i := hN.trans (by
    have : (N : ℝ) ≤ i := by exact_mod_cast hi
    linarith)
  have hpot (k : ℕ) (hk : j ≤ k) (hkn : k ≤ n) :
      ∑ i ∈ Ico j k, (∫ ω, u i ω * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2 ∂μ) / (a + i) ^ 2 +
          (∫ ω, (r - spent u k ω) * budgetWeight (2 * κ) a u k ω * ‖U k ω‖ ^ 2 ∂μ) / (a + k) ^ 2 ≤
        (∫ ω, (r - spent u j ω) * budgetWeight (2 * κ) a u j ω * ‖U j ω‖ ^ 2 ∂μ) / (a + j) ^ 2 +
          (r * β ^ 2 / (a + j) - r * β ^ 2 / (a + k)) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have h1 := gap_potential_step h ha hκ hU hρ1 (ht (hj.trans hk))
        (hs (k + 1) (by omega)) (hS hkn)
      rw [sum_Ico_succ_top hk]
      linarith [ih ((Nat.le_succ k).trans hkn)]
  have h1 := hpot n hn le_rfl
  have hj0 : 0 < a + j := by linarith [ht hj]
  have hn0 : 0 < a + n := by linarith [ht (hj.trans hn)]
  have h2 : 0 ≤ (∫ ω, (r - spent u n ω) * budgetWeight (2 * κ) a u n ω * ‖U n ω‖ ^ 2 ∂μ) /
      (a + n) ^ 2 :=
    div_nonneg (integral_nonneg fun ω => mul_nonneg (mul_nonneg (by linarith [hr ω])
      (Real.exp_pos _).le) (sq_nonneg _)) (sq_nonneg _)
  have h3 : 0 ≤ r * β ^ 2 / (a + n) := by positivity
  have hD : 0 ≤ β ^ 2 * gapConstant ρ (a + N) := mul_nonneg (sq_nonneg _) (gapConstant_nonneg hρ1)
  have h4 : ∫ ω, (r - spent u j ω) * budgetWeight (2 * κ) a u j ω * ‖U j ω‖ ^ 2 ∂μ ≤
      r * (β ^ 2 * gapConstant ρ (a + N) * (a + j)) := by
    have h5 := integral_budgetWeight_sq_le h ha hκ hU hρ0 hρ1 hN hs hstart hj
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left
      (by linarith) hD)) hr0)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg (mul_nonneg
      (by linarith [hS hn ω]) (Real.exp_pos _).le) (sq_nonneg _)) ((integrable_weight_sq
        ((h.adapted_budgetWeight _ (Nat.le_succ j)).mono (ℱ.le j)).aestronglyMeasurable
          (fun ω => (Real.exp_pos _).le) (h.budgetWeight_le_one ha (by positivity) j)
            (hU j)).const_mul r) (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [h.spent_nonneg j ω])
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have h6 : (∫ ω, (r - spent u j ω) * budgetWeight (2 * κ) a u j ω * ‖U j ω‖ ^ 2 ∂μ) /
      (a + j) ^ 2 ≤ r * (β ^ 2 * gapConstant ρ (a + N)) / (a + j) := by
    rw [div_le_div_iff₀ (by positivity) hj0]
    nlinarith [mul_le_mul_of_nonneg_right h4 hj0.le]
  have h7 : r * (β ^ 2 * (gapConstant ρ (a + N) + 1)) / (a + j) =
      r * (β ^ 2 * gapConstant ρ (a + N)) / (a + j) + r * β ^ 2 / (a + j) := by ring
  rw [h7]
  linarith

omit [IsProbabilityMeasure μ] [CompleteSpace H] in
 
theorem one_le_exp_mul_budgetWeight (ha : 0 < a) {i : ℕ} {ω : Ω}
    (hs : 2 * κ * spent u i ω ≤ ρ * (a + i)) :
    1 ≤ Real.exp ρ * budgetWeight (2 * κ) a u i ω := by
  have ht : 0 < a + (i : ℝ) := by positivity
  rw [budgetWeight, ← Real.exp_add, Real.one_le_exp_iff]
  have h1 : 2 * κ * spent u i ω / (a + i) ≤ ρ := by rwa [div_le_iff₀ ht]
  linarith

 
theorem lpNorm_norm_div_le (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (ha : 0 < a)
    (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hU : ∀ i, MemLp (U i) 2 μ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hN : 2 ≤ a + N) (hs : ∀ i, N ≤ i → ∀ ω, 2 * κ * spent u i ω ≤ ρ * (a + i))
    (hstart : ∀ ω, ‖U N ω‖ ≤ β * (a + N)) {i : ℕ} (hi : N ≤ i) (hi1 : 1 ≤ i) :
    lpNorm (fun ω => ‖U i ω‖ / (a + i)) 2 μ ≤
      β * √(Real.exp ρ * gapConstant ρ (a + N)) * (√(i : ℝ))⁻¹ := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi1
  have ht : 0 < a + (i : ℝ) := by positivity
  have hD := gapConstant_nonneg (t := a + N) hρ1
  have hw : Integrable (fun ω => budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2) μ :=
    integrable_weight_sq
      ((h.adapted_budgetWeight _ (Nat.le_succ i)).mono (ℱ.le i)).aestronglyMeasurable
      (fun ω => (Real.exp_pos _).le) (h.budgetWeight_le_one ha (by positivity) i) (hU i)
  have h1 : ∫ ω, ‖U i ω‖ ^ 2 ∂μ ≤
      Real.exp ρ * (β ^ 2 * gapConstant ρ (a + N) * (a + i)) := by
    have h2 := integral_budgetWeight_sq_le h ha hκ hU hρ0 hρ1 hN hs hstart hi
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
      (by linarith) (mul_nonneg (sq_nonneg β) hD))) (Real.exp_pos ρ).le)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (hw.const_mul _)
      (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_exp_mul_budgetWeight ha (hs i hi ω))
  have hm : MemLp (fun ω => ‖U i ω‖ / (a + i)) 2 μ := by
    simp_rw [div_eq_mul_inv]
    exact (hU i).norm.mul_const _
  have h3 : ∫ ω, ‖‖U i ω‖ / (a + i)‖ ^ 2 ∂μ ≤
      (β * √(Real.exp ρ * gapConstant ρ (a + N)) * (√(i : ℝ))⁻¹) ^ 2 := by
    have h4 (ω : Ω) : ‖‖U i ω‖ / (a + i)‖ ^ 2 = ‖U i ω‖ ^ 2 / (a + i) ^ 2 := by
      rw [norm_div, norm_norm, Real.norm_of_nonneg ht.le, div_pow]
    simp only [h4]
    rw [integral_div, mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt (mul_nonneg (Real.exp_pos ρ).le hD), Real.sq_sqrt hi0.le,
      div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    have h5 : a + i ≤ (i : ℝ)⁻¹ * (a + i) ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ hi0]
      nlinarith
    calc Real.exp ρ * (β ^ 2 * gapConstant ρ (a + N) * (a + i)) =
          β ^ 2 * (Real.exp ρ * gapConstant ρ (a + N)) * (a + i) := by ring
      _ ≤ β ^ 2 * (Real.exp ρ * gapConstant ρ (a + N)) * ((i : ℝ)⁻¹ * (a + i) ^ 2) :=
          mul_le_mul_of_nonneg_left h5
            (mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos ρ).le hD))
      _ = _ := by ring
  have h6 := lpNorm_natCast_le (k := 2) hm.aestronglyMeasurable two_ne_zero (by positivity) h3
  exact_mod_cast h6



theorem lpNorm_sum_late_le (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (ha : 0 < a)
    (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hU : ∀ i, MemLp (U i) 2 μ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hN : 2 ≤ a + N) (hs : ∀ i, N ≤ i → ∀ ω, 2 * κ * spent u i ω ≤ ρ * (a + i))
    (hstart : ∀ ω, ‖U N ω‖ ≤ β * (a + N)) {j n : ℕ} (hj : N ≤ j) (hn : j ≤ n) {r : ℝ}
    (hr : ∀ ω, spent u n ω ≤ r) (hrj : r ≤ a + j) :
    lpNorm (fun ω => ∑ i ∈ Ico j n, u i ω * (‖U i ω‖ / (a + i))) 2 μ ≤
      β * √(Real.exp ρ * (gapConstant ρ (a + N) + 1)) * √r := by
  have hj0 : 0 < a + (j : ℝ) := by positivity
  have hD := gapConstant_nonneg (t := a + N) hρ1
  have hr0 : 0 ≤ r := by
    obtain ⟨ω⟩ := (μ.nonempty_of_neZero : Nonempty Ω)
    exact (h.spent_nonneg n ω).trans (hr ω)
  have hi (i : ℕ) : Integrable (fun ω => u i ω * ‖U i ω‖ ^ 2) μ :=
    integrable_weight_sq ((h.adapted_weight i).mono (ℱ.le i)).aestronglyMeasurable
      (h.weight_nonneg i) (h.weight_le_one i) (hU i)
  have hw0 (i : ℕ) (ω : Ω) : 0 ≤ budgetWeight (2 * κ) a u i ω := (Real.exp_pos _).le
  have hw1 (i : ℕ) (ω : Ω) := h.budgetWeight_le_one ha (by positivity : 0 ≤ 2 * κ) i ω
  have hiD (i : ℕ) :
      Integrable (fun ω => u i ω * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2) μ :=
    integrable_weight_sq (((h.adapted_weight i).mul
      (h.adapted_budgetWeight _ (Nat.le_succ i))).mono (ℱ.le i)).aestronglyMeasurable
      (fun ω => mul_nonneg (h.weight_nonneg i ω) (hw0 i ω)) (R := 1)
      (fun ω => (mul_le_of_le_one_left (hw0 i ω) (h.weight_le_one i ω)).trans (hw1 i ω)) (hU i)
  have h1 (ω : Ω) : (∑ i ∈ Ico j n, u i ω * (‖U i ω‖ / (a + i))) ^ 2 ≤
      r * ∑ i ∈ Ico j n, u i ω * ‖U i ω‖ ^ 2 / (a + i) ^ 2 := by
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (Ico j n) (f := fun i => u i ω)
      (g := fun i => u i ω * ‖U i ω‖ ^ 2 / (a + i) ^ 2) (fun i _ => h.weight_nonneg i ω)
      (fun i _ => div_nonneg (mul_nonneg (h.weight_nonneg i ω) (sq_nonneg _)) (sq_nonneg _))
      (fun i _ => le_of_eq (by rw [mul_pow, div_pow]; ring))).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (h.weight_nonneg i ω) (sq_nonneg _)) (sq_nonneg _))
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun k _ _ =>
      h.weight_nonneg k ω) (hr ω)
    exact mem_range.mpr (mem_Ico.mp hi).2
  have h2 (i : ℕ) (hi' : i ∈ Ico j n) : (∫ ω, u i ω * ‖U i ω‖ ^ 2 ∂μ) / (a + i) ^ 2 ≤
      Real.exp ρ *
        ((∫ ω, u i ω * budgetWeight (2 * κ) a u i ω * ‖U i ω‖ ^ 2 ∂μ) / (a + i) ^ 2) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω =>
      mul_nonneg (h.weight_nonneg i ω) (sq_nonneg _)) ((hiD i).const_mul _)
      (ae_of_all _ fun ω => ?_)
    have h3 := one_le_exp_mul_budgetWeight ha (hs i (hj.trans (mem_Ico.mp hi').1) ω)
    beta_reduce
    calc u i ω * ‖U i ω‖ ^ 2 ≤
          Real.exp ρ * budgetWeight (2 * κ) a u i ω * (u i ω * ‖U i ω‖ ^ 2) :=
            le_mul_of_one_le_left (mul_nonneg (h.weight_nonneg i ω) (sq_nonneg _)) h3
      _ = _ := by ring
  have h5 := sum_integral_weight_sq_le h ha hκ hU hρ0 hρ1 hN hs hstart hj hn hr
  have h6 : ∫ ω, ‖∑ i ∈ Ico j n, u i ω * (‖U i ω‖ / (a + i))‖ ^ 2 ∂μ ≤
      (β * √(Real.exp ρ * (gapConstant ρ (a + N) + 1)) * √r) ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
      ((integrable_finsetSum _ fun i _ => (hi i).div_const _).const_mul r)
        (ae_of_all _ h1)).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hi i).div_const _]
    simp_rw [integral_div]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hr0]
    have h7 := (sum_le_sum h2).trans ((mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left h5 (Real.exp_pos ρ).le))
    have h8 : r * (β ^ 2 * (gapConstant ρ (a + N) + 1)) / (a + j) ≤
        β ^ 2 * (gapConstant ρ (a + N) + 1) := by
      rw [div_le_iff₀ hj0, mul_comm r]
      exact mul_le_mul_of_nonneg_left hrj (by positivity)
    refine (mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_left h8
      (Real.exp_pos ρ).le)) hr0).trans_eq ?_
    ring
  have hm : MemLp (fun ω => ∑ i ∈ Ico j n, u i ω * (‖U i ω‖ / (a + i))) 2 μ :=
    memLp_finsetSum _ fun i _ => h.memLp_overlap (hU i)
  have h9 := lpNorm_natCast_le (k := 2) hm.aestronglyMeasurable two_ne_zero (by positivity) h6
  exact_mod_cast h9



theorem lpNorm_sum_overlap_le (h : BudgetedRecursion μ ℱ a κ β m u g ζ U) (ha : 0 < a)
    (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hU : ∀ i, MemLp (U i) 2 μ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hN1 : 1 ≤ N) (hN : 2 ≤ a + N)
    (hs : ∀ i, N ≤ i → ∀ ω, 2 * κ * spent u i ω ≤ ρ * (a + i))
    (hb : ∀ i ≤ N, ∀ ω, ‖U i ω‖ ≤ β * (a + i)) {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : ∀ ω, spent u n ω ≤ r) :
    lpNorm (fun ω => ∑ i ∈ range n, u i ω * (‖U i ω‖ / (a + i))) 2 μ ≤
      β * (√(N : ℝ) + 2 * √(Real.exp ρ * gapConstant ρ (a + N)) +
        √(Real.exp ρ * (gapConstant ρ (a + N) + 1))) * √r := by
  have hr0 : 0 ≤ r := by
    obtain ⟨ω⟩ := (μ.nonempty_of_neZero : Nonempty Ω)
    exact (h.spent_nonneg n ω).trans (hr ω)
  set j := max N ⌈r⌉₊ with hj
  set p := min n N with hp
  set q := min n j with hq
  have hpq : p ≤ q := min_le_min_left n (le_max_left _ _)
  have hqn : q ≤ n := min_le_left _ _
  have hp1 : 1 ≤ p := le_min hn hN1
  have hm (s : Finset ℕ) : MemLp (fun ω => ∑ i ∈ s, u i ω * (‖U i ω‖ / (a + i))) 2 μ :=
    memLp_finsetSum _ fun i _ => h.memLp_overlap (hU i)
  have hsplit : (fun ω => ∑ i ∈ range n, u i ω * (‖U i ω‖ / (a + i))) =
      (fun ω => ∑ i ∈ range p, u i ω * (‖U i ω‖ / (a + i))) +
        ((fun ω => ∑ i ∈ Ico p q, u i ω * (‖U i ω‖ / (a + i))) +
          fun ω => ∑ i ∈ Ico q n, u i ω * (‖U i ω‖ / (a + i))) := by
    funext ω
    simp only [Pi.add_apply]
    rw [sum_Ico_consecutive _ hpq hqn, sum_range_add_sum_Ico _ (hpq.trans hqn)]
  have hearly : lpNorm (fun ω => ∑ i ∈ range p, u i ω * (‖U i ω‖ / (a + i))) 2 μ ≤
      β * √(N : ℝ) * √r := by
    have h1 (ω : Ω) : ‖∑ i ∈ range p, u i ω * (‖U i ω‖ / (a + i))‖ ≤ β * √(N : ℝ) * √r := by
      have h2 (i : ℕ) : 0 ≤ u i ω * (‖U i ω‖ / (a + i)) :=
        mul_nonneg (h.weight_nonneg i ω) (div_nonneg (norm_nonneg _) (by positivity))
      rw [Real.norm_of_nonneg (sum_nonneg fun i _ => h2 i)]
      have h3 : ∑ i ∈ range p, u i ω * (‖U i ω‖ / (a + i)) ≤ spent u p ω * β := by
        rw [spent, sum_mul]
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h.weight_nonneg i ω)
        rw [div_le_iff₀ (by positivity)]
        exact hb i ((mem_range.mp hi).le.trans (min_le_right _ _)) ω
      have h4 : spent u p ω ≤ r := (h.spent_mono (min_le_left _ _) ω).trans (hr ω)
      have h5 : spent u p ω ≤ N := by
        refine (sum_le_sum fun i _ => h.weight_le_one i ω).trans ?_
        rw [sum_const, card_range, nsmul_eq_mul, mul_one]
        exact_mod_cast min_le_right n N
      have h6 : spent u p ω ≤ √(N : ℝ) * √r := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
        refine Real.le_sqrt_of_sq_le ?_
        rw [pow_two]
        exact mul_le_mul h5 h4 (h.spent_nonneg p ω) (Nat.cast_nonneg N)
      calc _ ≤ spent u p ω * β := h3
        _ ≤ √(N : ℝ) * √r * β := mul_le_mul_of_nonneg_right h6 hβ
        _ = _ := by ring
    refine (lpNorm_mono_real (memLp_const (β * √(N : ℝ) * √r)) h1).trans_eq ?_
    rw [lpNorm_const two_ne_zero (IsProbabilityMeasure.ne_zero _), probReal_univ, Real.one_rpow,
      mul_one, Real.norm_of_nonneg (by positivity)]
  have hmid : lpNorm (fun ω => ∑ i ∈ Ico p q, u i ω * (‖U i ω‖ / (a + i))) 2 μ ≤
      β * (2 * √(Real.exp ρ * gapConstant ρ (a + N))) * √r := by
    rcases hpq.eq_or_lt with hpq' | hpq'
    · rw [hpq']
      simp only [Ico_self, sum_empty, lpNorm_fun_zero]
      positivity
    have hNn : N < n := by omega
    have hqr : (q : ℝ) - 1 ≤ r := by
      have h1 : q ≤ ⌈r⌉₊ := by omega
      have h2 : (q : ℝ) ≤ ⌈r⌉₊ := by exact_mod_cast h1
      linarith [Nat.ceil_lt_add_one hr0]
    have h1 (i : ℕ) (hi : i ∈ Ico p q) : lpNorm (fun ω => u i ω * (‖U i ω‖ / (a + i))) 2 μ ≤
        β * √(Real.exp ρ * gapConstant ρ (a + N)) * (√(i : ℝ))⁻¹ := by
      have hi1 := mem_Ico.mp hi
      refine le_trans ?_ (lpNorm_norm_div_le h ha hκ hβ hU hρ0 hρ1 hN hs (hb N le_rfl)
        (by omega : N ≤ i) (hp1.trans hi1.1))
      refine lpNorm_mono_real ?_ fun ω => ?_
      · simp_rw [div_eq_mul_inv]
        exact (hU i).norm.mul_const _
      · have h2 : 0 ≤ ‖U i ω‖ / (a + i) := div_nonneg (norm_nonneg _) (by positivity)
        rw [Real.norm_of_nonneg (mul_nonneg (h.weight_nonneg i ω) h2)]
        exact mul_le_of_le_one_left h2 (h.weight_le_one i ω)
    have h3 : (fun ω => ∑ i ∈ Ico p q, u i ω * (‖U i ω‖ / (a + i))) =
        ∑ i ∈ Ico p q, fun ω => u i ω * (‖U i ω‖ / (a + i)) := by
      funext ω
      rw [Finset.sum_apply]
    rw [h3]
    refine (lpNorm_sum_le (fun i _ => h.memLp_overlap (hU i)) (by norm_num)).trans ?_
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    have h4 := (sum_inv_sqrt_natCast_le hp1 hpq).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqr) (by norm_num : (0 : ℝ) ≤ 2))
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    ring
  have hlate : lpNorm (fun ω => ∑ i ∈ Ico q n, u i ω * (‖U i ω‖ / (a + i))) 2 μ ≤
      β * √(Real.exp ρ * (gapConstant ρ (a + N) + 1)) * √r := by
    rcases hqn.eq_or_lt with hqn' | hqn'
    · rw [hqn']
      simp only [Ico_self, sum_empty, lpNorm_fun_zero]
      positivity
    have hqj : q = j := by omega
    rw [hqj]
    refine lpNorm_sum_late_le h ha hκ hβ hU hρ0 hρ1 hN hs (hb N le_rfl) (le_max_left _ _)
      (by omega) hr ?_
    have h1 : (⌈r⌉₊ : ℝ) ≤ j := by exact_mod_cast le_max_right N ⌈r⌉₊
    linarith [Nat.le_ceil r]
  rw [hsplit]
  refine (lpNorm_add_le (hm _) (by norm_num)).trans ((add_le_add hearly
    ((lpNorm_add_le (hm _) (by norm_num)).trans (add_le_add hmid hlate))).trans_eq ?_)
  ring

end Process

section Rule

universe u v w

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} {M : Mixture R} {H₀ : Type v} [NormedAddCommGroup H₀]
  [InnerProductSpace ℝ H₀] [CompleteSpace H₀] {H : Type w} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {Ψ : E → H₀} {B L ρ : ℝ} {m : ℕ → ℝ} {N : ℕ}

 
noncomputable def gapFactor (ρ a : ℝ) (N : ℕ) : ℝ :=
  √(N : ℝ) + 2 * √(Real.exp ρ * gapConstant ρ (a + N)) +
    √(Real.exp ρ * (gapConstant ρ (a + N) + 1))

theorem gapFactor_nonneg (ρ a : ℝ) (N : ℕ) : 0 ≤ gapFactor ρ a N := by
  rw [gapFactor]
  positivity








theorem lpNorm_centering_le_gap (P : Measure E) [IsProbabilityMeasure P] (ha : 0 < a)
    (hm : M.WithinBudget m) (S : M.BoundedOperators Ψ L) (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hN1 : 1 ≤ N) (hN : 2 ≤ a + N)
    (hs : ∀ i, N ≤ i → ∀ x : Fin i → E, 2 * (1 + L) * M.used i x ≤ ρ * (a + i)) (c₀ : H)
    (T : H₀ →L[ℝ] H) {n : ℕ} (hn : 1 ≤ n) :
    lpNorm (fun ω => √n • (∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω))) 2
        (Measure.infinitePi fun _ : ℕ => P) ≤
      2 * B * ‖T‖ * √n / (a + n) * (a + (1 + (1 + L) * (√(N : ℝ) +
        2 * √(Real.exp ρ * gapConstant ρ (a + N)) +
          √(Real.exp ρ * (gapConstant ρ (a + N) + 1)))) * √(min (m n) n)) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (S.norm_op_le 0 Fin.elim0)
  have hB0 : 0 ≤ B := by
    obtain ⟨y⟩ := (inferInstance : Nonempty E)
    exact (norm_nonneg _).trans (hB y)
  have ht : 0 < a + (n : ℝ) := by positivity
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  have hm' : M.WithinBudget fun k => min (m k) k := fun k x => le_min (hm k x) (M.used_le k x)
  have h := Mixture.budgetedRecursion P ha hm' S hΨ hB
  have hb := Mixture.norm_scaledError_le (R := R) (Ψ := Ψ) P ha.le hB
  have hU (i : ℕ) : MemLp (Mixture.scaledError R Ψ P i) 2 μ :=
    MemLp.of_bound (h.aestronglyMeasurable i) _ (ae_of_all _ (hb i))
  have hsp (i : ℕ) (ω : ℕ → E) : spent (fun n ω => M.weight n (samplePrefix n ω)) i ω =
      M.used i (samplePrefix i ω) := (M.used_samplePrefix i ω).symm
  set r := min (m n) (n : ℝ) with hr
  set W : (ℕ → E) → ℝ := fun ω => ∑ i ∈ range n,
    M.weight i (samplePrefix i ω) * (‖Mixture.scaledError R Ψ P i ω‖ / (a + i)) with hW
  have hover : lpNorm W 2 μ ≤ 2 * B * (√(N : ℝ) + 2 * √(Real.exp ρ * gapConstant ρ (a + N)) +
      √(Real.exp ρ * (gapConstant ρ (a + N) + 1))) * √r :=
    lpNorm_sum_overlap_le h ha (by linarith) (by positivity) hU hρ0 hρ1 hN1 hN
      (fun i hi ω => by
        rw [hsp]
        exact hs i hi _) (fun i _ ω => hb i ω) hn (fun ω => by
        rw [hsp]
        exact hm' n _)
  have hcent := lpNorm_centredSum_le P hm' hΨ hB hB0 n
  have hmart := boundedMartingale_centredSum (P := P) (R.stronglyMeasurable_displacement hΨ)
    (R.norm_displacement_le hB)
  have hWm : MemLp W 2 μ := memLp_finsetSum _ fun i _ => h.memLp_overlap (hU i)
  have hCm : MemLp (fun ω => ‖centredSum P (R.displacement Ψ) n ω‖) 2 μ := (hmart.memLp n 2).norm
  set V : (ℕ → E) → ℝ := (fun _ => a * (2 * B)) + (((1 + L) • W) +
    fun ω => ‖centredSum P (R.displacement Ψ) n ω‖) with hV
  have hpoint (ω : ℕ → E) : ‖√n • (∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω))‖ ≤
      ((‖T‖ * (√n / (a + n))) • V) ω := by
    rw [centering_affine c₀ T hΨ hB _ hn]
    refine (T.le_opNorm _).trans ?_
    have h1 : (a + n) * ‖∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Ψ n (samplePrefix n ω)‖ ≤ V ω := by
      have h2 := R.telescoped_centering ha.le hΨ hB n ω
      have h3 : ∑ i ∈ range n, R.displacement Ψ i (samplePrefix i ω) (ω i) =
          ∑ i ∈ range n, nextMean P (R.displacement Ψ) i (samplePrefix i ω) +
            centredSum P (R.displacement Ψ) n ω := by
        simp only [centredSum, sum_sub_distrib]
        abel
      have h4 : ‖a • (∫ y, Ψ y ∂(R.opinion 0 (samplePrefix 0 ω)) -
          empiricalMean Ψ n (samplePrefix n ω))‖ ≤ a * (2 * B) := by
        rw [norm_smul, Real.norm_of_nonneg ha.le]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) ha.le
        have h5 := norm_integral_le_of_norm_le_const (μ := R.opinion 0 (samplePrefix 0 ω))
          (ae_of_all _ hB)
        rw [probReal_univ, mul_one] at h5
        linarith [Intervention.norm_empiricalMean_le hB hn (samplePrefix n ω)]
      have h6 := norm_sum_nextMean_displacement_le P S hΨ hB n ω
      have h7 : ∑ i ∈ range n, M.weight i (samplePrefix i ω) * ‖meanError R Ψ P i ω‖ = W ω := by
        refine sum_congr rfl fun i _ => ?_
        have h8 : a + (i : ℝ) ≠ 0 := by positivity
        rw [norm_scaledError_eq R P ha.le, mul_div_cancel_left₀ _ h8]
      rw [h7] at h6
      rw [← Real.norm_of_nonneg ht.le, ← norm_smul, h2, h3]
      refine (norm_add_le _ _).trans (add_le_add h4 ((norm_add_le _ _).trans ?_))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.smul_apply, smul_eq_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg T)
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    calc _ = √(n : ℝ) * ((a + n) * ‖∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) -
          empiricalMean Ψ n (samplePrefix n ω)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have hcst : MemLp (fun _ : ℕ → E => a * (2 * B)) 2 μ := memLp_const _
  have hsum : MemLp (((1 + L) • W) + fun ω => ‖centredSum P (R.displacement Ψ) n ω‖) 2 μ :=
    (hWm.const_smul _).add hCm
  refine (lpNorm_mono_real ((hcst.add hsum).const_smul _) hpoint).trans ?_
  rw [lpNorm_const_smul, Real.nnNorm_of_nonneg (by positivity), NNReal.coe_mk]
  have h1 : lpNorm V 2 μ ≤ a * (2 * B) + ((1 + L) * (2 * B * (√(N : ℝ) +
      2 * √(Real.exp ρ * gapConstant ρ (a + N)) +
        √(Real.exp ρ * (gapConstant ρ (a + N) + 1))) * √r) + 2 * B * √r) := by
    refine (lpNorm_add_le (p := 2) hcst (by norm_num)).trans (add_le_add ?_ ?_)
    · rw [lpNorm_const two_ne_zero (IsProbabilityMeasure.ne_zero _), probReal_univ, Real.one_rpow,
        mul_one, Real.norm_of_nonneg (by positivity)]
    · refine (lpNorm_add_le (hWm.const_smul _) (by norm_num)).trans (add_le_add ?_ ?_)
      · rw [lpNorm_const_smul, Real.nnNorm_of_nonneg (by linarith), NNReal.coe_mk]
        exact mul_le_mul_of_nonneg_left hover (by linarith)
      · rwa [lpNorm_norm (hmart.memLp n 2).aestronglyMeasurable]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  ring




theorem lpNorm_centering_le_const (P : Measure E) [IsProbabilityMeasure P] (ha : 0 < a)
    (hm : M.WithinBudget m) (S : M.BoundedOperators Ψ L) (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hN1 : 1 ≤ N) (hN : 2 ≤ a + N)
    (hs : ∀ i, N ≤ i → ∀ x : Fin i → E, 2 * (1 + L) * M.used i x ≤ ρ * (a + i)) (c₀ : H)
    (T : H₀ →L[ℝ] H) {n : ℕ} (hn : 1 ≤ n) :
    lpNorm (fun ω => √n • (∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω))) 2
        (Measure.infinitePi fun _ : ℕ => P) ≤
      2 * B * ‖T‖ * (a + (1 + (1 + L) * gapFactor ρ a N)) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (S.norm_op_le 0 Fin.elim0)
  have hB0 : 0 ≤ B := by
    obtain ⟨y⟩ := (inferInstance : Nonempty E)
    exact (norm_nonneg _).trans (hB y)
  have hG := gapFactor_nonneg ρ a N
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < a + (n : ℝ) := by positivity
  refine (lpNorm_centering_le_gap P ha hm S hΨ hB hρ0 hρ1 hN1 hN hs c₀ T hn).trans ?_
  have h0 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (by positivity)
  have h1 : √(n : ℝ) / (a + n) ≤ 1 := by
    rw [div_le_one ht]
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.one_le_sqrt.2 hn1]
  have h2 : √(n : ℝ) / (a + n) * √(min (m n) n) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one ht]
    have h3 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right (m n) (n : ℝ)))
      (Real.sqrt_nonneg (n : ℝ))
    linarith
  have h4 : 0 ≤ 1 + (1 + L) * gapFactor ρ a N := by positivity
  rw [← gapFactor]
  calc _ = 2 * B * ‖T‖ * (√(n : ℝ) / (a + n) * a +
        (1 + (1 + L) * gapFactor ρ a N) * (√(n : ℝ) / (a + n) * √(min (m n) n))) := by ring
    _ ≤ 2 * B * ‖T‖ * (1 * a + (1 + (1 + L) * gapFactor ρ a N) * 1) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_right h1 ha.le
        · exact mul_le_mul_of_nonneg_left h2 h4
    _ = _ := by ring

 
theorem gapFactor_mem_Icc (ha : 0 ≤ a) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hN : 2 ≤ a + N) :
    gapFactor ρ a N ∈ Set.Icc (√(a + N) + (√(1 - ρ))⁻¹) (9 * (√(a + N) + (√(1 - ρ))⁻¹)) := by
  have hr : 0 < 1 - ρ := by linarith
  set t := a + (N : ℝ) with ht
  set c := (√(1 - ρ))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c ^ 2 = 1 / (1 - ρ) := by rw [hc, inv_pow, Real.sq_sqrt hr.le, one_div]
  have hs0 : 0 ≤ √t := Real.sqrt_nonneg _
  have hs2 : √t ^ 2 = t := Real.sq_sqrt (by linarith)
  have hD1 : t ≤ gapConstant ρ t := by
    refine le_trans ?_ (le_max_left _ _)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hD2 : c ^ 2 ≤ gapConstant ρ t := hc2.trans_le (le_max_right _ _)
  have hD3 : gapConstant ρ t ≤ 2 * t + c ^ 2 := by
    refine max_le ?_ ?_
    · rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg c) (by linarith : 0 ≤ t - 1)]
    · rw [← hc2]
      linarith
  have hD0 : 0 ≤ gapConstant ρ t := gapConstant_nonneg hρ1
  have he1 : 1 ≤ Real.exp ρ := Real.one_le_exp hρ0
  have he3 : Real.exp ρ ≤ 3 :=
    (Real.exp_le_exp.2 hρ1.le).trans Real.exp_one_lt_three.le
  have hx (y : ℝ) (hy : 0 ≤ y) : y ≤ Real.exp ρ * y ∧ Real.exp ρ * y ≤ 3 * y :=
    ⟨le_mul_of_one_le_left hy he1, mul_le_mul_of_nonneg_right he3 hy⟩
  constructor
  · have h1 : √t ≤ √(Real.exp ρ * gapConstant ρ t) :=
      Real.sqrt_le_sqrt (hD1.trans (hx _ hD0).1)
    have h2 : c ≤ √(Real.exp ρ * gapConstant ρ t) :=
      Real.le_sqrt_of_sq_le (hD2.trans (hx _ hD0).1)
    rw [gapFactor]
    linarith [Real.sqrt_nonneg (N : ℝ), Real.sqrt_nonneg (Real.exp ρ * (gapConstant ρ t + 1))]
  · have h1 : √(N : ℝ) ≤ √t := Real.sqrt_le_sqrt (by linarith)
    have h2 : √(Real.exp ρ * gapConstant ρ t) ≤ 5 / 2 * √t + 7 / 4 * c := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [(hx _ hD0).2, mul_nonneg hs0 hc0.le]
    have h3 : √(Real.exp ρ * (gapConstant ρ t + 1)) ≤ 11 / 4 * √t + 7 / 4 * c := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [(hx _ (by linarith : 0 ≤ gapConstant ρ t + 1)).2, mul_nonneg hs0 hc0.le]
    rw [gapFactor]
    linarith

omit [StandardBorelSpace E] in


theorem slope_of_linear_budget (ha : 0 < a) (hm : M.WithinBudget m) (hL : 0 ≤ L) {lam : ℝ}
    (hlin : ∀ i, m i ≤ lam * i) :
    0 ≤ 2 * (1 + L) * lam ∧ 1 ≤ max 1 ⌈2 - a⌉₊ ∧ 2 ≤ a + (max 1 ⌈2 - a⌉₊ : ℕ) ∧
      ∀ i, max 1 ⌈2 - a⌉₊ ≤ i → ∀ x : Fin i → E,
        2 * (1 + L) * M.used i x ≤ 2 * (1 + L) * lam * (a + i) := by
  have h0 : 0 ≤ lam := by
    have h1 := (hm.nonneg 1).trans (hlin 1)
    simpa using h1
  refine ⟨by positivity, le_max_left _ _, ?_, fun i _ x => ?_⟩
  · have h1 : ((⌈2 - a⌉₊ : ℕ) : ℝ) ≤ (max 1 ⌈2 - a⌉₊ : ℕ) := by exact_mod_cast le_max_right _ _
    linarith [Nat.le_ceil (2 - a)]
  · rw [mul_assoc (2 * (1 + L))]
    refine mul_le_mul_of_nonneg_left (((hm i x).trans (hlin i)).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) h0

omit [StandardBorelSpace E] [Nonempty E] in


theorem exists_slope_of_sublinear_budget (ha : 0 < a) (hm : M.WithinBudget m) (hL : 0 ≤ L)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hρ0 : 0 < ρ) :
    ∃ N : ℕ, 1 ≤ N ∧ 2 ≤ a + N ∧ ∀ i, N ≤ i → ∀ x : Fin i → E,
      2 * (1 + L) * M.used i x ≤ ρ * (a + i) := by
  have h1 := hmn.const_mul (2 * (1 + L))
  rw [mul_zero] at h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_le_const hρ0)
  refine ⟨max 2 N, (by omega), ?_, fun i hi x => ?_⟩
  · have h2 : (2 : ℝ) ≤ (max 2 N : ℕ) := by exact_mod_cast le_max_left 2 N
    linarith
  · have h3 := hN i ((le_max_right _ _).trans hi)
    have h4 : (0 : ℝ) < i := by
      have : 0 < i := by omega
      exact_mod_cast this
    rw [← mul_div_assoc, div_le_iff₀ h4] at h3
    have h5 := mul_le_mul_of_nonneg_left (hm i x) (by positivity : 0 ≤ 2 * (1 + L))
    nlinarith [mul_pos hρ0 ha]



theorem tendsto_lpNorm_centering (P : Measure E) [IsProbabilityMeasure P] (ha : 0 < a)
    (hm : M.WithinBudget m) (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0))
    (S : M.BoundedOperators Ψ L) (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (c₀ : H)
    (T : H₀ →L[ℝ] H) :
    Tendsto (fun n : ℕ => lpNorm (fun ω =>
      √n • (∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω))) 2
          (Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (S.norm_op_le 0 Fin.elim0)
  have hB0 : 0 ≤ B := by
    obtain ⟨y⟩ := (inferInstance : Nonempty E)
    exact (norm_nonneg _).trans (hB y)
  obtain ⟨N, hN1, hN, hs⟩ :=
    exists_slope_of_sublinear_budget ha hm hL hmn (by norm_num : (0 : ℝ) < 1 / 2)
  set C := 1 + (1 + L) * gapFactor (1 / 2) a N with hC
  have hC0 : 0 ≤ C := by
    have := gapFactor_nonneg (1 / 2) a N
    positivity
  have h1 := ((tendsto_rate hmn).const_mul (2 * B * ‖T‖ * (a + C)))
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < a + (n : ℝ) := by positivity
  have hm0 := hm.nonneg n
  refine (lpNorm_centering_le_gap P ha hm S hΨ hB (by norm_num) (by norm_num) hN1 hN hs c₀ T
    hn).trans ?_
  rw [← gapFactor, ← hC]
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have h2 : √(n : ℝ) / (a + n) ≤ (√(n : ℝ))⁻¹ := by
    rw [div_le_iff₀ ht, inv_mul_eq_div, le_div_iff₀ hs0, Real.mul_self_sqrt hn0.le]
    linarith
  have h3 : (√(n : ℝ))⁻¹ * √(min (m n) n) ≤ √(m n / n) := by
    rw [Real.sqrt_div hm0, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) (by positivity)
  have h4 : 0 ≤ √(m n / n) := Real.sqrt_nonneg _
  have h5 : 0 ≤ (√(n : ℝ))⁻¹ := by positivity
  calc _ = 2 * B * ‖T‖ * (√(n : ℝ) / (a + n) * (a + C * √(min (m n) n))) := by ring
    _ ≤ 2 * B * ‖T‖ * ((√(n : ℝ))⁻¹ * (a + C * √(min (m n) n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
    _ = 2 * B * ‖T‖ * ((√(n : ℝ))⁻¹ * a + C * ((√(n : ℝ))⁻¹ * √(min (m n) n))) := by ring
    _ ≤ 2 * B * ‖T‖ * ((a + C) * ((√(n : ℝ))⁻¹ + √(m n / n))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left h3 hC0, mul_nonneg ha.le h4, mul_nonneg hC0 h5]
    _ = _ := by ring

end Rule

end CovarianceLoss.GaussianInterval
