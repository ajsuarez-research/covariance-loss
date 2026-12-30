import CovarianceLoss.ExternalLimit.Truncation

















namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse
open scoped Topology RealInnerProductSpace

universe u

variable {E : Type u} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {P : Measure E} [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] (R : GainRecursion P H) {G : H →L[ℝ] H} {ρ : ℝ}
  {N n : ℕ}

omit [CompleteSpace H] in
theorem integrable_norm_sq_path (n : ℕ) :
    Integrable (fun ω => ‖R.path n ω‖ ^ 2) (Measure.infinitePi fun _ : ℕ => P) :=
  integrable_comp_samplePrefix fun x => ‖R.state n x‖ ^ 2

 
theorem integral_sq_path_succ_le
    (hc : ∀ x, ‖1 - ((n : ℝ) + 1)⁻¹ • R.gain n x‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹) :
    ∫ ω, ‖R.path (n + 1) ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      (1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 *
          ∫ ω, ‖R.path n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) +
        (((n : ℝ) + 1)⁻¹) ^ 2 * (R.gainBound * R.noiseBound) ^ 2 := by
  have : Nonempty E := P.nonempty_of_neZero
  have hγ0 : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  have h1 := integral_sq_add_next_le (P := P)
    (a := fun x => (1 - ((n : ℝ) + 1)⁻¹ • R.gain n x) (R.state n x))
    (b := fun x y => ((n : ℝ) + 1)⁻¹ • R.gain n x (R.noise y))
    (β := ((n : ℝ) + 1)⁻¹ * (R.gainBound * R.noiseBound))
    (fun x => by
      rw [integral_smul, (R.gain n x).integral_comp_comm Integrable.of_finite, R.integral_noise,
        map_zero, smul_zero])
    (fun x y => by
      rw [norm_smul, Real.norm_of_nonneg hγ0]
      exact mul_le_mul_of_nonneg_left (((R.gain n x).le_opNorm _).trans
        (mul_le_mul (R.norm_gain_le n x) (R.norm_noise_le y) (norm_nonneg _)
          R.gainBound_nonneg)) hγ0)
  have h2 : ∀ ω, R.path (n + 1) ω =
      (1 - ((n : ℝ) + 1)⁻¹ • R.gain n (samplePrefix n ω)) (R.state n (samplePrefix n ω)) +
        ((n : ℝ) + 1)⁻¹ • R.gain n (samplePrefix n ω) (R.noise (ω n)) := by
    intro ω
    rw [R.path_succ]
    simp only [GainRecursion.path, GainRecursion.gainAt, sub_apply, one_apply_eq_self,
      smul_apply, map_sub, smul_sub]
    abel
  simp only [h2]
  refine h1.trans (add_le_add ?_ (le_of_eq (mul_pow _ _ _)))
  rw [← integral_const_mul]
  refine integral_mono (integrable_comp_samplePrefix
      fun x => ‖(1 - ((n : ℝ) + 1)⁻¹ • R.gain n x) (R.state n x)‖ ^ 2)
    ((integrable_norm_sq_path R n).const_mul _) fun ω => ?_
  have h3 := (ContinuousLinearMap.le_opNorm (1 - ((n : ℝ) + 1)⁻¹ • R.gain n (samplePrefix n ω))
    (R.state n (samplePrefix n ω))).trans (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _))
  calc ‖(1 - ((n : ℝ) + 1)⁻¹ • R.gain n (samplePrefix n ω)) (R.state n (samplePrefix n ω))‖ ^ 2
      ≤ ((1 - ρ * ((n : ℝ) + 1)⁻¹) * ‖R.state n (samplePrefix n ω)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ = (1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 * ‖R.path n ω‖ ^ 2 := by
        rw [mul_pow]
        rfl

 
theorem mul_integral_sq_path_le (hρ : 1 / 2 < ρ) (hN : startTime ρ ≤ N)
    (hc : ∀ n, N ≤ n → ∀ x,
      ‖1 - ((n : ℝ) + 1)⁻¹ • R.gain n x‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹) :
    ∀ n, N ≤ n → n * ∫ ω, ‖R.path n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      max (N * ∫ ω, ‖R.path N ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P))
        ((R.gainBound * R.noiseBound) ^ 2 / (ρ - 1 / 2)) :=
  mul_le_of_sq_recursion
    (b := fun n => ∫ ω, ‖R.path n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) hρ hN
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    fun n hn => integral_sq_path_succ_le R (hc n hn)



noncomputable def cmp (G : H →L[ℝ] H) (N n : ℕ) (ω : ℕ → E) : H :=
  ∑ j ∈ Ico N n, ((j : ℝ) + 1)⁻¹ • windowProd G (j + 1) n (R.gainAt j ω (R.noise (ω j)))

omit [Fintype E] [MeasurableSingletonClass E] [IsProbabilityMeasure P] [CompleteSpace H] in
 
theorem cmp_succ (G : H →L[ℝ] H) (hN : N ≤ n) (ω : ℕ → E) :
    cmp R G N (n + 1) ω = (1 - ((n : ℝ) + 1)⁻¹ • G) (cmp R G N n ω) +
      ((n : ℝ) + 1)⁻¹ • R.gainAt n ω (R.noise (ω n)) := by
  rw [cmp, sum_Ico_succ_top hN, windowProd_self, one_apply_eq_self, cmp, map_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [windowProd_succ G (Nat.succ_le_of_lt (mem_Ico.1 hj).2), map_smul,
    mul_apply_eq_comp]

omit [Fintype E] [MeasurableSingletonClass E] [IsProbabilityMeasure P] [CompleteSpace H] in


theorem path_sub_cmp_succ (G : H →L[ℝ] H) (hN : N ≤ n) (ω : ℕ → E) :
    R.path (n + 1) ω - cmp R G N (n + 1) ω =
      (1 - ((n : ℝ) + 1)⁻¹ • G) (R.path n ω - cmp R G N n ω) -
        ((n : ℝ) + 1)⁻¹ • (R.gainAt n ω - G) (R.path n ω) := by
  rw [R.path_succ, cmp_succ R G hN]
  simp only [sub_apply, one_apply_eq_self, smul_apply, map_sub, smul_sub]
  abel

omit [Fintype E] [MeasurableSingletonClass E] [IsProbabilityMeasure P] [CompleteSpace H] in
theorem norm_path_sub_cmp_succ_le (hN : N ≤ n)
    (hG : ‖1 - ((n : ℝ) + 1)⁻¹ • G‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹) (ω : ℕ → E) :
    ‖R.path (n + 1) ω - cmp R G N (n + 1) ω‖ ≤
      (1 - ρ * ((n : ℝ) + 1)⁻¹) * ‖R.path n ω - cmp R G N n ω‖ +
        ((n : ℝ) + 1)⁻¹ * (‖R.gainAt n ω - G‖ * ‖R.path n ω‖) := by
  rw [path_sub_cmp_succ R G hN]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)

omit [CompleteSpace H] in
theorem integrable_cmp (G : H →L[ℝ] H) (N n : ℕ) :
    Integrable (cmp R G N n) (Measure.infinitePi fun _ : ℕ => P) := by
  unfold cmp
  exact integrable_finsetSum _ fun j _ => integrable_comp_prefix_next
    fun x y => ((j : ℝ) + 1)⁻¹ • windowProd G (j + 1) n (R.gain j x (R.noise y))

omit [CompleteSpace H] in
theorem integrable_norm_path_sub_cmp (G : H →L[ℝ] H) (N n : ℕ) :
    Integrable (fun ω => ‖R.path n ω - cmp R G N n ω‖) (Measure.infinitePi fun _ : ℕ => P) :=
  ((integrable_comp_samplePrefix (R.state n)).sub (integrable_cmp R G N n)).norm

omit [CompleteSpace H] in
theorem integrable_gain_mul_path (G : H →L[ℝ] H) (n : ℕ) :
    Integrable (fun ω => ‖R.gainAt n ω - G‖ * ‖R.path n ω‖)
      (Measure.infinitePi fun _ : ℕ => P) :=
  integrable_comp_samplePrefix fun x => ‖R.gain n x - G‖ * ‖R.state n x‖

omit [CompleteSpace H] in
 
theorem integral_norm_path_sub_cmp_succ_le (hN : N ≤ n)
    (hG : ‖1 - ((n : ℝ) + 1)⁻¹ • G‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹) :
    ∫ ω, ‖R.path (n + 1) ω - cmp R G N (n + 1) ω‖ ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      (1 - ρ * ((n : ℝ) + 1)⁻¹) *
          ∫ ω, ‖R.path n ω - cmp R G N n ω‖ ∂(Measure.infinitePi fun _ : ℕ => P) +
        ((n : ℝ) + 1)⁻¹ *
          ∫ ω, ‖R.gainAt n ω - G‖ * ‖R.path n ω‖ ∂(Measure.infinitePi fun _ : ℕ => P) := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_norm_path_sub_cmp R G N n).const_mul _)
      ((integrable_gain_mul_path R G n).const_mul _)]
  exact integral_mono (integrable_norm_path_sub_cmp R G N (n + 1))
    (((integrable_norm_path_sub_cmp R G N n).const_mul _).add
      ((integrable_gain_mul_path R G n).const_mul _))
    fun ω => norm_path_sub_cmp_succ_le R hN hG ω

omit [CompleteSpace H] in
 
theorem tendsto_integral_sq_gainAt_sub
    (hlim : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => R.gainAt n ω) atTop (𝓝 G)) :
    Tendsto (fun n => ∫ ω, ‖R.gainAt n ω - G‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
      (𝓝 0) := by
  have hF : ∀ n, AEStronglyMeasurable (fun ω => ‖R.gainAt n ω - G‖ ^ 2)
      (Measure.infinitePi fun _ : ℕ => P) := fun n =>
    (stronglyMeasurable_comp_samplePrefix fun x => ‖R.gain n x - G‖ ^ 2).aestronglyMeasurable
  have hb : ∀ n, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      ‖‖R.gainAt n ω - G‖ ^ 2‖ ≤ (R.gainBound + ‖G‖) ^ 2 := fun n => ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add_left (R.norm_gain_le n _) _)) 2
  have hl : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => ‖R.gainAt n ω - G‖ ^ 2) atTop (𝓝 0) := hlim.mono fun ω hω => by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hω).pow 2
    simpa using h1
  have h := tendsto_integral_of_dominated_convergence (fun _ => (R.gainBound + ‖G‖) ^ 2) hF
    (integrable_const _) hb hl
  simpa using h

omit [CompleteSpace H] in
 
theorem tendsto_sqrt_mul_integral_gain_mul_path {C : ℝ} {n₀ : ℕ}
    (hlim : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => R.gainAt n ω) atTop (𝓝 G))
    (hC : ∀ n, n₀ ≤ n → n * ∫ ω, ‖R.path n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤ C) :
    Tendsto (fun n : ℕ => √(n : ℝ) *
      ∫ ω, ‖R.gainAt n ω - G‖ * ‖R.path n ω‖ ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
        (𝓝 0) := by
  set A : ℕ → ℝ := fun n => ∫ ω, ‖R.gainAt n ω - G‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)
    with hA
  have hA0 : ∀ n, 0 ≤ A n := fun n => integral_nonneg fun ω => sq_nonneg _
  have hAlim : Tendsto A atTop (𝓝 0) := tendsto_integral_sq_gainAt_sub R hlim
  have hC0 : 0 ≤ C := (mul_nonneg (Nat.cast_nonneg n₀)
    (integral_nonneg fun ω => sq_nonneg _)).trans (hC n₀ le_rfl)
  have hτ : Tendsto (fun n : ℕ => (√(A n) + ((n : ℝ) + 1)⁻¹) * ((1 + C) / 2)) atTop (𝓝 0) := by
    have h1 := (((Real.continuous_sqrt.tendsto 0).comp hAlim).add tendsto_inv_succ).mul_const
      ((1 + C) / 2)
    simpa using h1
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Real.sqrt_nonneg _)
    (integral_nonneg fun ω => mul_nonneg (norm_nonneg _) (norm_nonneg _))) ?_ hτ
  filter_upwards [eventually_ge_atTop n₀] with n hn
  set τ := √(A n) + ((n : ℝ) + 1)⁻¹ with hτdef
  have hτ0 : 0 < τ := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
  have hAτ : A n ≤ τ ^ 2 := by
    have h1 : √(A n) ≤ τ := le_add_of_nonneg_right (by positivity)
    calc A n = √(A n) ^ 2 := (Real.sq_sqrt (hA0 n)).symm
      _ ≤ τ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hpt : ∀ ω, 2 * τ * √(n : ℝ) * (‖R.gainAt n ω - G‖ * ‖R.path n ω‖) ≤
      ‖R.gainAt n ω - G‖ ^ 2 + τ ^ 2 * (n * ‖R.path n ω‖ ^ 2) := fun ω => by
    have e : (τ * √(n : ℝ) * ‖R.path n ω‖) ^ 2 = τ ^ 2 * (n * ‖R.path n ω‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    nlinarith [sq_nonneg (‖R.gainAt n ω - G‖ - τ * √(n : ℝ) * ‖R.path n ω‖)]
  have hi1 : Integrable (fun ω => ‖R.gainAt n ω - G‖ ^ 2) (Measure.infinitePi fun _ : ℕ => P) :=
    integrable_comp_samplePrefix fun x => ‖R.gain n x - G‖ ^ 2
  have hi2 : Integrable (fun ω => τ ^ 2 * (n * ‖R.path n ω‖ ^ 2))
      (Measure.infinitePi fun _ : ℕ => P) :=
    ((integrable_norm_sq_path R n).const_mul (n : ℝ)).const_mul (τ ^ 2)
  have h3 : A n = ∫ ω, ‖R.gainAt n ω - G‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) := rfl
  have hint : 2 * τ * √(n : ℝ) *
      ∫ ω, ‖R.gainAt n ω - G‖ * ‖R.path n ω‖ ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      A n + τ ^ 2 * (n * ∫ ω, ‖R.path n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) := by
    have e1 : ∫ ω, 2 * τ * √(n : ℝ) * (‖R.gainAt n ω - G‖ * ‖R.path n ω‖)
        ∂(Measure.infinitePi fun _ : ℕ => P) = 2 * τ * √(n : ℝ) *
          ∫ ω, ‖R.gainAt n ω - G‖ * ‖R.path n ω‖ ∂(Measure.infinitePi fun _ : ℕ => P) :=
      integral_const_mul _ _
    have e2 : ∫ ω, (‖R.gainAt n ω - G‖ ^ 2 + τ ^ 2 * (n * ‖R.path n ω‖ ^ 2))
        ∂(Measure.infinitePi fun _ : ℕ => P) =
          A n + τ ^ 2 * (n * ∫ ω, ‖R.path n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) := by
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, h3]
    rw [← e1, ← e2]
    exact integral_mono ((integrable_gain_mul_path R G n).const_mul (2 * τ * √(n : ℝ)))
      (hi1.add hi2) hpt
  have h2 := mul_le_mul_of_nonneg_left (hC n hn) (sq_nonneg τ)
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * τ)
  calc 2 * τ * (√(n : ℝ) *
        ∫ ω, ‖R.gainAt n ω - G‖ * ‖R.path n ω‖ ∂(Measure.infinitePi fun _ : ℕ => P))
      = 2 * τ * √(n : ℝ) *
        ∫ ω, ‖R.gainAt n ω - G‖ * ‖R.path n ω‖ ∂(Measure.infinitePi fun _ : ℕ => P) := by ring
    _ ≤ A n + τ ^ 2 * (n * ∫ ω, ‖R.path n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) := hint
    _ ≤ τ ^ 2 + τ ^ 2 * C := add_le_add hAτ h2
    _ = 2 * τ * (τ * ((1 + C) / 2)) := by ring



theorem tendsto_sqrt_mul_integral_norm_path_sub_cmp (hρ : 1 / 2 < ρ) (hN : startTime ρ ≤ N)
    (hG : ∀ n, N ≤ n → ‖1 - ((n : ℝ) + 1)⁻¹ • G‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹)
    (hc : ∀ n, N ≤ n → ∀ x,
      ‖1 - ((n : ℝ) + 1)⁻¹ • R.gain n x‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹)
    (hlim : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => R.gainAt n ω) atTop (𝓝 G)) :
    Tendsto (fun n : ℕ => √(n : ℝ) *
      ∫ ω, ‖R.path n ω - cmp R G N n ω‖ ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) :=
  tendsto_sqrt_mul_of_recursion hρ hN (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun _ => integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (tendsto_sqrt_mul_integral_gain_mul_path R hlim (mul_integral_sq_path_le R hρ hN hc))
    fun n hn => integral_norm_path_sub_cmp_succ_le R hn (hG n hn)

end CovarianceLoss.ExternalLimit
