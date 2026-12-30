import CovarianceLoss.DriftConvergence.ConditionalLaw
import CovarianceLoss.PersistentCoverage.AlmostSupermartingale




















namespace CovarianceLoss.DriftConvergence

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

section OneStep

variable {q : Measure H}

omit [InnerProductSpace ℝ H] [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem lintegral_ofReal_norm_sq (q : Measure H) :
    ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂q = ∫⁻ y, ‖y‖ₑ ^ 2 ∂q :=
  lintegral_congr fun y => by rw [ENNReal.ofReal_pow (norm_nonneg y), ofReal_norm]

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
 
theorem integrable_norm_sq_of_lintegral_le {C : ℝ}
    (h : ∫⁻ y, ‖y‖ₑ ^ 2 ∂q ≤ ENNReal.ofReal C) : Integrable (fun y : H => ‖y‖ ^ 2) q := by
  refine ⟨(measurable_norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => sq_nonneg _), lintegral_ofReal_norm_sq]
  exact h.trans_lt ENNReal.ofReal_lt_top

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem memLp_two_of_lintegral_le {C : ℝ}
    (h : ∫⁻ y, ‖y‖ₑ ^ 2 ∂q ≤ ENNReal.ofReal C) : MemLp (fun y : H => y) 2 q :=
  (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).2
    (integrable_norm_sq_of_lintegral_le h)

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
theorem integral_norm_sq_le_of_lintegral_le {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ y, ‖y‖ₑ ^ 2 ∂q ≤ ENNReal.ofReal C) : ∫ y, ‖y‖ ^ 2 ∂q ≤ C := by
  rw [← ENNReal.ofReal_le_ofReal_iff hC,
    ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_of_lintegral_le h)
      (ae_of_all _ fun y => sq_nonneg _), lintegral_ofReal_norm_sq]
  exact h

variable [IsProbabilityMeasure q]

omit [BorelSpace H] [SecondCountableTopology H] in


theorem integral_norm_sub_smul_sq (hL : MemLp (fun y : H => y) 2 q) (e α : H) (c : ℝ) :
    ∫ y, ‖e - c • (y - α)‖ ^ 2 ∂q =
      ‖e‖ ^ 2 - 2 * c * ⟪e, ∫ y, y ∂q - α⟫ + c ^ 2 * ∫ y, ‖y - α‖ ^ 2 ∂q := by
  have hc : MemLp (fun y : H => y - α) 2 q := hL.sub (memLp_const α)
  have hi : Integrable (fun y : H => y - α) q := hc.integrable one_le_two
  have h2 : Integrable (fun y : H => ‖y - α‖ ^ 2) q := hc.integrable_norm_pow two_ne_zero
  have h3 : Integrable (fun y : H => ⟪e, y - α⟫) q := hi.const_inner e
  have h4 : ∫ y, (y - α) ∂q = ∫ y, y ∂q - α := by
    rw [integral_sub (hL.integrable one_le_two) (integrable_const α), integral_const,
      probReal_univ, one_smul]
  have h5 : ∫ y, ⟪e, y - α⟫ ∂q = ⟪e, ∫ y, y ∂q - α⟫ := by
    rw [← h4]
    exact integral_inner hi e
  have h1 : (fun y : H => ‖e - c • (y - α)‖ ^ 2) =
      fun y => (‖e‖ ^ 2 - 2 * c * ⟪e, y - α⟫) + c ^ 2 * ‖y - α‖ ^ 2 := by
    funext y
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h6 : Integrable (fun y : H => ‖e‖ ^ 2 - 2 * c * ⟪e, y - α⟫) q :=
    (integrable_const _).sub (h3.const_mul _)
  rw [h1, integral_add h6 (h2.const_mul _),
    integral_sub (integrable_const _) (h3.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, h5]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in


theorem integral_norm_sub_sq_le {d : ℝ} (hd : 0 ≤ d) {x : H} (θ α : H)
    (h : ∫⁻ y, ‖y‖ₑ ^ 2 ∂q ≤ ENNReal.ofReal (d * (1 + ‖x‖ ^ 2))) :
    ∫ y, ‖y - α‖ ^ 2 ∂q ≤ (4 * d * (1 + ‖θ‖ ^ 2) + 2 * ‖α‖ ^ 2) * (1 + ‖x - θ‖ ^ 2) := by
  have hL := memLp_two_of_lintegral_le h
  have h2 := integrable_norm_sq_of_lintegral_le h
  have h1 : ∫ y, ‖y - α‖ ^ 2 ∂q ≤ ∫ y, (2 * ‖y‖ ^ 2 + 2 * ‖α‖ ^ 2) ∂q := by
    refine integral_mono ((hL.sub (memLp_const α)).integrable_norm_pow two_ne_zero)
      ((h2.const_mul 2).add (integrable_const _)) fun y => ?_
    have h3 := norm_sub_le y α
    have h4 := norm_nonneg (y - α)
    change ‖y - α‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖α‖ ^ 2
    nlinarith [sq_nonneg (‖y‖ - ‖α‖)]
  rw [integral_add (h2.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h1
  have h3 := integral_norm_sq_le_of_lintegral_le (by positivity) h
  have h4 : ‖x‖ ^ 2 ≤ 2 * ‖x - θ‖ ^ 2 + 2 * ‖θ‖ ^ 2 := by
    have h5 : ‖x‖ ≤ ‖x - θ‖ + ‖θ‖ := by
      calc ‖x‖ = ‖x - θ + θ‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    nlinarith [sq_nonneg (‖x - θ‖ - ‖θ‖), norm_nonneg x]
  have h6 := mul_le_mul_of_nonneg_left h4 hd
  nlinarith [mul_nonneg hd (mul_nonneg (sq_nonneg ‖θ‖) (sq_nonneg ‖x - θ‖)), sq_nonneg ‖x - θ‖,
    mul_nonneg hd (sq_nonneg ‖x - θ‖), mul_nonneg (sq_nonneg ‖α‖) (sq_nonneg ‖x - θ‖),
    mul_nonneg hd (sq_nonneg ‖θ‖)]

end OneStep

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

 
theorem ae_tendsto_of_gladyshev [IsFiniteMeasure μ] {κ : Kernel H H} [IsMarkovKernel κ] {θ α : H}
    {g : ℕ → ℝ} (hg : ∀ n, 0 < g n) (hdiv : ¬ Summable g) (hsq : Summable fun n => g n ^ 2)
    (h1 : ∀ ε > 0, ∃ δ > 0, ∀ x, ε < ‖x - θ‖ → ‖x - θ‖ < ε⁻¹ → δ ≤ ⟪x - θ, meanResponse κ x - α⟫)
    {d : ℝ} (hd : 0 < d)
    (h2 : ∀ x, ∫⁻ y, ‖y‖ₑ ^ 2 ∂(κ x) ≤ ENNReal.ofReal (d * (1 + ‖x‖ ^ 2)))
    {x y : ℕ → Ω → H} (hx : ∀ n, Measurable (x n)) (hy : HasResponseLaw x y (fun _ => κ) μ)
    (hrec : ∀ n, ∀ᵐ ω ∂μ, x (n + 1) ω = x n ω - g n • (y n ω - α)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => x n ω) atTop (𝓝 θ) := by
  have hU (p : H) : 0 ≤ ⟪p - θ, meanResponse κ p - α⟫ := by
    rcases eq_or_ne p θ with rfl | hp
    · rw [sub_self, inner_zero_left]
    · have h3 : 0 < ‖p - θ‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
      obtain ⟨δ, hδ, h4⟩ := h1 (min (‖p - θ‖ / 2) (2 * ‖p - θ‖)⁻¹) (by positivity)
      refine hδ.le.trans (h4 p ((min_le_left _ _).trans_lt (half_lt_self h3)) ?_)
      rw [lt_inv_comm₀ h3 (by positivity)]
      refine (min_le_right _ _).trans_lt ?_
      gcongr
      linarith
  set D : ℝ := 4 * d * (1 + ‖θ‖ ^ 2) + 2 * ‖α‖ ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hm := measurable_meanResponse κ
  have hS := isAlmostSupermartingale_of_kernel (hx := hx) hy
    (T := fun n p => p.1 - g n • (p.2 - α)) (fun n => by fun_prop) hrec
    (f := fun p => ‖p - θ‖₊ ^ 2) (by fun_prop)
    (β := fun n _ => (D * g n ^ 2).toNNReal) (ξ := fun n _ => (D * g n ^ 2).toNNReal)
    (ζ := fun n p => (2 * g n * ⟪p - θ, meanResponse κ p - α⟫).toNNReal)
    (fun n => measurable_const) (fun n => measurable_const)
    (fun n => by fun_prop)
    fun n p => by
      have hL := memLp_two_of_lintegral_le (h2 p)
      have h3 : ∫⁻ q, ((‖p - g n • (q - α) - θ‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ∂(κ p) =
          ENNReal.ofReal (∫ q, ‖(p - θ) - g n • (q - α)‖ ^ 2 ∂(κ p)) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · refine lintegral_congr fun q => ?_
          rw [show p - g n • (q - α) - θ = (p - θ) - g n • (q - α) by abel,
            ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.coe_pow]
          rfl
        · exact ((memLp_const (p - θ)).sub ((hL.sub (memLp_const α)).const_smul
            (g n))).integrable_norm_pow two_ne_zero
        · exact ae_of_all _ fun q => sq_nonneg _
      have h4 := integral_norm_sub_smul_sq hL (p - θ) α (g n)
      have h5 := mul_le_mul_of_nonneg_left (integral_norm_sub_sq_le hd.le θ α (h2 p))
        (sq_nonneg (g n))
      have h6 : 0 ≤ 2 * g n * ⟪p - θ, meanResponse κ p - α⟫ :=
        mul_nonneg (mul_nonneg two_pos.le (hg n).le) (hU p)
      rw [h3, ENNReal.ofReal, ← ENNReal.coe_add, ENNReal.coe_le_coe,
        ← Real.toNNReal_add (integral_nonneg fun q => sq_nonneg _) h6, ← NNReal.coe_le_coe,
        Real.coe_toNNReal _ (add_nonneg (integral_nonneg fun q => sq_nonneg _) h6), h4]
      push_cast
      rw [Real.coe_toNNReal _ (by positivity)]
      change _ + 2 * g n * ⟪p - θ, meanResponse κ p - α⟫ ≤ _
      rw [meanResponse]
      nlinarith
  filter_upwards [hS.ae_tendsto] with ω h3
  have hs : Summable fun n => D * g n ^ 2 := hsq.mul_left D
  obtain ⟨⟨l, hl⟩, h4⟩ := h3 hs.toNNReal hs.toNNReal
  have h5 : Tendsto (fun n => ‖x n ω - θ‖ ^ 2) atTop (𝓝 (l : ℝ)) :=
    (NNReal.tendsto_coe.2 hl).congr fun n => by push_cast; rfl
  have h6 : Summable fun n => g n * ⟪x n ω - θ, meanResponse κ (x n ω) - α⟫ := by
    refine ((NNReal.summable_coe.2 h4).mul_left (1 / 2)).congr fun n => ?_
    rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg two_pos.le (hg n).le) (hU _))]
    ring
  have h7 : Tendsto (fun n => ‖x n ω - θ‖) atTop (𝓝 √l) :=
    ((Real.continuous_sqrt.tendsto _).comp h5).congr fun n => Real.sqrt_sq (norm_nonneg _)
  have h8 : √(l : ℝ) = 0 := by
    by_contra hne
    have h9 : 0 < √(l : ℝ) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
    obtain ⟨δ, hδ, h10⟩ := h1 (min (√(l : ℝ) / 2) (2 * √(l : ℝ))⁻¹) (by positivity)
    refine PersistentCoverage.not_eventually_le_of_summable_mul (fun n => (hg n).le) hdiv hδ h6 ?_
    have h11 : √(l : ℝ) < (min (√(l : ℝ) / 2) (2 * √(l : ℝ))⁻¹)⁻¹ := by
      rw [lt_inv_comm₀ h9 (by positivity)]
      refine (min_le_right _ _).trans_lt ?_
      gcongr
      linarith
    filter_upwards [h7.eventually (lt_mem_nhds ((min_le_left _ _).trans_lt (half_lt_self h9))),
      h7.eventually (gt_mem_nhds h11)] with n h12 h13
    exact h10 _ h12 h13
  rw [h8] at h7
  exact tendsto_iff_norm_sub_tendsto_zero.2 h7

end CovarianceLoss.DriftConvergence
