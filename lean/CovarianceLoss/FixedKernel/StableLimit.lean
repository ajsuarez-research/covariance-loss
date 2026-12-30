import CovarianceLoss.FixedKernel.McLeishProduct
import CovarianceLoss.FixedKernel.WorkingPath
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Distributions.Gaussian.Real











namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

section Expansion

 
noncomputable def expRemainder (x : ℝ) : ℂ :=
  (x : ℂ) * Complex.I + (x : ℂ) ^ 2 / 2 - Complex.log (1 + (x : ℂ) * Complex.I)

theorem one_add_mul_I_ne_zero (x : ℝ) : (1 : ℂ) + (x : ℂ) * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem exp_mul_I_eq (x : ℝ) : Complex.exp ((x : ℂ) * Complex.I) =
    (1 + (x : ℂ) * Complex.I) * Complex.exp (-((x : ℂ) ^ 2) / 2 + expRemainder x) := by
  have h : -((x : ℂ) ^ 2) / 2 + expRemainder x =
      (x : ℂ) * Complex.I - Complex.log (1 + (x : ℂ) * Complex.I) := by
    rw [expRemainder]
    ring
  rw [h, Complex.exp_sub, Complex.exp_log (one_add_mul_I_ne_zero x),
    mul_div_cancel₀ _ (one_add_mul_I_ne_zero x)]

theorem norm_expRemainder_le {x : ℝ} (hx : |x| ≤ 1 / 2) : ‖expRemainder x‖ ≤ |x| ^ 3 := by
  have hz : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have h := Complex.norm_log_sub_logTaylor_le 2 (z := (x : ℂ) * Complex.I) (by rw [hz]; linarith)
  have hT : Complex.logTaylor (2 + 1) ((x : ℂ) * Complex.I) =
      (x : ℂ) * Complex.I + (x : ℂ) ^ 2 / 2 := by
    simp only [Complex.logTaylor_succ, Complex.logTaylor_zero, Pi.add_apply, mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [hT, hz, norm_sub_rev] at h
  refine h.trans ?_
  have h1 : (1 - |x|)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have h2 : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
  have h3 : |x| ^ (2 + 1) * (1 - |x|)⁻¹ ≤ |x| ^ 3 * 2 := mul_le_mul_of_nonneg_left h1 h2
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith

theorem measurable_expRemainder : Measurable expRemainder := by
  unfold expRemainder
  exact (((Complex.measurable_ofReal.mul_const _).add
    ((Complex.measurable_ofReal.pow_const 2).div_const 2)).sub
    (Complex.measurable_log.comp (measurable_const.add (Complex.measurable_ofReal.mul_const _))))

variable {Ω : Type*}

 
noncomputable def mcleishCorrection (ψ : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) : ℂ :=
  Complex.exp (((-(s ^ 2 * ∑ k ∈ range n, ψ k ω ^ 2) / 2 : ℝ) : ℂ) +
    ∑ k ∈ range n, expRemainder (s * ψ k ω))

theorem exp_sum_eq (ψ : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) :
    Complex.exp (((s * ∑ k ∈ range n, ψ k ω : ℝ) : ℂ) * Complex.I) =
      mcleish ψ s n ω * mcleishCorrection ψ s n ω := by
  have h1 : ((s * ∑ k ∈ range n, ψ k ω : ℝ) : ℂ) * Complex.I =
      ∑ k ∈ range n, ((s * ψ k ω : ℝ) : ℂ) * Complex.I := by
    rw [mul_sum, Complex.ofReal_sum, sum_mul]
  have h2 : ((-(s ^ 2 * ∑ k ∈ range n, ψ k ω ^ 2) / 2 : ℝ) : ℂ) +
      ∑ k ∈ range n, expRemainder (s * ψ k ω) =
      ∑ k ∈ range n, (-(((s * ψ k ω : ℝ) : ℂ) ^ 2) / 2 + expRemainder (s * ψ k ω)) := by
    rw [sum_add_distrib, mul_sum]
    congr 1
    push_cast
    rw [neg_div, sum_div, ← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [mcleishCorrection, h1, h2, Complex.exp_sum, Complex.exp_sum, mcleish, ← prod_mul_distrib]
  exact prod_congr rfl fun k _ => exp_mul_I_eq _

variable {ψ : ℕ → Ω → ℝ} {C : ℝ}

theorem norm_sum_expRemainder_le (hb : ∀ k ω, |ψ k ω| ≤ C) {s : ℝ} (hs : |s| * C ≤ 1 / 2)
    (n : ℕ) (ω : Ω) :
    ‖∑ k ∈ range n, expRemainder (s * ψ k ω)‖ ≤ n * (|s| * C) ^ 3 := by
  have h1 (k : ℕ) : |s * ψ k ω| ≤ |s| * C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb k ω) (abs_nonneg s)
  have h2 : ∑ k ∈ range n, ‖expRemainder (s * ψ k ω)‖ ≤ ∑ _k ∈ range n, (|s| * C) ^ 3 :=
    sum_le_sum fun k _ => (norm_expRemainder_le ((h1 k).trans hs)).trans
      (pow_le_pow_left₀ (abs_nonneg _) (h1 k) 3)
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  exact (norm_sum_le _ _).trans h2

theorem tendsto_card_mul_cube (t C : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (|t / √(n : ℝ)| * C) ^ 3) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (|t| * C) ^ 3 / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : 0 < √(n : ℝ) := Real.sqrt_pos.2 h0
  have h2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt h0.le
  rw [abs_div, abs_of_pos h1]
  field_simp
  rw [h2]

theorem tendsto_abs_div_sqrt_mul (t C : ℝ) :
    Tendsto (fun n : ℕ => |t / √(n : ℝ)| * C) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => t / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using (h.abs).mul_const C

 
theorem eventually_norm_mcleishCorrection_le (hb : ∀ k ω, |ψ k ω| ≤ C) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ ω, ‖mcleishCorrection ψ (t / √(n : ℝ)) n ω‖ ≤ Real.exp 1 := by
  filter_upwards [(tendsto_abs_div_sqrt_mul t C).eventually (ge_mem_nhds one_half_pos),
    (tendsto_card_mul_cube t C).eventually (ge_mem_nhds one_pos)] with n h1 h2 ω
  rw [mcleishCorrection, Complex.norm_exp, Real.exp_le_exp, Complex.add_re, Complex.ofReal_re]
  have h3 := (Complex.re_le_norm _).trans ((norm_sum_expRemainder_le hb h1 n ω).trans h2)
  have h4 : 0 ≤ (t / √(n : ℝ)) ^ 2 * ∑ k ∈ range n, ψ k ω ^ 2 :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun k _ => sq_nonneg _)
  linarith

 
theorem tendsto_mcleishCorrection (hb : ∀ k ω, |ψ k ω| ≤ C) (t : ℝ) {ω : Ω} {u : ℝ}
    (hu : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ range n, ψ k ω ^ 2) atTop (𝓝 u)) :
    Tendsto (fun n : ℕ => mcleishCorrection ψ (t / √(n : ℝ)) n ω) atTop
      (𝓝 ((Real.exp (-(t ^ 2 * u) / 2) : ℝ) : ℂ)) := by
  have h1 : Tendsto (fun n : ℕ => ∑ k ∈ range n, expRemainder (t / √(n : ℝ) * ψ k ω)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_card_mul_cube t C)
    filter_upwards [(tendsto_abs_div_sqrt_mul t C).eventually (ge_mem_nhds one_half_pos)] with n hn
    exact norm_sum_expRemainder_le hb hn n ω
  have h2 : Tendsto (fun n : ℕ => -((t / √(n : ℝ)) ^ 2 * ∑ k ∈ range n, ψ k ω ^ 2) / 2) atTop
      (𝓝 (-(t ^ 2 * u) / 2)) := by
    refine ((hu.const_mul (t ^ 2)).neg.div_const 2).congr fun n => ?_
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have h3 := ((Complex.continuous_ofReal.tendsto _).comp h2).add h1
  rw [add_zero] at h3
  rw [Complex.ofReal_exp]
  exact (Complex.continuous_exp.tendsto _).comp h3

end Expansion

section Limit

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {ψ : ℕ → Ω → ℝ} {C D : ℝ}

theorem measurable_mcleishCorrection (hψ : ∀ k, Measurable (ψ k)) (s : ℝ) (n : ℕ) :
    Measurable (mcleishCorrection ψ s n) := by
  have h1 : Measurable fun ω => -(s ^ 2 * ∑ k ∈ range n, ψ k ω ^ 2) / 2 :=
    (((Finset.measurable_fun_sum _ fun k _ => (hψ k).pow_const 2).const_mul _).neg).div_const 2
  have h2 : Measurable fun ω => ∑ k ∈ range n, expRemainder (s * ψ k ω) :=
    Finset.measurable_fun_sum _ fun k _ => measurable_expRemainder.comp ((hψ k).const_mul s)
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h1).add h2)




theorem tendsto_integral_mul_exp [IsProbabilityMeasure μ]
    (hψ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ψ k)) (hb : ∀ k ω, |ψ k ω| ≤ C)
    (hc : ∀ k, μ[ψ k | ℱ k] =ᵐ[μ] 0) {U : Ω → ℝ} (hU : Measurable U)
    (hs : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ range n, ψ k ω ^ 2) atTop (𝓝 (U ω)))
    {Z : Ω → ℝ} (hZ : Measurable Z) (hD : ∀ ω, |Z ω| ≤ D) (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, (Z ω : ℂ) *
        Complex.exp (((t * ((∑ k ∈ range n, ψ k ω) / √(n : ℝ)) : ℝ) : ℂ) * Complex.I) ∂μ) atTop
      (𝓝 (∫ ω, (Z ω : ℂ) * ((Real.exp (-(t ^ 2 * max (U ω) 0) / 2) : ℝ) : ℂ) ∂μ)) := by
  set G : Ω → ℝ := fun ω => Real.exp (-(t ^ 2 * max (U ω) 0) / 2) with hG
  have hGm : Measurable G :=
    Real.measurable_exp.comp ((((hU.max measurable_const).const_mul _).neg).div_const 2)
  have hG0 (ω : Ω) : 0 ≤ G ω := (Real.exp_pos _).le
  have hG1 (ω : Ω) : G ω ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ t ^ 2 * max (U ω) 0 := mul_nonneg (sq_nonneg t) (le_max_right _ _)
    linarith
  have hD0 (ω : Ω) : 0 ≤ D := (abs_nonneg _).trans (hD ω)
  have hψm (k : ℕ) : Measurable (ψ k) := ((hψ k).mono (ℱ.le _)).measurable
  set L : ℝ := Real.exp (t ^ 2 * C ^ 2 / 2) with hL
  have hPb (n : ℕ) (ω : Ω) : ‖mcleish ψ (t / √(n : ℝ)) n ω‖ ≤ L :=
    norm_mcleish_div_sqrt_le hb t le_rfl ω
  have hPm (n : ℕ) : Measurable (mcleish ψ (t / √(n : ℝ)) n) := by
    unfold mcleish
    exact Finset.measurable_fun_prod _ fun k _ => measurable_const.add
      ((Complex.measurable_ofReal.comp ((hψm k).const_mul _)).mul_const _)
  have hZG (ω : Ω) : |Z ω * G ω| ≤ D := by
    rw [abs_mul, abs_of_nonneg (hG0 ω)]
    exact (mul_le_mul (hD ω) (hG1 ω) (hG0 ω) (hD0 ω)).trans_eq (mul_one D)
  have hZGm : Measurable fun ω => Z ω * G ω := hZ.mul hGm
  have h1 := tendsto_integral_mul_mcleish (μ := μ) hψ hb hc hZGm hZG t
  have hDm (n : ℕ) := measurable_mcleishCorrection hψm (t / √(n : ℝ)) n
  have h2 : Tendsto (fun n : ℕ => ∫ ω, (Z ω : ℂ) * (mcleish ψ (t / √(n : ℝ)) n ω *
      (mcleishCorrection ψ (t / √(n : ℝ)) n ω - (G ω : ℂ))) ∂μ) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => ∫ ω, (Z ω : ℂ) * (mcleish ψ (t / √(n : ℝ)) n ω *
        (mcleishCorrection ψ (t / √(n : ℝ)) n ω - (G ω : ℂ))) ∂μ) atTop
        (𝓝 (∫ _, (0 : ℂ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ => D * (L * (Real.exp 1 + 1))) (Eventually.of_forall fun n => ?_) ?_
        (integrable_const _) ?_
      · exact ((Complex.measurable_ofReal.comp hZ).mul ((hPm n).mul
          ((hDm n).sub (Complex.measurable_ofReal.comp hGm)))).aestronglyMeasurable
      · filter_upwards [eventually_norm_mcleishCorrection_le hb t] with n hn
        refine ae_of_all _ fun ω => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h4 : ‖mcleishCorrection ψ (t / √(n : ℝ)) n ω - (G ω : ℂ)‖ ≤ Real.exp 1 + 1 := by
          refine (norm_sub_le _ _).trans (add_le_add (hn ω) ?_)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hG0 ω)]
          exact hG1 ω
        exact mul_le_mul (hD ω) (mul_le_mul (hPb n ω) h4 (norm_nonneg _) (Real.exp_pos _).le)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hD0 ω)
      · filter_upwards [hs] with ω hω
        have hU0 : 0 ≤ U ω := ge_of_tendsto hω (Eventually.of_forall fun n =>
          mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (sum_nonneg fun k _ => sq_nonneg _))
        have h4 := tendsto_mcleishCorrection hb t hω
        have h5 : Tendsto (fun n : ℕ => mcleishCorrection ψ (t / √(n : ℝ)) n ω - (G ω : ℂ)) atTop
            (𝓝 0) := by
          have h6 : G ω = Real.exp (-(t ^ 2 * U ω) / 2) := by
            rw [hG]
            simp only
            rw [max_eq_left hU0]
          rw [h6, ← sub_self ((Real.exp (-(t ^ 2 * U ω) / 2) : ℝ) : ℂ)]
          exact h4.sub_const _
        have h6 : Tendsto (fun n : ℕ => mcleish ψ (t / √(n : ℝ)) n ω *
            (mcleishCorrection ψ (t / √(n : ℝ)) n ω - (G ω : ℂ))) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun n => ?_) (by simpa using (h5.norm).const_mul L)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hPb n ω) (norm_nonneg _)
        simpa using h6.const_mul (Z ω : ℂ)
    simpa using h3
  have h7 := h1.add h2
  rw [add_zero] at h7
  have h8 : ∫ ω, ((Z ω * G ω : ℝ) : ℂ) ∂μ = ∫ ω, (Z ω : ℂ) * (G ω : ℂ) ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω => Complex.ofReal_mul _ _)
  rw [h8] at h7
  refine h7.congr' ?_
  filter_upwards [eventually_norm_mcleishCorrection_le hb t] with n hn
  rw [← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have h9 : t * ((∑ k ∈ range n, ψ k ω) / √(n : ℝ)) =
        t / √(n : ℝ) * ∑ k ∈ range n, ψ k ω := by ring
    beta_reduce
    rw [h9, exp_sum_eq]
    push_cast
    ring
  · refine Integrable.of_bound ((Complex.measurable_ofReal.comp hZGm).mul
      (hPm n)).aestronglyMeasurable (D * L) (ae_of_all _ fun ω => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hZG ω) (hPb n ω) (norm_nonneg _) (hD0 ω)
  · refine Integrable.of_bound ((Complex.measurable_ofReal.comp hZ).mul ((hPm n).mul
      ((hDm n).sub (Complex.measurable_ofReal.comp hGm)))).aestronglyMeasurable
      (D * (L * (Real.exp 1 + 1))) (ae_of_all _ fun ω => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h4 : ‖mcleishCorrection ψ (t / √(n : ℝ)) n ω - (G ω : ℂ)‖ ≤ Real.exp 1 + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add (hn ω) ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hG0 ω)]
      exact hG1 ω
    exact mul_le_mul (hD ω) (mul_le_mul (hPb n ω) h4 (norm_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hD0 ω)

end Limit

section Stable

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}



def StableLimit (μ : Measure Ω) (Y : ℕ → Ω → ℝ) (κ : Kernel Ω ℝ) : Prop :=
  ∀ Z : Ω → ℝ, Measurable Z → ∀ D : ℝ, (∀ ω, |Z ω| ≤ D) →
    ∀ φ : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => ∫ ω, Z ω * φ (Y n ω) ∂μ) atTop (𝓝 (∫ ω, Z ω * ∫ z, φ z ∂κ ω ∂μ))

 
theorem integral_mixture {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {ρ : Measure Ω} [IsFiniteMeasure ρ] {κ : Kernel Ω ℝ} [IsMarkovKernel κ] {F : ℝ → G}
    (hF : StronglyMeasurable F) {L : ℝ} (hL : ∀ z, ‖F z‖ ≤ L) :
    ∫ z, F z ∂(κ ∘ₘ ρ) = ∫ ω, ∫ z, F z ∂κ ω ∂ρ := by
  have h := HilbertCoupling.setIntegral_feature_mean (M := κ) (μ := ρ) (Φ := F)
    (Integrable.of_bound hF.aestronglyMeasurable L (ae_of_all _ hL)) Set.univ
  rw [Measure.restrict_univ] at h
  exact h.symm

 
theorem stableLimit_of_charFun [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, Measurable (Y n)) {κ : Kernel Ω ℝ} [IsMarkovKernel κ]
    (h : ∀ Z : Ω → ℝ, Measurable Z → ∀ D : ℝ, (∀ ω, |Z ω| ≤ D) → ∀ t : ℝ,
      Tendsto (fun n => ∫ ω, (Z ω : ℂ) * Complex.exp (((t * Y n ω : ℝ) : ℂ) * Complex.I) ∂μ) atTop
        (𝓝 (∫ ω, (Z ω : ℂ) * charFun (κ ω) t ∂μ))) :
    StableLimit μ Y κ := by
  have hφi (φ : BoundedContinuousFunction ℝ ℝ) (ω : Ω) : |∫ z, φ z ∂κ ω| ≤ ‖φ‖ :=
    abs_integral_le_of_abs_le fun z => φ.norm_coe_le_norm z
  have hφm (φ : BoundedContinuousFunction ℝ ℝ) : Measurable fun ω => ∫ z, φ z ∂κ ω :=
    (φ.continuous.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have key : ∀ g : Ω → ℝ, Measurable g → ∀ B : ℝ, (∀ ω, Real.exp (g ω) ≤ B) →
      ∀ φ : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n => ∫ ω, Real.exp (g ω) * φ (Y n ω) ∂μ) atTop
          (𝓝 (∫ ω, Real.exp (g ω) * ∫ z, φ z ∂κ ω ∂μ)) := by
    intro g hg B hB φ
    have hgm : Measurable fun ω => Real.exp (g ω) := Real.measurable_exp.comp hg
    have hexp : Integrable (fun ω => Real.exp (g ω)) μ :=
      Integrable.of_bound hgm.aestronglyMeasurable B (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hB ω)
    set c : ℝ := ∫ ω, Real.exp (g ω) ∂μ with hc
    have hc0 : 0 < c := integral_exp_pos hexp
    set ρ : Measure Ω := μ.tilted g with hρ
    have hρp : IsProbabilityMeasure ρ := isProbabilityMeasure_tilted hexp
    have hZ : Measurable fun ω => Real.exp (g ω) / c := hgm.div_const c
    have hZb (ω : Ω) : |Real.exp (g ω) / c| ≤ B / c := by
      rw [abs_of_pos (div_pos (Real.exp_pos _) hc0)]
      exact (div_le_div_iff_of_pos_right hc0).2 (hB ω)
    let P : ℕ → ProbabilityMeasure ℝ := fun n =>
      ⟨ρ.map (Y n), inferInstance⟩
    let Q : ProbabilityMeasure ℝ := ⟨κ ∘ₘ ρ, inferInstance⟩
    have hlim : Tendsto P atTop (𝓝 Q) := by
      refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
      have hE : StronglyMeasurable fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) :=
        (show Continuous fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) by
          fun_prop).stronglyMeasurable
      have hEb (y : ℝ) : ‖Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)‖ ≤ 1 := by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
      have h1 (n : ℕ) : charFun (P n : Measure ℝ) t = ∫ ω, ((Real.exp (g ω) / c : ℝ) : ℂ) *
          Complex.exp (((t * Y n ω : ℝ) : ℂ) * Complex.I) ∂μ := by
        change charFun (ρ.map (Y n)) t = _
        rw [charFun_apply_real, integral_map (hY n).aemeasurable hE.aestronglyMeasurable, hρ,
          integral_tilted]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        beta_reduce
        rw [Complex.real_smul, Complex.ofReal_mul]
      have h2 : charFun (Q : Measure ℝ) t =
          ∫ ω, ((Real.exp (g ω) / c : ℝ) : ℂ) * charFun (κ ω) t ∂μ := by
        change charFun (κ ∘ₘ ρ) t = _
        rw [charFun_apply_real, integral_mixture hE hEb, hρ, integral_tilted]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        beta_reduce
        rw [Complex.real_smul, charFun_apply_real]
      rw [h2]
      exact (h _ hZ _ hZb t).congr fun n => (h1 n).symm
    have h3 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) φ
    have h4 (n : ℕ) : ∫ y, φ y ∂(P n : Measure ℝ) =
        c⁻¹ * ∫ ω, Real.exp (g ω) * φ (Y n ω) ∂μ := by
      change ∫ y, φ y ∂(ρ.map (Y n)) = _
      rw [integral_map (hY n).aemeasurable φ.continuous.stronglyMeasurable.aestronglyMeasurable,
        hρ, integral_tilted, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      beta_reduce
      rw [smul_eq_mul]
      ring
    have h5 : ∫ y, φ y ∂(Q : Measure ℝ) =
        c⁻¹ * ∫ ω, Real.exp (g ω) * ∫ z, φ z ∂κ ω ∂μ := by
      change ∫ y, φ y ∂(κ ∘ₘ ρ) = _
      rw [integral_mixture φ.continuous.stronglyMeasurable φ.norm_coe_le_norm, hρ, integral_tilted,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      beta_reduce
      rw [smul_eq_mul]
      ring
    rw [h5] at h3
    have h6 := (h3.congr h4).const_mul c
    rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul] at h6
    refine h6.congr fun n => ?_
    rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
  intro Z hZ D hD φ
  have hpos (ω : Ω) : 0 < Z ω + D + 1 := by linarith [(abs_le.1 (hD ω)).1]
  have hlog (ω : Ω) : Real.exp (Real.log (Z ω + D + 1)) = Z ω + D + 1 := Real.exp_log (hpos ω)
  have h1 := key (fun ω => Real.log (Z ω + D + 1))
    (Real.measurable_log.comp ((hZ.add_const D).add_const 1)) (D + D + 1)
    (fun ω => by rw [hlog]; linarith [(abs_le.1 (hD ω)).2]) φ
  have h2 := key (fun _ => 0) measurable_const 1 (fun _ => (Real.exp_zero).le) φ
  simp only [hlog, Real.exp_zero, one_mul] at h1 h2
  have h3 := h1.sub (h2.const_mul (D + 1))
  have hsplit {V : Ω → ℝ} (hV : Measurable V) {L : ℝ} (hL : ∀ ω, |V ω| ≤ L) :
      ∫ ω, (Z ω + D + 1) * V ω ∂μ - (D + 1) * ∫ ω, V ω ∂μ = ∫ ω, Z ω * V ω ∂μ := by
    have hVi : Integrable V μ := integrable_of_abs_le hV hL
    have hZi : Integrable (fun ω => (Z ω + D + 1) * V ω) μ :=
      hVi.bdd_mul ((hZ.add_const D).add_const 1).aestronglyMeasurable (c := D + D + 1)
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_pos (hpos ω)]
          linarith [(abs_le.1 (hD ω)).2])
    rw [← integral_const_mul, ← integral_sub hZi (hVi.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  rw [hsplit (hφm φ) (hφi φ)] at h3
  exact h3.congr fun n => hsplit (φ.continuous.measurable.comp (hY n))
    fun ω => φ.norm_coe_le_norm (Y n ω)



theorem StableLimit.tendsto_cond [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {κ : Kernel Ω ℝ}
    [IsMarkovKernel κ] (h : StableLimit μ Y κ) {A : Set Ω} (hA : MeasurableSet A)
    (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ ω, φ (Y n ω) ∂μ[|A]) atTop (𝓝 (∫ ω, ∫ z, φ z ∂κ ω ∂μ[|A])) := by
  have h1 := h (A.indicator 1) (measurable_one.indicator hA) 1 (fun ω => by
    by_cases hω : ω ∈ A <;> simp [hω]) φ
  have h2 (V : Ω → ℝ) : ∫ ω, V ω ∂μ[|A] = (μ A)⁻¹.toReal * ∫ ω, A.indicator 1 ω * V ω ∂μ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ← integral_indicator hA]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [h2]
  exact (h1.const_mul _).congr fun n => (h2 _).symm

 
noncomputable def normalKernel {U : Ω → ℝ} (hU : Measurable U) : Kernel Ω ℝ where
  toFun ω := gaussianReal 0 (U ω).toNNReal
  measurable' := measurable_gaussianReal.comp (measurable_const.prodMk hU.real_toNNReal)

theorem normalKernel_apply {U : Ω → ℝ} (hU : Measurable U) (ω : Ω) :
    normalKernel hU ω = gaussianReal 0 (U ω).toNNReal := rfl

instance {U : Ω → ℝ} (hU : Measurable U) : IsMarkovKernel (normalKernel hU) :=
  ⟨fun ω => by rw [normalKernel_apply]; infer_instance⟩




theorem stableLimit_martingale [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {ψ : ℕ → Ω → ℝ}
    {C : ℝ} (hψ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ψ k)) (hb : ∀ k ω, |ψ k ω| ≤ C)
    (hc : ∀ k, μ[ψ k | ℱ k] =ᵐ[μ] 0) {U : Ω → ℝ} (hU : Measurable U)
    (hs : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ range n, ψ k ω ^ 2) atTop
      (𝓝 (U ω))) :
    StableLimit μ (fun n ω => (∑ k ∈ range n, ψ k ω) / √(n : ℝ)) (normalKernel hU) := by
  refine stableLimit_of_charFun (fun n => ?_) fun Z hZ D hD t => ?_
  · exact (Finset.measurable_fun_sum _ fun k _ =>
      ((hψ k).mono (ℱ.le _)).measurable).div_const _
  · have h1 := tendsto_integral_mul_exp hψ hb hc hU hs hZ hD t
    have h2 (ω : Ω) : charFun (normalKernel hU ω) t =
        ((Real.exp (-(t ^ 2 * max (U ω) 0) / 2) : ℝ) : ℂ) := by
      rw [normalKernel_apply, charFun_gaussianReal, Complex.ofReal_exp]
      congr 1
      have h3 : (((U ω).toNNReal : ℝ≥0) : ℂ) = ((max (U ω) 0 : ℝ) : ℂ) := by
        rw [← Real.coe_toNNReal']
      rw [h3]
      push_cast
      ring
    simp only [h2]
    exact h1

end Stable

end CovarianceLoss.FixedKernel
