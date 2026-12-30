import CovarianceLoss.GaussianInterval.ExponentialWeights
import CovarianceLoss.GaussianInterval.PastOccupation
import CovarianceLoss.ParametricLimit.RealParameter













namespace CovarianceLoss.ParametricLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval
open scoped ENNReal Topology



noncomputable def expLaw : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (expMeasure 1)).map fun q => q.1 * q.2

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

instance : IsMarkovKernel expLaw := Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem expLaw_apply (θ : ℝ) : expLaw θ = (expMeasure 1).map fun w => θ * w := by
  rw [expLaw, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) measurable_prodMk_left]
  rfl

 
theorem expLaw_eq_expMeasure {θ : ℝ} (hθ : 0 < θ) : expLaw θ = expMeasure θ⁻¹ := by
  have := isProbabilityMeasure_expMeasure (inv_pos.2 hθ)
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x => ?_)
  have h1 : (fun w : ℝ => θ * w) ⁻¹' Set.Iic x = Set.Iic (θ⁻¹ * x) := by
    ext w
    rw [Set.mem_preimage, Set.mem_Iic, Set.mem_Iic, inv_mul_eq_div, le_div_iff₀ hθ, mul_comm]
  rw [cdf_eq_real, expLaw_apply, map_measureReal_apply (by fun_prop) measurableSet_Iic, h1,
    ← cdf_eq_real, cdf_expMeasure_eq one_pos, cdf_expMeasure_eq (inv_pos.2 hθ)]
  simp only [one_mul, mul_nonneg_iff_of_pos_left (inv_pos.2 hθ)]

 
noncomputable def expScore (q : ℝ × ℝ) : ℝ := (q.2 - q.1) / q.1 ^ 2

 
theorem hasDerivAt_log_density {θ : ℝ} (hθ : 0 < θ) (y : ℝ) :
    HasDerivAt (fun x => Real.log (x⁻¹ * Real.exp (-(x⁻¹ * y)))) (expScore (θ, y)) θ := by
  have h1 : HasDerivAt (fun x : ℝ => -Real.log x - x⁻¹ * y) (expScore (θ, y)) θ := by
    refine (((Real.hasDerivAt_log hθ.ne').neg).sub
      ((hasDerivAt_inv hθ.ne').mul_const y)).congr_deriv ?_
    unfold expScore
    field_simp
    ring
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hθ] with x hx
  rw [Real.log_mul (inv_pos.2 hx).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  ring

theorem integrable_sub_one_pow (n : ℕ) : Integrable (fun w => (w - 1) ^ n) (expMeasure 1) := by
  simp only [sub_eq_add_neg, add_pow]
  exact integrable_finsetSum _ fun m _ => ((integrable_pow_expMeasure m).mul_const _).mul_const _

 
theorem integral_sub_one_pow (n : ℕ) : ∫ w, (w - 1) ^ n ∂(expMeasure 1) =
    ∑ m ∈ Finset.range (n + 1), m.factorial * (-1 : ℝ) ^ (n - m) * n.choose m := by
  simp only [sub_eq_add_neg, add_pow]
  rw [integral_finsetSum _ fun m _ => ((integrable_pow_expMeasure m).mul_const _).mul_const _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_mul_const, integral_mul_const, integral_pow_expMeasure]

theorem expScore_mul {θ : ℝ} (hθ : 0 < θ) (w : ℝ) : expScore (θ, θ * w) = θ⁻¹ * (w - 1) := by
  unfold expScore
  field_simp

 
theorem information_exponential {θ : ℝ} (hθ : 0 < θ) :
    information expLaw expScore θ = (θ ^ 2)⁻¹ := by
  rw [information, expLaw_apply, integral_map (by fun_prop)
    (by unfold expScore; exact Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [expScore_mul hθ, mul_pow]
  rw [integral_const_mul, integral_sub_one_pow]
  simp [Finset.sum_range_succ, Nat.factorial]

 
theorem isScoreModel_exponential : IsScoreModel expLaw expScore (Set.Ioi 0) 0 9 where
  measurable_score := by
    unfold expScore
    fun_prop
  measurableSet := measurableSet_Ioi
  mean_zero θ hθ := by
    rw [expLaw_apply, integral_map (by fun_prop)
      (by unfold expScore; exact Measurable.aestronglyMeasurable (by fun_prop))]
    simp only [expScore_mul hθ]
    have h1 := integral_sub_one_pow 1
    simp only [pow_one] at h1
    rw [integral_const_mul, h1]
    simp [Finset.sum_range_succ]
  information_pos θ hθ := by
    rw [information_exponential hθ]
    exact inv_pos.2 (pow_pos hθ 2)
  continuousWithinAt θ hθ := by
    have h1 : ContinuousAt (fun x : ℝ => (x ^ 2)⁻¹) θ :=
      (continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (ne_of_gt hθ))
    exact h1.continuousWithinAt.congr (fun _ hx => information_exponential hx)
      (information_exponential hθ)
  nonneg_left := le_rfl
  nonneg_right := by norm_num
  fourth_moment θ hθ := by
    have h0 : (0 : ℝ) < θ := hθ
    have h1 : Measurable fun y => ‖(information expLaw expScore θ)⁻¹ * expScore (θ, y)‖ₑ ^ 4 := by
      unfold expScore
      fun_prop
    have h2 (w : ℝ) : ‖(information expLaw expScore θ)⁻¹ * expScore (θ, θ * w)‖ₑ ^ 4 =
        ENNReal.ofReal (θ ^ 4 * (w - 1) ^ 4) := by
      rw [information_exponential hθ, expScore_mul hθ, enorm_pow_eq_ofReal, Real.norm_eq_abs,
        Even.pow_abs (by decide : Even 4)]
      congr 1
      field_simp
    rw [expLaw_apply, lintegral_map h1 (by fun_prop)]
    simp only [h2]
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_sub_one_pow 4).const_mul _)
      (ae_of_all _ fun w => by positivity), integral_const_mul, integral_sub_one_pow]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp [Finset.sum_range_succ, Nat.factorial, Nat.choose]
    ring



theorem stays_exponential : isScoreModel_exponential.model.Stays (Set.Ioi 0) harmonicStep := by
  intro k θ hθ
  have h0 : (0 : ℝ) < θ := hθ
  have h1 : harmonicStep k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [k.cast_nonneg (α := ℝ)])
  change ∀ᵐ y ∂(expLaw θ), 0 < θ + harmonicStep k *
    ((information expLaw expScore θ)⁻¹ * expScore (θ, y))
  have h2 : Measurable fun y => θ + harmonicStep k *
      ((information expLaw expScore θ)⁻¹ * expScore (θ, y)) := by
    unfold expScore
    fun_prop
  rw [expLaw_apply]
  refine (ae_map_iff (by fun_prop) (measurableSet_lt measurable_const h2)).2 ?_
  filter_upwards [ae_pos_expMeasure] with w hw
  rw [information_exponential hθ, expScore_mul hθ, inv_inv]
  have h3 : θ + harmonicStep k * (θ ^ 2 * (θ⁻¹ * (w - 1))) =
      θ * ((1 - harmonicStep k) + harmonicStep k * w) := by
    field_simp
    ring
  rw [h3]
  have h4 := harmonicStep_pos k
  exact mul_pos h0 (by nlinarith [mul_pos h4 hw])




theorem tendsto_coverage_exponential {θs : ℝ} (hθ : 0 < θs) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => expLaw θs) {ω | θs ∈ equalTailed
      (isScoreModel_exponential.model.posterior (laterSteps harmonicStep n)
        (empMean id n (samplePrefix n ω))) β}) atTop (𝓝 (ENNReal.ofReal (1 - β))) := by
  have h1 : MemLp (id : ℝ → ℝ) 2 (expLaw θs) := by
    rw [expLaw_apply, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    simp only [Function.comp_apply, id_eq, mul_pow]
    exact (integrable_pow_expMeasure 2).const_mul _
  have h2 : ∫ y, id y ∂(expLaw θs) = θs := by
    have h5 := integral_pow_expMeasure 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h5
    rw [expLaw_apply, integral_map (by fun_prop) aestronglyMeasurable_id]
    simp only [id_eq]
    rw [integral_const_mul, h5, mul_one]
  have h3 : Var[id; expLaw θs] = (information expLaw expScore θs)⁻¹ := by
    rw [information_exponential hθ, inv_inv, variance_eq_integral measurable_id.aemeasurable, h2,
      expLaw_apply, integral_map (by fun_prop) (by fun_prop)]
    have h5 (w : ℝ) : (id (θs * w) - θs) ^ 2 = θs ^ 2 * (w - 1) ^ 2 := by
      simp only [id_eq]
      ring
    simp only [h5]
    rw [integral_const_mul, integral_sub_one_pow]
    simp [Finset.sum_range_succ, Nat.factorial]
  have h4 := tendstoInDistribution_empMean (P := expLaw θs) measurable_id h1
    (ν := gaussianReal 0 (information expLaw expScore θs)⁻¹.toNNReal) (Z := id)
    (by rw [h3]; exact HasLaw.id)
  rw [h2] at h4
  refine isScoreModel_exponential.tendsto_coverage_nominal isScale_harmonicStep_sqrt ?_
    stays_exponential hθ ?_ h4 hβ
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  · have h5 : ∀ᵐ y ∂(expLaw θs), 0 < y := by
      rw [expLaw_apply]
      refine (ae_map_iff (by fun_prop) (measurableSet_lt measurable_const measurable_id)).2 ?_
      filter_upwards [ae_pos_expMeasure] with w hw
      exact mul_pos hθ hw
    have h6 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => expLaw θs), ∀ i, 0 < ω i :=
      ae_all_iff.2 fun i =>
        (measurePreserving_eval_infinitePi (fun _ : ℕ => expLaw θs) i).quasiMeasurePreserving.ae h5
    filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards [h6] with ω hω
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hn))
      (Finset.sum_pos (fun (i : Fin n) _ => hω i) Finset.univ_nonempty)

end CovarianceLoss.ParametricLimit
