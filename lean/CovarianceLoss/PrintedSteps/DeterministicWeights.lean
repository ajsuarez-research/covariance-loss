import CovarianceLoss.GaussianInterval.CenteringBound
import CovarianceLoss.GaussianInterval.TriggerVariance
import CovarianceLoss.PrintedSteps.RefreshCentering
import CovarianceLoss.SpectralCollapse.StepSamplingLimit
import Mathlib.Analysis.SumIntegralComparisons


















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Finset Asymptotics
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open CovarianceLoss.SpectralCollapse
open scoped Topology

universe u

section ObservationWeights

 
theorem sum_mul_prod_Ico (x : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, x k * ∏ j ∈ Ico (k + 1) n, (1 - x j) = 1 - ∏ i ∈ range n, (1 - x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ k ∈ range n, x k * ∏ j ∈ Ico (k + 1) (n + 1), (1 - x j) =
        (1 - x n) * ∑ k ∈ range n, x k * ∏ j ∈ Ico (k + 1) n, (1 - x j) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [prod_Ico_succ_top (Nat.succ_le_of_lt (mem_range.1 hk))]
      ring
    rw [sum_range_succ, h1, ih, Ico_self, prod_empty, prod_range_succ]
    ring

variable {E : Type u}

private theorem empMean_samplePrefix (f : E → ℝ) (n : ℕ) :
    (fun ω : ℕ → E => empMean f n (samplePrefix n ω)) = fun ω =>
      (n : ℝ)⁻¹ * ∑ j ∈ range n, f (ω j) := by
  funext ω
  rw [empMean, sum_range]
  rfl

variable [MeasurableSpace E] (w : StepWeights) (Q₀ P : Measure E) [IsProbabilityMeasure P]
  {f : E → ℝ}

 
theorem covariance_observations (hf : Measurable f) (hi : MemLp f 2 P) (i j : ℕ) :
    cov[fun ω : ℕ → E => f (ω i), fun ω : ℕ → E => f (ω j); Measure.infinitePi fun _ : ℕ => P] =
      if i = j then Var[f; P] else 0 := by
  split_ifs with h
  · subst h
    have hm := measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
    rw [covariance_self (StepWeights.memLp_next P hi i).aestronglyMeasurable.aemeasurable]
    exact hm.variance_fun_comp hi.aestronglyMeasurable.aemeasurable
  · exact ((iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ : ℕ => f)
      fun _ => hf).indepFun h).covariance_eq_zero (StepWeights.memLp_next P hi i)
        (StepWeights.memLp_next P hi j)



theorem mul_covariance_sampleMean_empMean (hf : StronglyMeasurable f) (h0 : Integrable f Q₀)
    (hi : MemLp f 2 P) {n : ℕ} (hn : 0 < n) :
    n * cov[w.sampleMean Q₀ f n, fun ω => empMean f n (samplePrefix n ω);
      Measure.infinitePi fun _ : ℕ => P] = Var[f; P] * ∑ i ∈ range n, w.drawWeight n i := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hL (i : ℕ) := StepWeights.memLp_next P hi i
  have h1 : w.sampleMean Q₀ f n = fun ω => ∑ i ∈ range n, w.drawWeight n i * f (ω i) +
      w.biasFactor n * ∫ z, f z ∂Q₀ := by
    funext ω
    have h2 := w.sampleMean_sub_eq Q₀ hf h0 0 n ω
    simp only [sub_zero, smul_eq_mul] at h2
    rw [h2, add_comm]
  have hS (c : ℕ → ℝ) : MemLp (fun ω : ℕ → E => ∑ i ∈ range n, c i * f (ω i)) 2
      (Measure.infinitePi fun _ : ℕ => P) := memLp_finsetSum _ fun i _ => (hL i).const_mul _
  rw [h1, empMean_samplePrefix, covariance_add_const_left ((hS _).integrable one_le_two),
    covariance_const_mul_right, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]
  have h3 := covariance_fun_sum_fun_sum' (μ := Measure.infinitePi fun _ : ℕ => P) (s := range n)
    (t := range n) (X := fun i (ω : ℕ → E) => w.drawWeight n i * f (ω i))
    (Y := fun j (ω : ℕ → E) => f (ω j)) (fun i _ => (hL i).const_mul _) fun j _ => hL j
  rw [h3, mul_sum]
  refine sum_congr rfl fun i hi' => ?_
  simp only [covariance_const_mul_left, covariance_observations P hf.measurable hi, mul_ite,
    mul_zero]
  rw [sum_ite_eq, ite_eq_left hi', mul_comm]



noncomputable def gainWeight (a c : ℝ) (n i : ℕ) : ℝ :=
  c / (a + i + 1) * ∏ k ∈ Ico (i + 1) n, (1 - c / (a + k + 1))

 
theorem sum_gainWeight (a c : ℝ) (n : ℕ) :
    ∑ i ∈ range n, gainWeight a c n i = 1 - ∏ i ∈ range n, (1 - c / (a + i + 1)) :=
  sum_mul_prod_Ico (fun i => c / (a + i + 1)) n

 
theorem tendsto_sum_gainWeight {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hc1 : c ≤ a + 1) :
    Tendsto (fun n => ∑ i ∈ range n, gainWeight a c n i) atTop (𝓝 1) := by
  have h1 : Tendsto (StepWeights.gain hc.le hc1).biasFactor atTop (𝓝 0) := by
    have h2 := (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
    exact (StepWeights.biasFactor_isBigO ha hc.le
      (StepWeights.gain_apply hc.le hc1)).trans_tendsto h2
  have h3 := h1.const_sub 1
  rw [sub_zero] at h3
  refine h3.congr fun n => ?_
  rw [sum_gainWeight]
  rfl

end ObservationWeights

section ConstantRefresh

variable {E : Type u} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P] {f : E → ℝ}
  {a u : ℝ} (ha : 0 < a) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)

 
noncomputable def refreshForecast (f : E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  ∫ y, f y ∂((constantRefresh P ha.le hu0 hu1).opinion n (samplePrefix n ω))

private noncomputable def refreshSteps : StepWeights :=
  StepWeights.ofRefresh ha.le (fun _ => u) (fun _ => hu0) fun _ => hu1

private theorem refreshSteps_apply (i : ℕ) :
    refreshSteps ha hu0 hu1 i = (1 - u) / (a + i + 1) := rfl

private theorem drawWeight_refreshSteps (n i : ℕ) :
    (refreshSteps ha hu0 hu1).drawWeight n i = gainWeight a (1 - u) n i := rfl

private theorem refreshForecast_eq (f : E → ℝ) (n : ℕ) :
    refreshForecast P ha hu0 hu1 f n = (refreshSteps ha hu0 hu1).sampleMean P f n := by
  funext ω
  rw [refreshForecast, constantRefresh, StepWeights.opinion_ofRefresh]
  rfl

private theorem memLp_refreshForecast (hf : StronglyMeasurable f) (hi : MemLp f 2 P) (n : ℕ) :
    MemLp (refreshForecast P ha hu0 hu1 f n) 2 (Measure.infinitePi fun _ : ℕ => P) := by
  rw [refreshForecast_eq]
  exact StepWeights.memLp_sampleMean _ P P hf (hi.integrable one_le_two) hi n



theorem refreshForecast_sub_eq (hf : StronglyMeasurable f) (hi : Integrable f P) (n : ℕ)
    (ω : ℕ → E) :
    refreshForecast P ha hu0 hu1 f n ω - ∫ y, f y ∂P =
      ∑ i ∈ range n, gainWeight a (1 - u) n i * (f (ω i) - ∫ y, f y ∂P) := by
  rw [refreshForecast_eq, StepWeights.sampleMean_sub_eq _ P hf hi, sub_self, smul_zero, zero_add]
  rfl

 
theorem mul_covariance_refreshForecast (hf : StronglyMeasurable f) (hi : MemLp f 2 P) {n : ℕ}
    (hn : 0 < n) :
    n * cov[refreshForecast P ha hu0 hu1 f n, fun ω => empMean f n (samplePrefix n ω);
      Measure.infinitePi fun _ : ℕ => P] =
        Var[f; P] * ∑ i ∈ range n, gainWeight a (1 - u) n i := by
  rw [refreshForecast_eq,
    mul_covariance_sampleMean_empMean _ P P hf (hi.integrable one_le_two) hi hn]
  simp only [drawWeight_refreshSteps]

 
theorem tendsto_mul_covariance_refreshForecast (hu : u < 1) (hf : StronglyMeasurable f)
    (hi : MemLp f 2 P) :
    Tendsto (fun n : ℕ => n * cov[refreshForecast P ha hu0 hu1 f n,
      fun ω => empMean f n (samplePrefix n ω); Measure.infinitePi fun _ : ℕ => P]) atTop
        (𝓝 Var[f; P]) := by
  have h1 := (tendsto_sum_gainWeight ha.le (by linarith : 0 < 1 - u)
    (by linarith)).const_mul Var[f; P]
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (mul_covariance_refreshForecast P ha hu0 hu1 hf hi hn).symm

 
theorem tendsto_mul_variance_refreshForecast (hu : u < 1 / 2) (hf : StronglyMeasurable f)
    (hi : MemLp f 2 P) :
    Tendsto (fun n : ℕ => n * Var[refreshForecast P ha hu0 hu1 f n;
      Measure.infinitePi fun _ : ℕ => P]) atTop
        (𝓝 (Var[f; P] * (1 - u) ^ 2 / (1 - 2 * u))) := by
  have h1 := (StepWeights.tendsto_mul_sampleFactor_gain ha (by linarith : 1 / 2 < 1 - u)
    (refreshSteps_apply ha hu0 hu1)).mul_const Var[f; P]
  have h2 : (1 - u) ^ 2 / (2 * (1 - u) - 1) * Var[f; P] =
      Var[f; P] * (1 - u) ^ 2 / (1 - 2 * u) := by
    rw [show 2 * (1 - u) - 1 = 1 - 2 * u by ring]
    ring
  rw [h2] at h1
  refine h1.congr fun n => ?_
  rw [← featureVariance_eq_variance (memLp_refreshForecast P ha hu0 hu1 hf hi n),
    refreshForecast_eq,
    StepWeights.featureVariance_sampleMean _ P P hf (hi.integrable one_le_two) hi,
    featureVariance_eq_variance hi, mul_assoc]



theorem tendsto_mul_integral_refreshForecast_sub_sq (hu : u < 1 / 2) (hf : StronglyMeasurable f)
    (hi : MemLp f 2 P) :
    Tendsto (fun n : ℕ => n * ∫ ω, (refreshForecast P ha hu0 hu1 f n ω -
      empMean f n (samplePrefix n ω)) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
        (𝓝 (Var[f; P] * u ^ 2 / (1 - 2 * u))) := by
  have hL (n : ℕ) := memLp_refreshForecast P ha hu0 hu1 hf hi n
  have hE (n : ℕ) : MemLp (fun ω : ℕ → E => empMean f n (samplePrefix n ω)) 2
      (Measure.infinitePi fun _ : ℕ => P) := by
    rw [empMean_samplePrefix]
    exact (memLp_finsetSum _ fun i _ => StepWeights.memLp_next P hi i).const_mul _
  have hu' : 1 - 2 * u ≠ 0 := by linarith
  have h1 := ((tendsto_mul_variance_refreshForecast P ha hu0 hu1 hu hf hi).sub
    ((tendsto_mul_covariance_refreshForecast P ha hu0 hu1 (by linarith) hf hi).const_mul
      2)).add_const Var[f; P]
  have h2 : Var[f; P] * (1 - u) ^ 2 / (1 - 2 * u) - 2 * Var[f; P] + Var[f; P] =
      Var[f; P] * u ^ 2 / (1 - 2 * u) := by
    rw [eq_div_iff hu', add_mul, sub_mul, div_mul_cancel₀ _ hu']
    ring
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h3 : ∫ ω, refreshForecast P ha hu0 hu1 f n ω ∂(Measure.infinitePi fun _ : ℕ => P) =
      ∫ y, f y ∂P := by
    rw [refreshForecast_eq, StepWeights.integral_sampleMean _ P P hf (hi.integrable one_le_two) hi,
      sub_self, smul_zero, add_zero]
  have h4 : ∫ ω : ℕ → E, empMean f n (samplePrefix n ω) ∂(Measure.infinitePi fun _ : ℕ => P) =
      ∫ y, f y ∂P := by
    rw [empMean_samplePrefix, integral_const_mul, integral_finsetSum _ fun i _ =>
      (StepWeights.memLp_next P hi i).integrable one_le_two]
    simp only [StepWeights.integral_next_feature P hi, sum_const, card_range, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hn']
  have h5 : ∫ ω, (refreshForecast P ha hu0 hu1 f n - fun ω : ℕ → E =>
      empMean f n (samplePrefix n ω)) ω ∂(Measure.infinitePi fun _ : ℕ => P) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub ((hL n).integrable one_le_two) ((hE n).integrable one_le_two), h3, h4,
      sub_self]
  have h6 := variance_of_integral_eq_zero ((hL n).sub (hE n)).aestronglyMeasurable.aemeasurable h5
  rw [variance_sub (hL n) (hE n), variance_empMean_samplePrefix hf.measurable hi] at h6
  simp only [Pi.sub_apply] at h6
  rw [← h6]
  field_simp

end ConstantRefresh

section Estimates




theorem convexOn_sub_one_mul_exp {t : ℝ} (ht : 1 ≤ t) :
    ConvexOn ℝ (Set.Icc 0 1) fun ρ : ℝ => (t - 1) * Real.exp (ρ / t) := by
  have h1 : ConvexOn ℝ Set.univ fun ρ : ℝ => Real.exp (ρ / t) := by
    have h2 := convexOn_exp.comp_linearMap ((t⁻¹ : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    simpa [Function.comp_def, div_eq_inv_mul] using h2
  exact (h1.smul (sub_nonneg.2 ht)).subset (Set.subset_univ _) (convex_Icc 0 1)

 
theorem sum_rpow_neg_half_le_integral {N j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j) :
    ∑ i ∈ Ico N j, (i : ℝ) ^ (-(1 / 2) : ℝ) ≤ ∫ x in (0 : ℝ)..(j - 1), x ^ (-(1 / 2) : ℝ) ∧
      ∫ x in (0 : ℝ)..(j - 1), x ^ (-(1 / 2) : ℝ) = 2 * √(j - 1) := by
  have hj' : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
  constructor
  · have h1 := AntitoneOn.sum_le_integral_of_integrableOn (x₀ := 0) (a := j - 1)
      (f := fun x : ℝ => x ^ (-(1 / 2) : ℝ))
      ((Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num)).mono fun x hx => hx.1)
      (by
        rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    simp only [zero_add, hj'] at h1
    refine le_trans ?_ h1
    have h2 : ∑ i ∈ range (j - 1), ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) =
        ∑ i ∈ Ico 1 j, (i : ℝ) ^ (-(1 / 2) : ℝ) := by
      rw [sum_Ico_eq_sum_range]
      exact sum_congr rfl fun i _ => by rw [add_comm]
    rw [h2]
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left hN) fun i _ _ => by positivity
  · rw [integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
    norm_num
    ring

end Estimates

section Critical

variable {w : StepWeights} {a : ℝ}

 
theorem critical_sampleFactor_le (ha : 0 ≤ a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1)) (n : ℕ) :
    (a + n) * w.sampleFactor n ≤ 1 / 2 * (1 + Real.log n) := by
  have h1 := StepWeights.critical_sum ha hw n
  have h2 := sum_le_one_add_log ha n
  have h3 : ∑ i ∈ range n, w.sampleFactor i * (a + i + 1)⁻¹ ≤ ∑ i ∈ range n, (a + i + 1)⁻¹ :=
    sum_le_sum fun i _ => mul_le_of_le_one_left (by positivity) (w.sampleFactor_mem i).2
  linarith

 
theorem critical_isBigO (ha : 0 ≤ a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1)) :
    (fun i : ℕ => w.sampleFactor i) =O[atTop] fun i : ℕ => Real.log i / i := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hn'
  have h2 := critical_sampleFactor_le ha hw n
  have h3 := (w.sampleFactor_mem n).1
  rw [one_mul, Real.norm_of_nonneg h3, Real.norm_of_nonneg (by positivity),
    le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg ha h3]

 
theorem critical_summable (ha : 0 ≤ a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1)) :
    Summable fun i : ℕ => w.sampleFactor i / (a + i + 1) := by
  have h1 : (fun i : ℕ => Real.log i) =O[atTop] fun i : ℕ => (i : ℝ) ^ (1 / 2 : ℝ) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop).isBigO
  have h2 : (fun i : ℕ => (a + i + 1 : ℝ)⁻¹) =O[atTop] fun i : ℕ => (i : ℝ)⁻¹ := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ hn' (by linarith)
  have h3 := ((critical_isBigO ha hw).trans
    (h1.mul (isBigO_refl (fun i : ℕ => (i : ℝ)⁻¹) _))).mul h2
  refine summable_of_isBigO_nat (g := fun i : ℕ => (i : ℝ) ^ (-(3 / 2) : ℝ))
    (Real.summable_nat_rpow.2 (by norm_num)) ?_
  refine h3.congr' ?_ ?_
  · exact Eventually.of_forall fun i => (div_eq_mul_inv _ _).symm
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn', ← Real.rpow_add hn']
    norm_num

 
theorem critical_log_isBigO (ha : 0 ≤ a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1)) :
    (fun n : ℕ => (a + n) * w.sampleFactor n - 1 / 4 * Real.log n) =O[atTop]
      fun _ : ℕ => (1 : ℝ) := by
  set S := ∑' i : ℕ, w.sampleFactor i / (a + i + 1) with hS
  refine IsBigO.of_bound (1 / 4 * Real.log (a + 1) + 1 / 4 + 1 / 4 * S) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 (i : ℕ) : 0 ≤ w.sampleFactor i / (a + i + 1) :=
    div_nonneg (w.sampleFactor_mem i).1 (by positivity)
  have h1 := StepWeights.critical_sum ha hw n
  have h2 : ∑ i ∈ range n, w.sampleFactor i * (a + i + 1)⁻¹ ≤ S :=
    (critical_summable ha hw).sum_le_tsum _ fun i _ => h0 i
  have h3 : 0 ≤ ∑ i ∈ range n, w.sampleFactor i * (a + i + 1)⁻¹ := sum_nonneg fun i _ => h0 i
  have h4 := log_sub_log_le_sum ha n
  have h5 := sum_le_one_add_log ha n
  have h6 : Real.log n ≤ Real.log (a + n + 1) := Real.log_le_log hn' (by linarith)
  have h7 : 0 ≤ Real.log (a + 1) := Real.log_nonneg (by linarith)
  rw [norm_one, mul_one, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

 
theorem critical_tailFactor_isBigO (ha : 0 ≤ a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1)) :
    (fun n : ℕ => n * w.tailFactor n - 1 / 4) =O[atTop] fun n : ℕ => (n : ℝ)⁻¹ := by
  refine IsBigO.of_bound ((1 / 2) ^ 2 * (a + 1) + (1 / 2) ^ 4) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h1 := StepWeights.abs_mul_tailFactor_sub_sq_le ha hw hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
  norm_num at h1 ⊢
  exact h1

end Critical

end CovarianceLoss.PrintedSteps
