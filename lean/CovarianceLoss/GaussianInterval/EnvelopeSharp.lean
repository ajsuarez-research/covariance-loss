import CovarianceLoss.GaussianInterval.CovarianceRetention
import CovarianceLoss.GaussianInterval.EnvelopeSchedule
import CovarianceLoss.GaussianInterval.PastOccupation
import CovarianceLoss.HorizonIdentity
import CovarianceLoss.HorizonSplit
import CovarianceLoss.Intervention.MetropolisFreeze











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath CovarianceLoss.Intervention
open scoped ENNReal Topology

universe u

section TwoStates

 
def signValue (B : ℝ) (y : Bool) : ℝ := if y then B else -B

theorem signValue_not (B : ℝ) (y : Bool) : signValue B (!y) = -signValue B y := by
  cases y <;> simp [signValue]

theorem norm_signValue {B : ℝ} (hB : 0 ≤ B) (y : Bool) : ‖signValue B y‖ = B := by
  cases y <;> simp [signValue, abs_of_nonneg hB]

theorem stronglyMeasurable_signValue (B : ℝ) : StronglyMeasurable (signValue B) :=
  (measurable_of_countable _).stronglyMeasurable

theorem integral_signValue (q : Measure Bool) [IsProbabilityMeasure q] (B : ℝ) :
    ∫ y, signValue B y ∂q = B * (q.real {true} - q.real {false}) := by
  rw [integral_fintype .of_finite, Fintype.sum_bool]
  simp only [signValue, smul_eq_mul, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem real_true_add_real_false (q : Measure Bool) [IsProbabilityMeasure q] :
    q.real {true} + q.real {false} = 1 := by
  have h := integral_fintype (μ := q) (f := fun _ : Bool => (1 : ℝ)) .of_finite
  rw [Fintype.sum_bool, integral_const, probReal_univ] at h
  simpa using h.symm

 
theorem mul_swap_real (q : Measure Bool) [IsProbabilityMeasure q] (y : Bool) :
    q.real {y} * (metropolisKernel swapProposal q y).real {!y} =
      min (q.real {y}) (q.real {!y}) := by
  rcases eq_or_ne (q.real {y}) 0 with h | h
  · rw [h, zero_mul, min_eq_left measureReal_nonneg]
  · have h1 : (swapProposal y).real {!y} = 1 := by
      rw [swapProposal, Kernel.deterministic_apply, measureReal_def,
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp
    rw [metropolisKernel_real_of_ne swap_loses_nothing.{0}.1 (by cases y <;> simp) h, h1, one_mul,
      mul_min_of_nonneg _ _ measureReal_nonneg, mul_one, mul_div_cancel₀ _ h]

 
theorem le_kernelLoss_swap {q : Measure Bool} [IsProbabilityMeasure q] {u B : ℝ} (h0 : 0 ≤ u)
    (h1 : u ≤ 1 / 2) (hB : 0 ≤ B) {K : Kernel Bool Bool} [IsMarkovKernel K]
    (hK : ∀ y, K y = ENNReal.ofReal (1 - u) • Measure.dirac y +
      ENNReal.ofReal u • metropolisKernel swapProposal q y) :
    refreshGain u * (B ^ 2 - B * |∫ y, signValue B y ∂q|) ≤ kernelLoss q K (signValue B) := by
  have hK1 : K ∘ₘ q = q := comp_eq_of_mixture (metropolisKernel swapProposal q) h0 (by linarith)
    (comp_metropolisKernel swapProposal q) hK
  set A : Bool → ℝ := fun y => (metropolisKernel swapProposal q y).real {!y} with hA
  have hA0 (y : Bool) : 0 ≤ A y := measureReal_nonneg
  have hA1 (y : Bool) : A y ≤ 1 := measureReal_le_one
  have hM (y : Bool) : ∫ z, signValue B z ∂(metropolisKernel swapProposal q y) =
      signValue B y * (1 - 2 * A y) := by
    have h2 := real_true_add_real_false (metropolisKernel swapProposal q y)
    rw [integral_signValue]
    cases y
    · simp only [hA, signValue, Bool.not_false, Bool.false_eq_true, ite_false]
      linear_combination (-B) * h2
    · simp only [hA, signValue, Bool.not_true, ite_true]
      linear_combination B * h2
  have hKΦ (y : Bool) : ∫ z, signValue B z ∂(K y) = signValue B y * (1 - 2 * u * A y) := by
    rw [hK y, integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
      (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, integral_dirac, hM, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]
    ring
  have h3 := (invariant_variance hK1 (Φ := signValue B) .of_discrete).2.2.1
  have h4 : kernelLoss q K (signValue B) =
      ∑ y, q.real {y} * (B ^ 2 * (4 * u * A y * (1 - u * A y))) := by
    rw [h3, featureVariance, featureVariance, invariant_average hK1 .of_finite,
      sub_sub_sub_cancel_right, integral_fintype .of_finite, integral_fintype .of_finite,
      ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [hKΦ, norm_mul, norm_signValue hB, mul_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul,
      smul_eq_mul]
    ring
  have h5 (y : Bool) : B ^ 2 * (4 * u * (1 - u)) * min (q.real {y}) (q.real {!y}) ≤
      q.real {y} * (B ^ 2 * (4 * u * A y * (1 - u * A y))) := by
    have h6 : 1 - u ≤ 1 - u * A y := by nlinarith [hA1 y]
    have h7 : 0 ≤ q.real {y} * A y * (B ^ 2 * (4 * u)) :=
      mul_nonneg (mul_nonneg measureReal_nonneg (hA0 y)) (by positivity)
    rw [← mul_swap_real q y]
    change B ^ 2 * (4 * u * (1 - u)) * (q.real {y} * A y) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left h6 h7]
  have h8 := sum_le_sum fun y (_ : y ∈ (univ : Finset Bool)) => h5 y
  rw [← h4, Fintype.sum_bool] at h8
  simp only [Bool.not_true, Bool.not_false] at h8
  have h9 : refreshGain u = 4 * u * (1 - u) := by
    rw [refreshGain, max_eq_left (by linarith)]
    ring
  have h10 : min (q.real {true}) (q.real {false}) =
      (1 - |q.real {true} - q.real {false}|) / 2 := by
    rw [min_def]
    have h11 := real_true_add_real_false q
    split_ifs with h12
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  rw [min_comm (q.real {false}), h10] at h8
  rw [integral_signValue, abs_mul, abs_of_nonneg hB, h9]
  linarith

end TwoStates

section MeanSize

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}



theorem HarmonicRule.integral_abs_mean_le (R : HarmonicRule E a) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) {Φ : E → ℝ} (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (h0 : ∫ y, Φ y ∂(R.opinion n x) = 0) (k : ℕ) :
    ∫ z, |∫ y, Φ y ∂(R.future n k z)| ∂((continuation (R.future n) x).map (withStart x k)) ≤
      B / √(a + n + 1) := by
  have hi := memLp_two_of_norm_le hΦ hB (R.opinion n x)
  have h1 := R.continuation_horizon_balance ha n x hΦ hi k
  set P := (continuation (R.future n) x).map (withStart x k) with hP
  have hPp : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_withStart x k).aemeasurable).2 inferInstance
  set X := fun z => ∫ y, Φ y ∂(R.future n k z) with hX
  obtain ⟨h2, -, h3, -⟩ := mixture_featureVariance (R.continuation_forecast_mixture ha n x k) hi
  rw [h0] at h3
  have h4 : 0 ≤ ∑ i ∈ range k, (∫ z, R.stepDeficit Φ n i z
      ∂((continuation (R.future n) x).map (withStart x i))) /
        ((a + n + i + 1) * (a + n + i + 2)) :=
    sum_nonneg fun i _ => div_nonneg
      (integral_nonneg fun z => stepDeficit_nonneg R hΦ hB n i z) (by positivity)
  have h5 := featureVariance_le hB (R.opinion n x)
  have hs : 0 < a + n := by positivity
  have h6 : featureVariance P X ≤ B ^ 2 / (a + n + 1) := by
    have h7 : (a + n + k) / (a + n + k + 1) * featureVariance P X ≤
        featureVariance (R.opinion n x) Φ * (1 / (a + n + 1) - 1 / (a + n + k + 1)) := by
      refine le_trans (le_of_eq h1) ?_
      rw [mul_sub, mul_one_div, mul_one_div]
      linarith
    have h8 : 1 / (a + n + 1) - 1 / (a + n + k + 1) =
        (a + n + k) / (a + n + k + 1) * (k / ((a + n + 1) * (a + n + k))) := by
      field_simp
      ring
    rw [h8, mul_left_comm] at h7
    have h9 := le_of_mul_le_mul_left h7 (by positivity)
    have h10 : (k : ℝ) / ((a + n + 1) * (a + n + k)) ≤ 1 / (a + n + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc featureVariance P X
        ≤ featureVariance (R.opinion n x) Φ * (k / ((a + n + 1) * (a + n + k))) := h9
      _ ≤ B ^ 2 * (1 / (a + n + 1)) := mul_le_mul h5 h10 (by positivity) (sq_nonneg B)
      _ = _ := by ring
  have h11 : featureVariance P X = ∫ z, ‖X z‖ ^ 2 ∂P := by
    rw [featureVariance, h3, norm_zero]
    ring
  have h12 : (∫ z, |X z| ∂P) ^ 2 ≤ ∫ z, ‖X z‖ ^ 2 ∂P := by
    have h13 : MemLp (fun z => |X z|) 2 P := h2.norm
    have h14 : 0 ≤ featureVariance P fun z => |X z| := by
      rw [featureVariance_eq h13]
      exact integral_nonneg fun _ => sq_nonneg _
    rw [featureVariance] at h14
    simp only [Real.norm_eq_abs, abs_abs, sq_abs] at h14 ⊢
    linarith
  rw [← Real.sqrt_sq hB0, ← Real.sqrt_div (sq_nonneg B)]
  exact Real.le_sqrt_of_sq_le (h12.trans (h11 ▸ h6))

end MeanSize

section Rule

variable {a : ℝ} (ha : 0 ≤ a) (w : Weights Bool)



noncomputable def swapRule : HarmonicRule Bool a :=
  (Policy.mix w (Policy.hastings fun n => constProposal swapProposal (Fin n → Bool))).rule
    fairCoin ha

 
noncomputable def swapMixture : Mixture (swapRule ha w) :=
  Policy.mixture w (Policy.hastings fun n => constProposal swapProposal (Fin n → Bool)) fairCoin ha

theorem swapRule_smoothing (n : ℕ) (x : Fin n → Bool) (y : Bool) :
    (swapRule ha w).smoothing n (x, y) = ENNReal.ofReal (1 - w.toFun n x) • Measure.dirac y +
      ENNReal.ofReal (w.toFun n x) •
        metropolisKernel swapProposal ((swapRule ha w).opinion n x) y := by
  refine ((swapMixture ha w).smoothing_eq n x y).trans ?_
  rw [← hastings_constProposal swapProposal ((swapRule ha w).opinion n) x y]
  rfl

theorem le_stepDeficit_swapRule {B : ℝ} (hB : 0 ≤ B) (n k : ℕ)
    (z : History (Fin n → Bool) Bool k) (h : w.toFun (n + k) (Fin.append z.1 z.2) ≤ 1 / 2) :
    refreshGain (w.toFun (n + k) (Fin.append z.1 z.2)) *
        (B ^ 2 - B * |∫ y, signValue B y ∂((swapRule ha w).future n k z)|) ≤
      (swapRule ha w).stepDeficit (signValue B) n k z :=
  le_kernelLoss_swap (q := (swapRule ha w).opinion (n + k) (Fin.append z.1 z.2))
    (K := ((swapRule ha w).smoothing (n + k)).sectR (Fin.append z.1 z.2)) (w.nonneg _ _) h hB
    fun y => by
      rw [Kernel.sectR_apply]
      exact swapRule_smoothing ha w _ _ _

end Rule

section LowerBound

variable {a : ℝ} (ha : 0 < a)

 
noncomputable def halfWeights (v : ℕ → ℝ) (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Weights Bool :=
  Weights.const v (fun i => (hv i).1) fun i => (hv i).2.trans (by norm_num)

 
theorem le_featureLoss_swapRule {B : ℝ} (hB : 0 ≤ B) {v : ℕ → ℝ}
    (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) (1 / 2)) (n : ℕ) (x : Fin n → Bool)
    (hx : ∫ y, signValue B y ∂((swapRule ha.le (halfWeights v hv)).opinion n x) = 0) (N : ℕ) :
    n * (B ^ 2 * (1 - 1 / √(a + n + 1)) * ∑ k ∈ range N,
        refreshGain (v (n + k)) / ((a + n + k + 1) * (a + n + k + 2))) ≤
      (swapRule ha.le (halfWeights v hv)).featureLoss (signValue B) n x := by
  set R := swapRule ha.le (halfWeights v hv) with hR
  have hΦ := stronglyMeasurable_signValue B
  have hb (y : Bool) : ‖signValue B y‖ ≤ B := (norm_signValue hB y).le
  have hi := memLp_two_of_norm_le hΦ hb (R.opinion n x)
  refine le_trans ?_ (R.prefixLoss_le ha n x hΦ hi N)
  change _ ≤ (n : ℝ) * ∑ k ∈ range N, (∫ z, R.stepDeficit (signValue B) n k z
    ∂((continuation (R.future n) x).map (withStart x k))) / ((a + n + k + 1) * (a + n + k + 2))
  rw [mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg n)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 := R.integral_abs_mean_le ha n x hΦ hB hb hx k
  set P := (continuation (R.future n) x).map (withStart x k)
  have hPp : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_withStart x k).aemeasurable).2 inferInstance
  have h2 : Integrable (fun z => |∫ y, signValue B y ∂(R.future n k z)|) P := by
    refine Integrable.of_bound (hΦ.integral_kernel (κ := R.future n k)).norm.aestronglyMeasurable B
      (ae_of_all _ fun z => ?_)
    have h3 := norm_integral_le_of_norm_le_const (μ := R.future n k z) (ae_of_all _ hb)
    rwa [probReal_univ, mul_one, ← norm_norm] at h3
  have h3 : ∫ z, refreshGain (v (n + k)) *
      (B ^ 2 - B * |∫ y, signValue B y ∂(R.future n k z)|) ∂P ≤
        ∫ z, R.stepDeficit (signValue B) n k z ∂P :=
    integral_mono (((integrable_const _).sub (h2.const_mul B)).const_mul _)
      (R.integrable_stepDeficit ha n x k hΦ hi) fun z =>
        le_stepDeficit_swapRule ha.le (halfWeights v hv) hB n k z (hv (n + k)).2
  rw [integral_const_mul, integral_sub (integrable_const _) (h2.const_mul B), integral_const,
    probReal_univ, one_smul, integral_const_mul] at h3
  refine le_trans ?_ h3
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hB)
    (refreshGain_nonneg (hv (n + k)).1)
  have h5 : refreshGain (v (n + k)) * (B * (B / √(a + n + 1))) =
      refreshGain (v (n + k)) * (B ^ 2 * (1 / √(a + n + 1))) := by ring
  linarith

 
theorem sum_signValue_bodd (B : ℝ) (r : ℕ) : ∑ i ∈ range (2 * r), signValue B i.bodd = 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [mul_add, mul_one, sum_range_succ, sum_range_succ, ih, Nat.bodd_succ, signValue_not]
    ring

 
theorem mul_integral_opinion_swapRule (B : ℝ) (w : Weights Bool) (ω : ℕ → Bool) {n : ℕ}
    (h : ∀ i < n, ∀ x, w.toFun i x = 0) (j : ℕ) (hj : j ≤ n) :
    (a + j) * ∫ y, signValue B y ∂((swapRule ha.le w).opinion j (samplePrefix j ω)) =
      ∑ i ∈ range j, signValue B (ω i) := by
  induction j with
  | zero =>
    have h1 : (swapRule ha.le w).opinion 0 (samplePrefix 0 ω) = fairCoin := rfl
    have h2 (b : Bool) : fairCoin.real {b} = 2⁻¹ := by
      cases b <;> simp [fairCoin, measureReal_def]
    rw [h1, integral_signValue, h2, h2]
    simp
  | succ j ih =>
    have h1 := (swapRule ha.le w).smul_opinion_succ ha.le (stronglyMeasurable_signValue B)
      (B := |B|) (fun y => by cases y <;> simp [signValue]) j ω
    rw [swapRule_smoothing, h j (by omega), sub_zero, ENNReal.ofReal_one, ENNReal.ofReal_zero,
      one_smul, zero_smul, add_zero, integral_dirac, smul_eq_mul, smul_eq_mul,
      ih (by omega)] at h1
    rw [h1, sum_range_succ]

end LowerBound

section Sharp

variable {a : ℝ}





theorem exists_featureLoss_ge (ha : 0 < a) {B : ℝ} (hB : 0 < B) {ε : ℝ} (hε : 0 ≤ ε) {η : ℝ}
    (hη : 0 < η) :
    ∃ (n : ℕ) (x : Fin n → Bool) (R : HarmonicRule Bool a) (M : Mixture R) (m : ℕ → ℝ),
      1 ≤ n ∧ Monotone m ∧ Tendsto (fun j : ℕ => m j / j) atTop (𝓝 0) ∧ M.WithinBudget m ∧
      (∀ j, n ≤ j → m j ≤ ε * (a + j)) ∧
      featureVariance (R.opinion n x) (signValue B) = B ^ 2 ∧
      (lossEnvelope ε - η) * B ^ 2 ≤ R.featureLoss (signValue B) n x := by
  obtain ⟨b, t, hb, hb1, ht, h3, hbε, hF⟩ := exists_extremalProfile hε
  have hcast : Tendsto (fun r : ℕ => a + ((2 * r : ℕ) : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ ?_)
    exact tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have hlim : Tendsto (fun r : ℕ => ((2 * r : ℕ) : ℝ) / (a + ((2 * r : ℕ) : ℝ) + 1) *
      ((1 - 1 / √(a + ((2 * r : ℕ) : ℝ) + 1)) *
        (lossEnvelope ε - η / 2 - 1 / (a + ((2 * r : ℕ) : ℝ) + 1)))) atTop
          (𝓝 (1 * ((1 - 0) * (lossEnvelope ε - η / 2 - 0)))) := by
    refine Tendsto.mul ?_ (Tendsto.mul ?_ ?_)
    · have h1 : Tendsto (fun r : ℕ => 1 - (a + 1) / (a + ((2 * r : ℕ) : ℝ) + 1)) atTop
          (𝓝 (1 - 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hcast)
      rw [sub_zero] at h1
      refine h1.congr fun r => ?_
      have h2 : 0 < a + ((2 * r : ℕ) : ℝ) + 1 := by positivity
      rw [eq_div_iff h2.ne', sub_mul, div_mul_cancel₀ _ h2.ne']
      ring
    · exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp hcast))
    · exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hcast)
  have h4 : lossEnvelope ε - η < 1 * ((1 - 0) * (lossEnvelope ε - η / 2 - 0)) := by linarith
  obtain ⟨r, hr, hr1⟩ := ((hlim.eventually (lt_mem_nhds h4)).and (eventually_ge_atTop 1)).exists
  set n := 2 * r with hn
  have hσ : 0 < a + n := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (max (t * (a + n)) (2 * (a + n) / η))
  have hN1 := (le_max_left _ _).trans hN
  have hN2 := (le_max_right _ _).trans hN
  let v : ℕ → ℝ := fun i => if i < n then 0 else
    if i - n < N then extremalStep b t (a + n) (i - n) else 0
  have hv (i : ℕ) : v i ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    simp only [v]
    split_ifs
    · norm_num
    · exact extremalStep_mem hb hb1 hσ _
    · norm_num
  have hv0 (i : ℕ) (hi : i < n) : v i = 0 := by simp only [v, hi, ite_true]
  have hv1 (k : ℕ) : v (n + k) = if k < N then extremalStep b t (a + n) k else 0 := by
    simp only [v, Nat.not_lt.2 (Nat.le_add_right n k), ite_false, Nat.add_sub_cancel_left]
  let R := swapRule ha.le (halfWeights v hv)
  let ω : ℕ → Bool := fun i => i.bodd
  let m : ℕ → ℝ := fun j => if j ≤ n then 0 else ε * (a + (min j (n + N) : ℕ))
  have hm0 (j : ℕ) : 0 ≤ m j := by
    simp only [m]
    split_ifs
    · exact le_rfl
    · positivity
  have hx : ∫ y, signValue B y ∂(R.opinion n (samplePrefix n ω)) = 0 := by
    have h5 := mul_integral_opinion_swapRule ha B (halfWeights v hv) ω (n := n)
      (fun i hi _ => hv0 i hi) n le_rfl
    rw [hn, sum_signValue_bodd] at h5
    exact (mul_eq_zero.1 h5).resolve_left hσ.ne'
  refine ⟨n, samplePrefix n ω, R, swapMixture ha.le (halfWeights v hv), m, by omega, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i j hij
    simp only [m]
    split_ifs with h5 h6 h6
    · exact le_rfl
    · positivity
    · omega
    · gcongr
  · have h5 : Tendsto (fun j : ℕ => ε * (a + ((n + N : ℕ) : ℝ)) / (j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero (fun j => div_nonneg (hm0 j) (Nat.cast_nonneg j)) (fun j => ?_) h5
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg j)
    simp only [m]
    split_ifs
    · positivity
    · gcongr
      exact min_le_right _ _
  · intro j y
    have h5 : (swapMixture ha.le (halfWeights v hv)).used j y = ∑ i ∈ range j, v i := by
      rw [Finset.sum_range]
      rfl
    rw [h5]
    rcases le_or_gt j n with h6 | h6
    · rw [sum_eq_zero fun i hi => hv0 i (by have := mem_range.1 hi; omega)]
      exact hm0 j
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le h6.le
      have h7 : ∑ i ∈ range r', v (n + i) =
          ∑ i ∈ range (min r' N), extremalStep b t (a + n) i := by
        simp only [hv1]
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext i
        simp only [mem_filter, mem_range]
        omega
      have h8 := sum_extremalStep_le (σ := a + n) hb ht h3 hσ (min r' N)
      have h9 : ((min (n + r') (n + N) : ℕ) : ℝ) = n + (min r' N : ℕ) := by
        rw [show min (n + r') (n + N) = n + min r' N by omega, Nat.cast_add]
      simp only [m, not_le.2 h6, ite_false]
      rw [sum_range_add, sum_eq_zero fun i hi => hv0 i (mem_range.1 hi), zero_add, h7, h9]
      refine h8.trans ?_
      rw [← add_assoc]
      exact mul_le_mul_of_nonneg_right hbε (by positivity)
  · intro j _
    simp only [m]
    split_ifs
    · positivity
    · gcongr
      exact min_le_left _ _
  · rw [featureVariance, hx]
    simp only [norm_signValue hB.le]
    rw [integral_const, probReal_univ, one_smul, norm_zero]
    ring
  · have h5 := le_featureLoss_swapRule ha hB.le hv n (samplePrefix n ω) hx N
    refine le_trans ?_ h5
    have hs : 0 < a + n + 1 := by positivity
    have h6 := le_sum_extremalStep (σ := a + n) hb hb1 ht hσ (N := N) (by
      have h7 : t ≤ N / (a + n) := (le_div_iff₀ hσ).2 hN1
      have h8 : (N : ℝ) / (a + n) ≤ ((N + 1 : ℕ) : ℝ) / (a + n) := by
        gcongr
        exact Nat.le_succ N
      linarith)
    rw [← hF] at h6
    have h7 : (a + n) / (a + n + N + 1) ≤ η / 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hη] at hN2
      nlinarith [mul_pos hη hs]
    have h8 : ∑ k ∈ range N, (a + n + 1) * refreshGain (extremalStep b t (a + n) k) /
        ((a + n + k + 1) * (a + n + k + 2)) = (a + n + 1) * ∑ k ∈ range N,
          refreshGain (v (n + k)) / ((a + n + k + 1) * (a + n + k + 2)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [hv1, ite_eq_left (mem_range.1 hk), mul_div_assoc]
    rw [h8] at h6
    have h9 : 0 ≤ 1 - 1 / √(a + n + 1) := by
      have h10 : 1 ≤ √(a + n + 1) := Real.one_le_sqrt.2 (by linarith)
      linarith [(div_le_one (by linarith)).2 h10]
    have h11 : (lossEnvelope ε - η / 2 - 1 / (a + n + 1)) / (a + n + 1) ≤ ∑ k ∈ range N,
        refreshGain (v (n + k)) / ((a + n + k + 1) * (a + n + k + 2)) := by
      rw [div_le_iff₀ hs]
      linarith
    have h12 := mul_le_mul_of_nonneg_left h11 (mul_nonneg (sq_nonneg B) h9)
    have h13 := mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg (α := ℝ) n)
    refine le_trans ?_ h13
    have h14 := mul_le_mul_of_nonneg_right hr.le (sq_nonneg B)
    refine h14.trans_eq ?_
    ring




theorem isLUB_featureLoss (ha : 0 < a) {B : ℝ} (hB : 0 < B) {ε : ℝ} (hε : 0 ≤ ε) :
    IsLUB {q : ℝ | ∃ (n : ℕ) (x : Fin n → Bool) (R : HarmonicRule Bool a) (M : Mixture R)
      (m : ℕ → ℝ), 1 ≤ n ∧ Monotone m ∧ Tendsto (fun j : ℕ => m j / j) atTop (𝓝 0) ∧
        M.WithinBudget m ∧ (∀ j, n ≤ j → m j ≤ ε * (a + j)) ∧
        featureVariance (R.opinion n x) (signValue B) = B ^ 2 ∧
        q = R.featureLoss (signValue B) n x / B ^ 2} (lossEnvelope ε) := by
  have hB2 : 0 < B ^ 2 := by positivity
  constructor
  · rintro q ⟨n, x, R, M, m, -, -, -, hm, h, hv, rfl⟩
    have h1 := featureLoss_le_lossEnvelope M ha hm hε h x (stronglyMeasurable_signValue B)
      .of_discrete
    have h2 : (n : ℝ) / (a + n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    rw [hv] at h1
    rw [div_le_iff₀ hB2]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hB2.le)
    exact mul_le_of_le_one_left (lossEnvelope_nonneg ε) h2
  · intro c hc
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨n, x, R, M, m, h1, h2, h3, h4, h5, h6, h7⟩ := exists_featureLoss_ge ha hB hε hη
    have h8 := hc ⟨n, x, R, M, m, h1, h2, h3, h4, h5, h6, rfl⟩
    have h9 := (le_div_iff₀ hB2).2 h7
    linarith

end Sharp

end CovarianceLoss.GaussianInterval
