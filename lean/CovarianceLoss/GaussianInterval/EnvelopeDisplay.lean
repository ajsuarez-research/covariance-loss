import CovarianceLoss.GaussianInterval.EnvelopeIntegral
import CovarianceLoss.GaussianInterval.EnvelopeSharp














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath CovarianceLoss.Intervention
open scoped ENNReal Topology



theorem norm_mix_ge {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] {u : ℝ} (h0 : 0 ≤ u)
    (h1 : u ≤ 1) {Y Z : V} (h : ‖Z‖ ≤ ‖Y‖) :
    max (1 - 2 * u) 0 * ‖Y‖ ≤ ‖(1 - u) • Y + u • Z‖ := by
  have h2 := norm_sub_le ((1 - u) • Y + u • Z) (u • Z)
  rw [add_sub_cancel_right, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg h0] at h2
  rcases le_total (1 - 2 * u) 0 with h3 | h3
  · rw [max_eq_right h3, zero_mul]
    exact norm_nonneg _
  · rw [max_eq_left h3]
    nlinarith [mul_le_mul_of_nonneg_left h h0]

section SwapDeficit

variable {u : ℝ}

 
noncomputable def swapDeficit (q u : ℝ) : ℝ :=
  4 * q * (1 - q) * (1 - (1 - u / max q (1 - q)) ^ 2)

 
theorem swapDeficit_eq (q u : ℝ) : swapDeficit q u =
    8 * u * min q (1 - q) - 4 * u ^ 2 * min q (1 - q) / (1 - min q (1 - q)) := by
  rcases le_total q (1 - q) with h | h
  · have h1 : 1 - q ≠ 0 := by linarith
    rw [swapDeficit, max_eq_right h, min_eq_left h]
    field_simp
    ring
  · have h1 : q ≠ 0 := by linarith
    rw [swapDeficit, max_eq_left h, min_eq_right h, sub_sub_cancel]
    field_simp
    ring

 
theorem hasDerivAt_swapDeficit {r : ℝ} (hr : r ≠ 1) (u : ℝ) :
    HasDerivAt (fun r => 8 * u * r - 4 * u ^ 2 * r / (1 - r)) (8 * u - 4 * u ^ 2 / (1 - r) ^ 2)
      r := by
  have h1 : 1 - r ≠ 0 := sub_ne_zero.2 hr.symm
  have h2 := ((hasDerivAt_id r).const_mul (8 * u)).sub
    (((hasDerivAt_id r).const_mul (4 * u ^ 2)).div
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)) h1)
  refine HasDerivAt.congr_deriv
    (f := fun r => 8 * u * r - 4 * u ^ 2 * r / (1 - r)) h2 ?_
  simp only [id_eq, Pi.sub_apply]
  field_simp
  ring

 
theorem deriv_swapDeficit_mem {r : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    8 * u - 4 * u ^ 2 / (1 - r) ^ 2 ∈ Set.Icc (0 : ℝ) 4 := by
  have h1 : 1 / 4 ≤ (1 - r) ^ 2 := by nlinarith [hr.2]
  have h2 : 4 * u ^ 2 / (1 - r) ^ 2 ≤ 8 * u := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hu.1, hu.2, mul_le_mul_of_nonneg_left h1 hu.1]
  have h3 : 0 ≤ 4 * u ^ 2 / (1 - r) ^ 2 := by positivity
  constructor <;> linarith [hu.2]

 
theorem swapDeficit_half (hu : u ≤ 1 / 2) : swapDeficit (1 / 2) u = refreshGain u := by
  rw [swapDeficit_eq, refreshGain, max_eq_left (by linarith)]
  norm_num
  ring

 
theorem refreshGain_sub_swapDeficit (q : ℝ) (hu : u ≤ 1 / 2) :
    refreshGain u - swapDeficit q u = 8 * u * (1 - u / max q (1 - q)) * |q - 1 / 2| := by
  rw [refreshGain, max_eq_left (by linarith)]
  rcases le_total q (1 - q) with h | h
  · have h1 : 1 - q ≠ 0 := by linarith
    rw [swapDeficit, max_eq_right h, abs_of_nonpos (by linarith)]
    field_simp
    ring
  · have h1 : q ≠ 0 := by linarith
    rw [swapDeficit, max_eq_left h, abs_of_nonneg (by linarith)]
    field_simp
    ring

 
theorem refreshGain_sub_swapDeficit_mem (q : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    refreshGain u - swapDeficit q u ∈ Set.Icc 0 (4 * |q - 1 / 2|) := by
  have h1 : 1 / 2 ≤ max q (1 - q) := by
    rcases le_total q (1 - q) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  have h2 : 0 ≤ u / max q (1 - q) := div_nonneg hu.1 (by linarith)
  have h3 : u / max q (1 - q) ≤ 1 := (div_le_one (by linarith)).2 (hu.2.trans h1)
  have h4 := abs_nonneg (q - 1 / 2)
  rw [refreshGain_sub_swapDeficit q hu.2]
  refine ⟨mul_nonneg (mul_nonneg (by linarith [hu.1]) (by linarith)) h4,
    mul_le_mul_of_nonneg_right ?_ h4⟩
  nlinarith [mul_nonneg hu.1 h2, hu.2]

 
theorem abs_integral_signValue (q : Measure Bool) [IsProbabilityMeasure q] {B : ℝ} (hB : 0 ≤ B) :
    |∫ y, signValue B y ∂q| = 2 * B * |q.real {true} - 1 / 2| := by
  have h := real_true_add_real_false q
  have h1 : B * (q.real {true} - q.real {false}) = 2 * B * (q.real {true} - 1 / 2) := by
    linear_combination (-B) * h
  rw [integral_signValue, h1, abs_mul, abs_of_nonneg (by linarith)]

 
theorem kernelLoss_swap_eq {q : Measure Bool} [IsProbabilityMeasure q] {u : ℝ} (h0 : 0 ≤ u)
    (h1 : u ≤ 1) (B : ℝ) {K : Kernel Bool Bool} [IsMarkovKernel K]
    (hK : ∀ y, K y = ENNReal.ofReal (1 - u) • Measure.dirac y +
      ENNReal.ofReal u • metropolisKernel swapProposal q y) :
    kernelLoss q K (signValue B) = B ^ 2 * swapDeficit (q.real {true}) u := by
  set A : Bool → ℝ := fun y => (metropolisKernel swapProposal q y).real {!y} with hA
  have hsq (y : Bool) : ‖signValue B y‖ ^ 2 = B ^ 2 := by cases y <;> simp [signValue]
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
  have h3 (y : Bool) : featureVariance (K y) (signValue B) =
      B ^ 2 * (4 * u * A y * (1 - u * A y)) := by
    rw [featureVariance, hKΦ]
    simp only [hsq]
    rw [integral_const, probReal_univ, one_smul, norm_mul, mul_pow, hsq, Real.norm_eq_abs, sq_abs]
    ring
  have hp := real_true_add_real_false q
  have hT : q.real {true} * A true = min (q.real {true}) (q.real {false}) := mul_swap_real q true
  have hF : q.real {false} * A false = min (q.real {false}) (q.real {true}) := mul_swap_real q false
  have hp1 : q.real {false} = 1 - q.real {true} := by linarith
  rw [kernelLoss_eq_sum, Fintype.sum_bool, h3, h3, swapDeficit_eq]
  rw [hp1] at hT hF ⊢
  set p := q.real {true}
  rcases le_total p (1 - p) with h | h
  · rw [min_eq_left h] at hT ⊢
    rw [min_eq_right h] at hF
    have h4 : 1 - p ≠ 0 := by linarith
    have h5 : A false = p / (1 - p) := by
      rw [eq_div_iff h4, mul_comm]
      exact hF
    have h6 : p * (B ^ 2 * (4 * u * A true * (1 - u * A true))) =
        B ^ 2 * (4 * u * p * (1 - u)) := by
      linear_combination (B ^ 2 * 4 * u * (1 - u * A true) - B ^ 2 * 4 * u ^ 2) * hT
    rw [h6, h5]
    field_simp
    ring
  · rw [min_eq_right h] at hT ⊢
    rw [min_eq_left h] at hF
    have h4 : p ≠ 0 := by linarith
    have h5 : A true = (1 - p) / p := by
      rw [eq_div_iff h4, mul_comm]
      exact hT
    have h6 : (1 - p) * (B ^ 2 * (4 * u * A false * (1 - u * A false))) =
        B ^ 2 * (4 * u * (1 - p) * (1 - u)) := by
      linear_combination (B ^ 2 * 4 * u * (1 - u * A false) - B ^ 2 * 4 * u ^ 2) * hF
    rw [h6, h5, sub_sub_cancel]
    field_simp
    ring

end SwapDeficit

section Cells

variable {b t σ : ℝ}

 
theorem integral_gain_cell_le_extremalStep (hσ : 0 < σ) (k : ℕ) :
    σ * ∫ z in (1 + (k : ℝ) / σ)..(1 + ((k + 1 : ℕ) : ℝ) / σ), refreshGain (extremalProfile b t z) ≤
      refreshGain (extremalStep b t σ k) := by
  obtain ⟨-, h2, h3⟩ := cell_le hσ k
  have hc := continuous_extremalProfile (b := b) (t := t)
  have h5 : σ * ∫ z in (1 + (k : ℝ) / σ)..(1 + ((k + 1 : ℕ) : ℝ) / σ), extremalProfile b t z =
      extremalStep b t σ k := rfl
  set w := extremalStep b t σ k
  have hc1 : Continuous fun z => 4 * max (1 - 2 * w) 0 * (extremalProfile b t z - w) :=
    continuous_const.mul (hc.sub continuous_const)
  have h4 : ∫ z in (1 + (k : ℝ) / σ)..(1 + ((k + 1 : ℕ) : ℝ) / σ),
      refreshGain (extremalProfile b t z) ≤
        ∫ z in (1 + (k : ℝ) / σ)..(1 + ((k + 1 : ℕ) : ℝ) / σ),
          (refreshGain w + 4 * max (1 - 2 * w) 0 * (extremalProfile b t z - w)) :=
    intervalIntegral.integral_mono_on (μ := volume) h2
      ((continuous_refreshGain.comp hc).intervalIntegrable _ _)
      ((continuous_const.add hc1).intervalIntegrable _ _)
      fun z _ => refreshGain_le_tangent w (extremalProfile b t z)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc1.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const, h3, smul_eq_mul, smul_eq_mul] at h4
  have h6 := mul_le_mul_of_nonneg_left h4 hσ.le
  refine h6.trans_eq ?_
  have h7 : σ * (1 / σ) = 1 := mul_one_div_cancel hσ.ne'
  linear_combination (refreshGain w - 4 * max (1 - 2 * w) 0 * w) * h7 +
    4 * max (1 - 2 * w) 0 * h5



theorem integral_gain_div_cell_le (hb : 0 ≤ b) (hb1 : b ≤ 1) (hσ : 0 < σ) (k : ℕ) :
    σ / (σ + 2) * ∫ z in (1 + (k : ℝ) / σ)..(1 + ((k + 1 : ℕ) : ℝ) / σ),
      refreshGain (extremalProfile b t z) / z ^ 2 ≤
        (σ + 1) * refreshGain (extremalStep b t σ k) / ((σ + k + 1) * (σ + k + 2)) := by
  obtain ⟨h1, h2, -⟩ := cell_le hσ k
  have hc := continuous_extremalProfile (b := b) (t := t)
  have hg0 (z : ℝ) : 0 ≤ refreshGain (extremalProfile b t z) :=
    refreshGain_nonneg (extremalProfile_mem hb hb1 z).1
  have hk : 0 < σ + k := by positivity
  have h3 := intervalIntegral.integral_mono_on (μ := volume) h2 (intervalIntegrable_gain h1 h2)
    (((continuous_refreshGain.comp hc).intervalIntegrable _ _).const_mul (σ ^ 2 / (σ + k) ^ 2))
    fun z hz => by
      have h4 : (σ + k) / σ ≤ z := by
        refine le_trans (le_of_eq ?_) hz.1
        field_simp
      have h5 : ((σ + k) / σ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      have h6 : refreshGain (extremalProfile b t z) / z ^ 2 ≤
          refreshGain (extremalProfile b t z) / ((σ + k) / σ) ^ 2 :=
        div_le_div_of_nonneg_left (hg0 z) (by positivity) h5
      refine h6.trans_eq ?_
      simp only [Function.comp_apply]
      field_simp
  rw [intervalIntegral.integral_const_mul] at h3
  have h4 := integral_gain_cell_le_extremalStep (b := b) (t := t) hσ k
  have h5 : 0 ≤ refreshGain (extremalStep b t σ k) :=
    refreshGain_nonneg (extremalStep_mem hb hb1 hσ k).1
  have h6 : ∫ z in (1 + (k : ℝ) / σ)..(1 + ((k + 1 : ℕ) : ℝ) / σ),
      refreshGain (extremalProfile b t z) / z ^ 2 ≤
        σ / (σ + k) ^ 2 * refreshGain (extremalStep b t σ k) := by
    refine h3.trans ?_
    have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ σ / (σ + k) ^ 2)
    refine le_trans (le_of_eq ?_) h7
    simp only [Function.comp_apply]
    ring
  have h7 : σ / (σ + 2) * (σ / (σ + k) ^ 2) ≤ (σ + 1) / ((σ + k + 1) * (σ + k + 2)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : σ * (σ + k + 1) ≤ (σ + 1) * (σ + k) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h9 : σ * (σ + k + 2) ≤ (σ + 2) * (σ + k) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h10 := mul_le_mul h8 h9 (by positivity) (by positivity)
    linarith
  calc σ / (σ + 2) * ∫ z in (1 + (k : ℝ) / σ)..(1 + ((k + 1 : ℕ) : ℝ) / σ),
        refreshGain (extremalProfile b t z) / z ^ 2
      ≤ σ / (σ + 2) * (σ / (σ + k) ^ 2 * refreshGain (extremalStep b t σ k)) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = σ / (σ + 2) * (σ / (σ + k) ^ 2) * refreshGain (extremalStep b t σ k) := by ring
    _ ≤ (σ + 1) / ((σ + k + 1) * (σ + k + 2)) * refreshGain (extremalStep b t σ k) :=
        mul_le_mul_of_nonneg_right h7 h5
    _ = _ := by ring




theorem integral_gain_le_sum_extremalStep (hb : 0 ≤ b) (hb1 : b ≤ 1) (hσ : 0 < σ) (N : ℕ) :
    σ / (σ + 2) * ∫ z in (1 : ℝ)..(1 + (N : ℝ) / σ), refreshGain (extremalProfile b t z) / z ^ 2 ≤
      ∑ k ∈ range N, (σ + 1) * refreshGain (extremalStep b t σ k) /
        ((σ + k + 1) * (σ + k + 2)) := by
  have h3 := intervalIntegral.sum_integral_adjacent_intervals (n := N)
    (a := fun k : ℕ => 1 + (k : ℝ) / σ) (μ := volume)
    (f := fun z => refreshGain (extremalProfile b t z) / z ^ 2)
    fun k _ => intervalIntegrable_gain (cell_le hσ k).1 (cell_le hσ k).2.1
  beta_reduce at h3
  rw [Nat.cast_zero, zero_div, add_zero] at h3
  rw [← h3, mul_sum]
  exact sum_le_sum fun k _ => integral_gain_div_cell_le hb hb1 hσ k

 
theorem sum_cell_eq (hσ : 0 < σ) (N : ℕ) :
    ∑ k ∈ range N, (σ + 1) / ((σ + k + 1) * (σ + k + 2)) = 1 - (σ + 1) / (σ + N + 1) := by
  induction N with
  | zero =>
    rw [range_zero, sum_empty, Nat.cast_zero, add_zero, div_self (by linarith), sub_self]
  | succ N ih =>
    rw [sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem sum_gain_le_one (hσ : 0 < σ) (w : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range N, (σ + 1) * refreshGain (w k) / ((σ + k + 1) * (σ + k + 2)) ≤ 1 := by
  have h1 : ∑ k ∈ range N, (σ + 1) * refreshGain (w k) / ((σ + k + 1) * (σ + k + 2)) ≤
      ∑ k ∈ range N, (σ + 1) / ((σ + k + 1) * (σ + k + 2)) :=
    sum_le_sum fun k _ => div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by linarith) (refreshGain_le_one _)) (by positivity)
  rw [sum_cell_eq hσ] at h1
  have h2 : 0 ≤ (σ + 1) / (σ + N + 1) := by positivity
  linarith

end Cells

section Display

variable {a : ℝ}





theorem le_featureLoss_display (ha : 0 < a) {B b t : ℝ} (hB : 0 < B) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    {v : ℕ → ℝ} (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) (1 / 2)) {n N : ℕ} (hn : 1 ≤ n)
    (hvk : ∀ k < N, v (n + k) = extremalStep b t (a + n) k) (x : Fin n → Bool)
    (hx : ∫ y, signValue B y ∂((swapRule ha.le (halfWeights v hv)).opinion n x) = 0) :
    (a + n) / (a + n + 2) * (∫ z in (1 : ℝ)..(1 + (N : ℝ) / (a + n)),
        refreshGain (extremalProfile b t z) / z ^ 2) - 2 / √(a + n + 1) ≤
      (a + n + 1) / (n * B ^ 2) *
        (swapRule ha.le (halfWeights v hv)).featureLoss (signValue B) n x := by
  have hσ : 0 < a + n := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := le_featureLoss_swapRule ha hB.le hv n x hx N
  have h2 := integral_gain_le_sum_extremalStep (t := t) hb hb1 hσ N
  have h4 := sum_gain_le_one hσ (extremalStep b t (a + n)) N
  have h3 : ∑ k ∈ range N, (a + n + 1) * refreshGain (extremalStep b t (a + n) k) /
      ((a + n + k + 1) * (a + n + k + 2)) = (a + n + 1) * ∑ k ∈ range N,
        refreshGain (v (n + k)) / ((a + n + k + 1) * (a + n + k + 2)) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [hvk k (mem_range.1 hk), mul_div_assoc]
  rw [h3] at h2 h4
  set S := ∑ k ∈ range N, refreshGain (v (n + k)) / ((a + n + k + 1) * (a + n + k + 2))
  have h6 : 0 < 1 / √(a + n + 1) := by positivity
  have h7 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (a + n + 1) / (n * B ^ 2))
  have h8 : (a + n + 1) / (n * B ^ 2) * (n * (B ^ 2 * (1 - 1 / √(a + n + 1)) * S)) =
      (a + n + 1) * S - (a + n + 1) * S * (1 / √(a + n + 1)) := by
    field_simp
  rw [h8] at h7
  have h9 : (a + n + 1) * S * (1 / √(a + n + 1)) ≤ 1 / √(a + n + 1) :=
    mul_le_of_le_one_left h6.le h4
  have h10 : 2 / √(a + n + 1) = 2 * (1 / √(a + n + 1)) := by ring
  rw [h10]
  linarith




theorem tendsto_display (ha : 0 < a) {b t T : ℝ} (hb : 0 ≤ b) (ht : 1 ≤ t) (hT : t < T) :
    Tendsto (fun n : ℕ => (a + n) / (a + n + 2) *
      (∫ z in (1 : ℝ)..(1 + (⌊(T - 1) * (a + n)⌋₊ : ℝ) / (a + n)),
        refreshGain (extremalProfile b t z) / z ^ 2) - 2 / √(a + n + 1)) atTop
          (𝓝 (∫ z in (1 : ℝ)..T, refreshGain (extremalProfile b t z) / z ^ 2)) := by
  have hσ : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => 1 + (⌊(T - 1) * (a + n)⌋₊ : ℝ) / (a + n)) atTop (𝓝 T) := by
    have h2 := ((tendsto_nat_floor_mul_div_atTop (by linarith : 0 ≤ T - 1)).comp hσ).const_add 1
    rwa [add_sub_cancel] at h2
  have h3 : Tendsto (fun n : ℕ => ∫ z in (1 : ℝ)..(1 + (⌊(T - 1) * (a + n)⌋₊ : ℝ) / (a + n)),
      refreshGain (extremalProfile b t z) / z ^ 2) atTop
        (𝓝 (∫ z in (1 : ℝ)..T, refreshGain (extremalProfile b t z) / z ^ 2)) := by
    rw [integral_gain_extremalProfile hb ht hT.le]
    refine (tendsto_const_nhds.sub (tendsto_const_nhds.div h1 (by linarith))).congr' ?_
    filter_upwards [h1.eventually (lt_mem_nhds hT)] with n hn
    exact (integral_gain_extremalProfile hb ht hn.le).symm
  have h4 : Tendsto (fun n : ℕ => (a + (n : ℝ)) / (a + n + 2)) atTop (𝓝 1) := by
    have h5 : Tendsto (fun n : ℕ => 1 - 2 / (a + (n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ hσ))
    rw [sub_zero] at h5
    refine h5.congr fun n => ?_
    field_simp
    ring
  have h6 : Tendsto (fun n : ℕ => 2 / √(a + (n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ hσ))
  have h7 := (h4.mul h3).sub h6
  rwa [one_mul, sub_zero] at h7

end Display

end CovarianceLoss.GaussianInterval
