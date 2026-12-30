import CovarianceLoss.Intervention.FiniteSampleCoverage
import CovarianceLoss.Intervention.FrozenForecast

















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

section Schedule

 
def windowFreeze (N i : ℕ) : ℝ := if N ≤ i ∧ i < N ^ 2 then 1 else 0

theorem windowFreeze_nonneg (N i : ℕ) : 0 ≤ windowFreeze N i := by
  rw [windowFreeze]
  split_ifs <;> norm_num

theorem windowFreeze_le_one (N i : ℕ) : windowFreeze N i ≤ 1 := by
  rw [windowFreeze]
  split_ifs <;> norm_num

 
def windowBudget (N k : ℕ) : ℝ := ∑ i ∈ range k, windowFreeze N i

theorem windowBudget_eq (N k : ℕ) : windowBudget N k = (min k (N ^ 2) - N : ℕ) := by
  have h : (range k).filter (fun i => N ≤ i ∧ i < N ^ 2) = Ico N (min k (N ^ 2)) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico, lt_min_iff]
    tauto
  simp only [windowBudget, windowFreeze]
  rw [sum_boole, h, Nat.card_Ico]

 
theorem windowBudget_of_le {N k : ℕ} (h : k ≤ N) : windowBudget N k = 0 := by
  rw [windowBudget_eq, Nat.sub_eq_zero_of_le ((min_le_left _ _).trans h), Nat.cast_zero]

theorem windowBudget_nonneg (N k : ℕ) : 0 ≤ windowBudget N k :=
  sum_nonneg fun i _ => windowFreeze_nonneg N i

 
theorem windowBudget_le (N k : ℕ) : windowBudget N k ≤ (N : ℝ) ^ 2 := by
  rw [windowBudget_eq]
  exact_mod_cast (Nat.sub_le _ _).trans (min_le_right _ _)

theorem windowBudget_le_self (N k : ℕ) : windowBudget N k ≤ k := by
  rw [windowBudget_eq]
  exact_mod_cast (Nat.sub_le _ _).trans (min_le_left _ _)

theorem windowBudget_sq (N : ℕ) : windowBudget N (N ^ 2) = (N : ℝ) ^ 2 - N := by
  rw [windowBudget_eq, min_self, Nat.cast_sub (Nat.le_self_pow two_ne_zero N), Nat.cast_pow]

 
theorem tendsto_windowBudget_div (N : ℕ) :
    Tendsto (fun k : ℕ => windowBudget N k / k) atTop (𝓝 0) :=
  squeeze_zero (fun k => div_nonneg (windowBudget_nonneg N k) k.cast_nonneg)
    (fun k => div_le_div_of_nonneg_right (windowBudget_le N k) k.cast_nonneg)
    (tendsto_const_div_atTop_nhds_zero_nat _)

 
theorem samplingRate_windowBudget (N : ℕ) :
    samplingRate (windowBudget N) N = (1 / N : ℝ) ^ (1 / 3 : ℝ) := by
  rw [samplingRate, windowBudget_of_le le_rfl, add_zero]

 
theorem one_sub_inv_le_futureFraction {N : ℕ} (hN : 0 < N) :
    1 - 1 / (N : ℝ) ≤ futureFraction (windowBudget N) N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine le_trans (le_of_eq ?_) (le_futureFraction (tendsto_windowBudget_div N).bddAbove_range
    (Nat.le_self_pow two_ne_zero N))
  rw [windowBudget_sq, Nat.cast_pow]
  field_simp

theorem futureFraction_windowBudget_le_one (N n : ℕ) : futureFraction (windowBudget N) n ≤ 1 := by
  have : Nonempty (Set.Ici n) := ⟨⟨n, Set.mem_Ici.2 le_rfl⟩⟩
  exact ciSup_le fun k => div_le_one_of_le₀ (windowBudget_le_self N k) (Nat.cast_nonneg _)

 
theorem tendsto_futureFraction_windowBudget :
    Tendsto (fun N => futureFraction (windowBudget N) N) atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (Eventually.of_forall fun N => futureFraction_windowBudget_le_one N N)
  filter_upwards [eventually_gt_atTop 0] with N hN using one_sub_inv_le_futureFraction hN

 
theorem half_le_dyadicTail_windowBudget {N : ℕ} (hN : 2 ≤ N) :
    1 / 2 ≤ dyadicTail (windowBudget N) N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast two_pos.trans_le hN
  refine le_trans (le_of_eq ?_) (le_dyadicTail (windowBudget_nonneg N) (b := futureFraction
    (windowBudget N) N) fun k hk =>
      le_futureFraction (tendsto_windowBudget_div N).bddAbove_range hk)
  have h : min (2 * N) (N ^ 2) - N = N := by
    rw [min_eq_left (by nlinarith)]
    omega
  rw [windowBudget_eq, h, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

end Schedule

section Rule

variable {E : Type u} [MeasurableSpace E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {a : ℝ}

variable (E) in
 
def windowWeights (N : ℕ) : Weights E :=
  Weights.const (windowFreeze N) (windowFreeze_nonneg N) (windowFreeze_le_one N)

 
noncomputable def windowRule (ha : 0 ≤ a) (N : ℕ) : HarmonicRule E a :=
  (Policy.mix (windowWeights E N) Policy.refresh).rule Q₀ ha

 
theorem withinBudget_window (ha : 0 ≤ a) (N : ℕ) :
    (Policy.mixture (windowWeights E N) Policy.refresh Q₀ ha).WithinBudget (windowBudget N) :=
  fun n x => by
    rw [Policy.used_mixture, windowBudget, ← Fin.sum_univ_eq_sum_range]
    exact le_rfl

 
theorem frozenFor_window (ha : 0 ≤ a) (N : ℕ) (x : Fin N → E) :
    (windowRule Q₀ ha N).FrozenFor N (N ^ 2 - N) x := fun k hk z y => by
  have h : (windowWeights E N).toFun (N + k) (Fin.append x z) = 1 := by
    change windowFreeze N (N + k) = 1
    exact ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩
  rw [windowRule, (Policy.mixture (windowWeights E N) Policy.refresh Q₀ ha).smoothing_eq,
    Policy.mixture_refresh_kernel, Policy.mixture_weight, h, sub_self, ENNReal.ofReal_zero,
    zero_smul, zero_add, ENNReal.ofReal_one, one_smul]

variable [StandardBorelSpace E] [Nonempty E] {f : E → ℝ} {B : ℝ}



theorem integral_sq_terminalLaw_window_le (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (N : ℕ) (x : Fin N → E) :
    ∫ z, (z - ∫ y, f y ∂((windowRule Q₀ ha.le N).opinion N x)) ^ 2
      ∂((windowRule Q₀ ha.le N).terminalLaw f N x) ≤ B ^ 2 / (a + N ^ 2 + 1) := by
  refine ((frozenFor_window Q₀ ha.le N x).integral_sq_terminalLaw_le ha hf hB).trans ?_
  have h : a + N + ((N ^ 2 - N : ℕ) : ℝ) + 1 = a + N ^ 2 + 1 := by
    rw [Nat.cast_sub (Nat.le_self_pow two_ne_zero N), Nat.cast_pow]
    ring
  rw [h]
  exact div_le_div_of_nonneg_right (variance_le_sq_of_abs_le hf hB) (by positivity)

 
theorem KolmogorovBound.real_Icc_le {ν : Measure ℝ} [IsFiniteMeasure ν] {G : ℝ → ℝ} {δ : ℝ}
    (h : KolmogorovBound ν G δ) (hG : Continuous G) {x y : ℝ} (hxy : x ≤ y) :
    ν.real (Set.Icc x y) ≤ G y - G x + 2 * δ := by
  have h1 : Set.Icc x y = Set.Iic y \ Set.Iio x := by
    ext z
    simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt]
    exact and_comm
  rw [h1, measureReal_sdiff (fun z hz => (Set.mem_Iio.1 hz).le.trans hxy) measurableSet_Iio]
  linarith [(abs_le.1 (h y)).2, (abs_le.1 (h.abs_real_Iio_sub_le hG x)).1]

variable (P : Measure E) [IsProbabilityMeasure P]



theorem real_covers_window_le (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hvP : 0 < Var[f; P]) {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, f y ∂P ∈
        equalTailed ((windowRule Q₀ ha.le N).terminalLaw f N (samplePrefix N ω)) α} ≤
      B * (2 * √(2 / α) + 4 * a + 120) / (√N * √Var[f; P]) := by
  have hB0 : 0 < B := by
    have h1 := hvP.trans_le (variance_le_sq_of_abs_le hf hB)
    exact lt_of_le_of_ne ((abs_nonneg _).trans (hB (Classical.arbitrary E)))
      fun h => by simp [← h] at h1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN'
  have hσ : 0 < √Var[f; P] := Real.sqrt_pos.2 hvP
  set t : ℝ := B * (√(2 / α) + 2 * a) / √N with ht
  have ht0 : 0 ≤ t := by positivity
  have hbd := kolmogorovBound_empMean P hf hB hvP hN
  have hWm : Measurable fun ω : ℕ → E =>
      √N * (empMean f N (samplePrefix N ω) - ∫ y, f y ∂P) :=
    (((measurable_empMean hf N).comp (measurable_samplePrefix N)).sub_const _).const_mul _
  have hsub : {ω : ℕ → E | ∫ y, f y ∂P ∈
      equalTailed ((windowRule Q₀ ha.le N).terminalLaw f N (samplePrefix N ω)) α} ⊆
      (fun ω : ℕ → E => √N * (empMean f N (samplePrefix N ω) - ∫ y, f y ∂P)) ⁻¹'
        Set.Icc (-t) t := by
    intro ω hω
    have h1 := integral_sq_terminalLaw_window_le Q₀ ha hf hB N (samplePrefix N ω)
    have h2 : ∫ z, (√N * (z - ∫ y, f y ∂((windowRule Q₀ ha.le N).opinion N (samplePrefix N ω)))) ^ 2
        ∂((windowRule Q₀ ha.le N).terminalLaw f N (samplePrefix N ω)) ≤ B ^ 2 / N := by
      simp only [mul_pow, Real.sq_sqrt hN'.le]
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left h1 hN'.le).trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hN']
      nlinarith [sq_nonneg B, mul_nonneg (sq_nonneg B) (by positivity : 0 ≤ a + 1)]
    have h3 := HarmonicRule.sqrt_mul_abs_sub_le_of_mem_equalTailed_of_moment _ ha hf hB hN _
      (by positivity) h2 hα hω
    have h4 : √(B ^ 2 / N / (α / 2)) = B * √(2 / α) / √N := by
      rw [show B ^ 2 / N / (α / 2) = B ^ 2 * (2 / α) / N by field_simp,
        Real.sqrt_div (by have := hα.1; positivity), Real.sqrt_mul (sq_nonneg B),
        Real.sqrt_sq hB0.le]
    rw [h4] at h3
    have h5 := (Policy.mixture (windowWeights E N) Policy.refresh Q₀ ha.le).norm_centering_le ha.le
      (withinBudget_window Q₀ ha.le N) hf.stronglyMeasurable (Ψ := f) (B := B) hB hN
      (samplePrefix N ω)
    rw [windowBudget_of_le le_rfl, add_zero, empiricalMean_real, Real.norm_eq_abs] at h5
    have h6 : √N * (2 * B * a / (a + N)) ≤ B * (2 * a) / √N := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hs]
      have h7 : √(N : ℝ) * √N = N := Real.mul_self_sqrt hN'.le
      nlinarith [mul_nonneg (mul_nonneg hB0.le ha.le) ha.le]
    have h8 : |√N * (empMean f N (samplePrefix N ω) - ∫ y, f y ∂P)| ≤ t := by
      rw [abs_mul, abs_of_pos hs]
      have h9 : |empMean f N (samplePrefix N ω) - ∫ y, f y ∂P| ≤
          |∫ y, f y ∂((windowRule Q₀ ha.le N).opinion N (samplePrefix N ω)) -
            empMean f N (samplePrefix N ω)| +
          |∫ y, f y ∂P - ∫ y, f y ∂((windowRule Q₀ ha.le N).opinion N (samplePrefix N ω))| := by
        rw [abs_sub_comm (∫ y, f y ∂((windowRule Q₀ ha.le N).opinion N (samplePrefix N ω))),
          abs_sub_comm (∫ y, f y ∂P)]
        exact abs_sub_le _ _ _
      refine (mul_le_mul_of_nonneg_left h9 hs.le).trans ?_
      rw [mul_add]
      have h10 := (mul_le_mul_of_nonneg_left h5 hs.le).trans h6
      have h11 : t = B * (2 * a) / √N + B * √(2 / α) / √N := by
        rw [ht]
        ring
      rw [h11]
      exact add_le_add h10 h3
    exact abs_le.1 h8
  refine (measureReal_mono hsub).trans ?_
  rw [← map_measureReal_apply hWm measurableSet_Icc]
  refine (hbd.real_Icc_le (continuous_stdCDF.comp (by fun_prop)) (by linarith)).trans ?_
  have h12 := stdCDF_sub_le (x := -t / √Var[f; P]) (y := t / √Var[f; P])
    (div_le_div_of_nonneg_right (by linarith) hσ.le)
  refine (add_le_add h12 le_rfl).trans (le_of_eq ?_)
  rw [ht]
  field_simp
  ring

 
theorem tendsto_covers_window (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hvP : 0 < Var[f; P]) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ => (Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, f y ∂P ∈
      equalTailed ((windowRule Q₀ ha.le N).terminalLaw f N (samplePrefix N ω)) α}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun N => measureReal_nonneg)
    ((eventually_gt_atTop 0).mono fun N hN => real_covers_window_le Q₀ P ha hf hB hvP hN hα) ?_
  exact tendsto_const_nhds.div_atTop
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (Real.sqrt_pos.2 hvP))





theorem eventually_lt_coverage_error (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hvP : 0 < Var[f; P]) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {Γ : ℕ → (ℕ → ℝ) → ℝ}
    (hΓ : ∀ (n : ℕ) (m m' : ℕ → ℝ), (∀ k ≤ n, m k = m' k) → Γ n m = Γ n m')
    (h0 : Tendsto (fun n => Γ n 0) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, Γ N (windowBudget N) <
      |(Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, f y ∂P ∈
        equalTailed ((windowRule Q₀ ha.le N).terminalLaw f N (samplePrefix N ω)) α} - (1 - α)| := by
  have h1 := (tendsto_covers_window Q₀ P ha hf hB hvP hα).sub_const (1 - α)
  have h2 := h1.abs
  rw [zero_sub, abs_neg, abs_of_pos (sub_pos.2 hα.2)] at h2
  have h3 (N : ℕ) : Γ N (windowBudget N) = Γ N 0 :=
    hΓ N _ _ fun k hk => windowBudget_of_le hk
  simp only [h3]
  exact h0.eventually_lt h2 (sub_pos.2 hα.2)



theorem eventually_samplingRate_lt_coverage_error (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (hvP : 0 < Var[f; P]) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * samplingRate (windowBudget N) N <
      |(Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, f y ∂P ∈
        equalTailed ((windowRule Q₀ ha.le N).terminalLaw f N (samplePrefix N ω)) α} - (1 - α)| := by
  refine eventually_lt_coverage_error Q₀ P ha hf hB hvP hα (Γ := fun n m => C * samplingRate m n)
    (fun n m m' h => by simp only [samplingRate, h n le_rfl]) ?_
  have h1 : Tendsto (fun n : ℕ => (1 / n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    have h2 := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).tendsto 0
    rw [Real.zero_rpow (by norm_num)] at h2
    exact h2.comp (tendsto_const_div_atTop_nhds_zero_nat 1)
  simpa only [samplingRate, Pi.zero_apply, add_zero, mul_zero] using h1.const_mul C

end Rule

end CovarianceLoss.Intervention
