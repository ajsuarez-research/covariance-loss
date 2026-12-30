import CovarianceLoss.Intervention.FairCoin
import CovarianceLoss.Intervention.HilbertCLT
import CovarianceLoss.Intervention.PolicyRule
import CovarianceLoss.SpectralCollapse.GainAsymptotics
import CovarianceLoss.SpectralCollapse.StepSampling











namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.Intervention CovarianceLoss.SpectralCollapse
open CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

section Sign

 
def signValue (b : Bool) : ℝ := if b then 1 else -1

theorem signValue_not (b : Bool) : signValue (!b) = -signValue b := by
  cases b <;> simp [signValue]

theorem abs_signValue (b : Bool) : |signValue b| = 1 := by
  cases b <;> simp [signValue]

theorem signValue_mul_self (b : Bool) : signValue b * signValue b = 1 := by
  cases b <;> simp [signValue]

theorem integral_fairCoin_eq (g : Bool → ℝ) :
    ∫ b, g b ∂Intervention.fairCoin = (g true + g false) / 2 := by
  have h (b : Bool) : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
    Integrable.of_finite.smul_measure (by simp)
  rw [Intervention.fairCoin, integral_add_measure (h _) (h _), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

 
noncomputable def signMean (Q : Measure Bool) : ℝ := ∫ y, signValue y ∂Q

variable (Q : Measure Bool) [IsProbabilityMeasure Q]

theorem abs_signMean_le : |signMean Q| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (f := signValue) (C := 1) (μ := Q)
    (ae_of_all _ fun b => (abs_signValue b).le)
  rwa [probReal_univ, mul_one] at h

theorem measureReal_singleton_eq (b : Bool) : Q.real {b} = (1 + signValue b * signMean Q) / 2 := by
  have h1 := integral_fintype (μ := Q) (f := fun _ : Bool => (1 : ℝ)) Integrable.of_finite
  have h2 := integral_fintype (μ := Q) (f := signValue) Integrable.of_finite
  rw [Fintype.sum_bool] at h1 h2
  rw [integral_const, probReal_univ] at h1
  simp only [smul_eq_mul, mul_one] at h1 h2
  rw [signMean, h2]
  cases b <;> simp only [signValue] <;> norm_num <;> linarith

end Sign

section Reflection

variable {L q : ℝ}

 
noncomputable def reflectStrength (L q : ℝ) : ℝ := min L ((1 - |q|) / (1 + |q|))

theorem reflectStrength_nonneg (hL : 0 ≤ L) (hq : |q| ≤ 1) : 0 ≤ reflectStrength L q :=
  le_min hL (div_nonneg (by linarith) (by positivity))

theorem reflectStrength_le (L q : ℝ) : reflectStrength L q ≤ L := min_le_left _ _

theorem one_add_reflectStrength_mul_le (L q : ℝ) :
    (1 + reflectStrength L q) * (1 + |q|) ≤ 2 := by
  have h1 : 0 < 1 + |q| := by positivity
  have h2 : reflectStrength L q ≤ (1 - |q|) / (1 + |q|) := min_le_right _ _
  rw [le_div_iff₀ h1] at h2
  linarith

 
theorem sub_reflectStrength_le (hL1 : L ≤ 1) (q : ℝ) : L - reflectStrength L q ≤ 2 * |q| := by
  have h0 := abs_nonneg q
  have h1 : 0 < 1 + |q| := by positivity
  have h2 : L - 2 * |q| ≤ reflectStrength L q := by
    refine le_min (by linarith) ((le_div_iff₀ h1).2 ?_)
    nlinarith
  linarith

 
noncomputable def flipWeight (L q : ℝ) (y : Bool) : ℝ :=
  (1 + reflectStrength L q) * (1 - signValue y * q) / 2

theorem flipWeight_nonneg (hL : 0 ≤ L) (hq : |q| ≤ 1) (y : Bool) : 0 ≤ flipWeight L q y := by
  have h1 := reflectStrength_nonneg hL hq
  have h2 := abs_le.1 hq
  rw [flipWeight]
  refine div_nonneg (mul_nonneg (by linarith) ?_) zero_le_two
  cases y <;> simp only [signValue] <;> norm_num <;> linarith

theorem flipWeight_le_one (hL : 0 ≤ L) (hq : |q| ≤ 1) (y : Bool) : flipWeight L q y ≤ 1 := by
  have h1 := reflectStrength_nonneg hL hq
  have h3 : 1 - signValue y * q ≤ 1 + |q| := by
    have h4 := abs_le.1 (le_refl |q|)
    cases y <;> simp only [signValue] <;> norm_num <;> linarith
  have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 + reflectStrength L q)
  rw [flipWeight]
  linarith [one_add_reflectStrength_mul_le L q]

 
theorem comp_eq_of_flow (Q : Measure Bool) [IsProbabilityMeasure Q] (K : Kernel Bool Bool)
    {w : Bool → ℝ} (h0 : ∀ y, 0 ≤ w y) (h1 : ∀ y, w y ≤ 1)
    (hK : ∀ y, K y = ENNReal.ofReal (1 - w y) • Measure.dirac y +
      ENNReal.ofReal (w y) • Measure.dirac (!y))
    (hflow : w true * Q.real {true} = w false * Q.real {false}) : K ∘ₘ Q = Q := by
  have h2 (y : Bool) : ENNReal.ofReal (w y) * Q {y} = ENNReal.ofReal (w y * Q.real {y}) := by
    rw [ENNReal.ofReal_mul (h0 y), ofReal_measureReal]
  have h3 : ENNReal.ofReal (w true) * Q {true} = ENNReal.ofReal (w false) * Q {false} := by
    rw [h2, h2, hflow]
  have hs (y : Bool) := ofReal_one_sub_add (h0 y) (h1 y)
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.bind_apply (measurableSet_singleton b) K.aemeasurable, lintegral_fintype,
    Fintype.sum_bool]
  simp only [hK, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton b)]
  cases b
  · simp only [Set.indicator, Set.mem_singleton_iff, Bool.not_true, Bool.not_false,
      reduceCtorEq, ite_true, ite_false, mul_zero, zero_add, add_zero, Pi.one_apply, mul_one]
    rw [h3, ← add_mul, add_comm, hs, one_mul]
  · simp only [Set.indicator, Set.mem_singleton_iff, Bool.not_true, Bool.not_false,
      reduceCtorEq, ite_true, ite_false, mul_zero, zero_add, add_zero, Pi.one_apply, mul_one]
    rw [← h3, ← add_mul, hs, one_mul]

theorem measurable_flipWeight (L : ℝ) (n : ℕ) (Q : Kernel (Fin n → Bool) Bool) :
    Measurable fun z : (Fin n → Bool) × Bool => flipWeight L (signMean (Q z.1)) z.2 :=
  measurable_of_countable _

 
noncomputable def flipNext (n : ℕ) : Kernel ((Fin n → Bool) × Bool) Bool :=
  Kernel.deterministic (fun z => !z.2) (measurable_of_countable _)

instance (n : ℕ) : IsMarkovKernel (flipNext n) := by
  rw [flipNext]
  infer_instance

theorem flipNext_apply (n : ℕ) (z : (Fin n → Bool) × Bool) :
    flipNext n z = Measure.dirac (!z.2) :=
  Kernel.deterministic_apply _ _



noncomputable def reflectionKernel (L : ℝ) (n : ℕ) (Q : Kernel (Fin n → Bool) Bool) :
    Kernel ((Fin n → Bool) × Bool) Bool :=
  blend (fun z => flipWeight L (signMean (Q z.1)) z.2) (measurable_flipWeight L n Q)
    (keepNext Bool n) (flipNext n)

theorem reflectionKernel_apply (L : ℝ) (n : ℕ) (Q : Kernel (Fin n → Bool) Bool)
    (x : Fin n → Bool) (y : Bool) : reflectionKernel L n Q (x, y) =
      ENNReal.ofReal (1 - flipWeight L (signMean (Q x)) y) • Measure.dirac y +
        ENNReal.ofReal (flipWeight L (signMean (Q x)) y) • Measure.dirac (!y) := by
  rw [reflectionKernel, blend_apply, keepNext_apply, flipNext_apply]

theorem isMarkovKernel_reflectionKernel (hL : 0 ≤ L) (n : ℕ) (Q : Kernel (Fin n → Bool) Bool)
    (hQ : IsMarkovKernel Q) : IsMarkovKernel (reflectionKernel L n Q) := by
  have h0 (z : (Fin n → Bool) × Bool) : 0 ≤ flipWeight L (signMean (Q z.1)) z.2 :=
    flipWeight_nonneg hL (abs_signMean_le (Q z.1)) z.2
  have h1 (z : (Fin n → Bool) × Bool) : flipWeight L (signMean (Q z.1)) z.2 ≤ 1 :=
    flipWeight_le_one hL (abs_signMean_le (Q z.1)) z.2
  exact isMarkovKernel_blend (measurable_flipWeight L n Q) h0 h1 (keepNext Bool n) (flipNext n)

theorem invariant_reflectionKernel (hL : 0 ≤ L) (n : ℕ) (Q : Kernel (Fin n → Bool) Bool)
    (hQ : IsMarkovKernel Q) (x : Fin n → Bool) :
    (reflectionKernel L n Q).sectR x ∘ₘ Q x = Q x := by
  refine comp_eq_of_flow (Q x) _ (w := flipWeight L (signMean (Q x)))
    (fun y => flipWeight_nonneg hL (abs_signMean_le (Q x)) y)
    (fun y => flipWeight_le_one hL (abs_signMean_le (Q x)) y) (fun y => ?_) ?_
  · rw [Kernel.sectR_apply, reflectionKernel_apply]
  · rw [measureReal_singleton_eq, measureReal_singleton_eq, flipWeight, flipWeight]
    simp only [signValue]
    norm_num
    ring

 
noncomputable def reflection (L : ℝ) (hL : 0 ≤ L) : Policy Bool where
  kernel := reflectionKernel L
  markov := isMarkovKernel_reflectionKernel hL
  invariant := invariant_reflectionKernel hL

 
theorem integral_reflection (hL : 0 ≤ L) (n : ℕ) (Q : Kernel (Fin n → Bool) Bool)
    [IsMarkovKernel Q] (x : Fin n → Bool) (y : Bool) :
    ∫ z, signValue z ∂(reflectionKernel L n Q (x, y)) =
      (1 + reflectStrength L (signMean (Q x))) * signMean (Q x) -
        reflectStrength L (signMean (Q x)) * signValue y := by
  have h0 := flipWeight_nonneg hL (abs_signMean_le (Q x)) y
  have h1 := flipWeight_le_one hL (abs_signMean_le (Q x)) y
  have hi (c : ℝ) (b : Bool) : Integrable signValue (ENNReal.ofReal c • Measure.dirac b) :=
    Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top
  rw [reflectionKernel_apply, integral_add_measure (hi _ _) (hi _ _), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal h0, signValue_not, flipWeight]
  simp only [smul_eq_mul]
  linear_combination ((1 + reflectStrength L (signMean (Q x))) * signMean (Q x)) *
    signValue_mul_self y

 
theorem measureReal_reflectionKernel (hL : 0 ≤ L) (n : ℕ) (Q : Kernel (Fin n → Bool) Bool)
    [hQ : IsMarkovKernel Q] (x : Fin n → Bool) (y b : Bool) :
    (reflectionKernel L n Q (x, y)).real {b} =
      (1 + reflectStrength L (signMean (Q x))) * (Q x).real {b} -
        reflectStrength L (signMean (Q x)) * if b = y then 1 else 0 := by
  have := isMarkovKernel_reflectionKernel hL n Q hQ
  have h : signMean (reflectionKernel L n Q (x, y)) =
      (1 + reflectStrength L (signMean (Q x))) * signMean (Q x) -
        reflectStrength L (signMean (Q x)) * signValue y := integral_reflection hL n Q x y
  rw [measureReal_singleton_eq, measureReal_singleton_eq, h]
  cases b <;> cases y <;> simp only [signValue] <;> norm_num <;> ring

end Reflection

section Rule

variable {L a : ℝ}

 
noncomputable def criticalWeight (L : ℝ) : ℝ := (2 * (1 + L))⁻¹

theorem criticalWeight_pos (hL : 0 ≤ L) : 0 < criticalWeight L := by
  rw [criticalWeight]
  positivity

 
theorem criticalWeight_mul (hL : 0 ≤ L) : criticalWeight L * (1 + L) = 1 / 2 := by
  have h : 1 + L ≠ 0 := by positivity
  rw [criticalWeight]
  field_simp

theorem criticalWeight_le (hL : 0 ≤ L) : criticalWeight L ≤ 1 / 2 := by
  nlinarith [criticalWeight_mul hL, criticalWeight_pos hL]

 
noncomputable def criticalWeights (hL : 0 ≤ L) : Weights Bool :=
  Weights.const (fun _ => criticalWeight L) (fun _ => (criticalWeight_pos hL).le)
    fun _ => (criticalWeight_le hL).trans (by norm_num)

variable (hL : 0 ≤ L) (Q₀ : Measure Bool) [IsProbabilityMeasure Q₀] (ha : 0 ≤ a)

 
noncomputable def criticalRule : HarmonicRule Bool a :=
  (Policy.mix (criticalWeights hL) (reflection L hL)).rule Q₀ ha

 
noncomputable def criticalMixture : Mixture (criticalRule hL Q₀ ha) :=
  Policy.mixture (criticalWeights hL) (reflection L hL) Q₀ ha

theorem criticalMixture_weight (n : ℕ) (x : Fin n → Bool) :
    (criticalMixture hL Q₀ ha).weight n x = criticalWeight L :=
  rfl

 
theorem used_criticalMixture (n : ℕ) (x : Fin n → Bool) :
    (criticalMixture hL Q₀ ha).used n x = criticalWeight L * n := by
  rw [Mixture.used]
  simp_rw [criticalMixture_weight hL Q₀ ha]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem withinBudget_criticalMixture :
    (criticalMixture hL Q₀ ha).WithinBudget fun n => criticalWeight L * n :=
  fun n x => (used_criticalMixture hL Q₀ ha n x).le

 
noncomputable def criticalMean (n : ℕ) (x : Fin n → Bool) : ℝ :=
  signMean ((criticalRule hL Q₀ ha).opinion n x)

theorem abs_criticalMean_le (n : ℕ) (x : Fin n → Bool) : |criticalMean hL Q₀ ha n x| ≤ 1 := by
  have := (criticalRule hL Q₀ ha).markov_opinion n
  exact abs_signMean_le _

theorem integral_criticalMixture_kernel (n : ℕ) (x : Fin n → Bool) (y : Bool) :
    ∫ z, signValue z ∂((criticalMixture hL Q₀ ha).kernel n (x, y)) =
      (1 + reflectStrength L (criticalMean hL Q₀ ha n x)) * criticalMean hL Q₀ ha n x -
        reflectStrength L (criticalMean hL Q₀ ha n x) * signValue y := by
  have := (criticalRule hL Q₀ ha).markov_opinion n
  exact integral_reflection hL n ((criticalRule hL Q₀ ha).opinion n) x y

 
noncomputable def criticalOperators :
    (criticalMixture hL Q₀ ha).BoundedOperators signValue L where
  op n x := -reflectStrength L (criticalMean hL Q₀ ha n x) • ContinuousLinearMap.id ℝ ℝ
  norm_op_le n x := by
    have h0 := reflectStrength_nonneg hL (abs_criticalMean_le hL Q₀ ha n x)
    rw [norm_smul, norm_neg, Real.norm_of_nonneg h0, ContinuousLinearMap.norm_id, mul_one]
    exact reflectStrength_le _ _
  criterion n x := by
    have hs : StronglyMeasurable signValue := (measurable_of_countable signValue).stronglyMeasurable
    refine (operatorCriterion_iff hs (fun y => (abs_signValue y).le)
      ((criticalMixture hL Q₀ ha).stronglyMeasurable_kernel_average hs n x)).2 fun y z => ?_
    rw [integral_criticalMixture_kernel, integral_criticalMixture_kernel]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring

 
noncomputable def criticalGain (n : ℕ) (x : Fin n → Bool) : ℝ :=
  1 - criticalWeight L * (1 + reflectStrength L (criticalMean hL Q₀ ha n x))

theorem half_le_criticalGain (n : ℕ) (x : Fin n → Bool) :
    1 / 2 ≤ criticalGain hL Q₀ ha n x := by
  have h1 := mul_le_mul_of_nonneg_left (reflectStrength_le L (criticalMean hL Q₀ ha n x))
    (criticalWeight_pos hL).le
  rw [criticalGain]
  linarith [criticalWeight_mul hL]

theorem criticalGain_le_one (n : ℕ) (x : Fin n → Bool) : criticalGain hL Q₀ ha n x ≤ 1 := by
  have h1 := reflectStrength_nonneg hL (abs_criticalMean_le hL Q₀ ha n x)
  have h2 := criticalWeight_pos hL
  rw [criticalGain]
  nlinarith

 
theorem criticalGain_sub_half_le (hL1 : L ≤ 1) (n : ℕ) (x : Fin n → Bool) :
    criticalGain hL Q₀ ha n x - 1 / 2 ≤ |criticalMean hL Q₀ ha n x| := by
  have h1 := mul_le_mul_of_nonneg_left (sub_reflectStrength_le hL1 (criticalMean hL Q₀ ha n x))
    (criticalWeight_pos hL).le
  have h2 := mul_le_mul_of_nonneg_right (criticalWeight_le hL)
    (abs_nonneg (criticalMean hL Q₀ ha n x))
  rw [criticalGain]
  linarith [criticalWeight_mul hL]

 
theorem criticalMean_succ (n : ℕ) (ω : ℕ → Bool) :
    (a + n + 1) * criticalMean hL Q₀ ha (n + 1) (samplePrefix (n + 1) ω) =
      (a + n + 1 - criticalGain hL Q₀ ha n (samplePrefix n ω)) *
          criticalMean hL Q₀ ha n (samplePrefix n ω) +
        criticalGain hL Q₀ ha n (samplePrefix n ω) * signValue (ω n) := by
  have hs : StronglyMeasurable signValue := (measurable_of_countable signValue).stronglyMeasurable
  have hB (y : Bool) : ‖signValue y‖ ≤ 1 := (abs_signValue y).le
  have h1 := (criticalRule hL Q₀ ha).smul_opinion_succ ha hs hB n ω
  have h2 := (criticalMixture hL Q₀ ha).displacement_eq hs hB n (samplePrefix n ω) (ω n)
  rw [HarmonicRule.displacement, sub_eq_iff_eq_add, integral_criticalMixture_kernel,
    criticalMixture_weight] at h2
  rw [h2, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h1
  have h3 (m : ℕ) (x : Fin m → Bool) :
      ∫ y, signValue y ∂((criticalRule hL Q₀ ha).opinion m x) = criticalMean hL Q₀ ha m x := rfl
  rw [h3, h3] at h1
  push_cast at h1
  rw [criticalGain]
  linear_combination h1

end Rule

section StepAlgebra

variable {t c q s : ℝ}

 
noncomputable def stepMean (t c q s : ℝ) : ℝ := ((t + 1 - c) * q + c * s) / (t + 1)

theorem second_step (ht : 0 ≤ t) (c q : ℝ) :
    (t + 1) * ((stepMean t c q 1 ^ 2 + stepMean t c q (-1) ^ 2) / 2) =
      t * q ^ 2 + ((1 - 2 * c) * q ^ 2 + c ^ 2 * (1 + q ^ 2) / (t + 1)) := by
  have h : t + 1 ≠ 0 := by positivity
  rw [stepMean, stepMean]
  field_simp
  ring

theorem fourth_step (ht : 0 ≤ t) (h0 : 1 / 2 ≤ c) (h1 : c ≤ 1) (hq : |q| ≤ 1) :
    (t + 1) ^ 2 * ((stepMean t c q 1 ^ 4 + stepMean t c q (-1) ^ 4) / 2) ≤
      t ^ 2 * q ^ 4 + 7 * q ^ 2 + 1 / (t + 1) ^ 2 := by
  have h : t + 1 ≠ 0 := by positivity
  have h2 : (t + 1) ^ 2 * ((stepMean t c q 1 ^ 4 + stepMean t c q (-1) ^ 4) / 2) =
      ((t + 1 - c) ^ 4 * q ^ 4 + 6 * ((t + 1 - c) * c) ^ 2 * q ^ 2 + c ^ 4) / (t + 1) ^ 2 := by
    rw [stepMean, stepMean]
    field_simp
    ring
  have h3 : (t + 1 - c) ^ 4 ≤ (t + 1) ^ 2 * (t ^ 2 + 1 / 2) := by
    have h4 : (t + 1 - c) ^ 4 ≤ (t + 1 / 2) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h5 : (t + 1) ^ 2 * (t ^ 2 + 1 / 2) - (t + 1 / 2) ^ 4 = t / 2 + 7 / 16 := by ring
    linarith
  have h4 : ((t + 1 - c) * c) ^ 2 ≤ (t + 1) ^ 2 := by
    refine pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) ?_ 2
    nlinarith
  have h5 : c ^ 4 ≤ 1 := pow_le_one₀ (by linarith) h1
  have h6 : q ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg q) hq
  have h7 : q ^ 4 ≤ q ^ 2 := by nlinarith [sq_nonneg q]
  have h8 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ q ^ 4)
  have h9 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ q ^ 2)
  have h10 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ (t + 1) ^ 2)
  rw [h2, div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity)]
  nlinarith

 
theorem abs_remainder_le (ht : 0 ≤ t) (h0 : 1 / 2 ≤ c) (h1 : c ≤ 1) (hq : |q| ≤ 1)
    (hc : c - 1 / 2 ≤ |q|) (hs : 0 < s) :
    |(1 - 2 * c) * q ^ 2 + c ^ 2 * (1 + q ^ 2) / (t + 1) - 1 / 4 / (t + 1)| ≤
      s * q ^ 2 + s⁻¹ * q ^ 4 + 3 / 2 * (s + s⁻¹ * q ^ 2) / (t + 1) := by
  have h4 : q ^ 4 = |q| ^ 4 := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, ← sq_abs q]
    ring
  rw [h4, ← sq_abs q]
  set z := |q| with hz
  have hz0 : 0 ≤ z := abs_nonneg q
  have ht1 : 0 < t + 1 := by positivity
  have hs1 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs.ne'
  have a1 : (2 * c - 1) * z ^ 2 ≤ 2 * z ^ 3 := by
    have := mul_le_mul_of_nonneg_right hc (sq_nonneg z)
    nlinarith
  have a2 : 0 ≤ (2 * c - 1) * z ^ 2 := mul_nonneg (by linarith) (sq_nonneg z)
  have b1 : 0 ≤ c ^ 2 * (1 + z ^ 2) - 1 / 4 := by nlinarith [sq_nonneg (c * z)]
  have b2 : c ^ 2 * (1 + z ^ 2) - 1 / 4 ≤ 3 * z := by
    have h5 : c ^ 2 - 1 / 4 ≤ 3 / 2 * z := by nlinarith
    have h6 : c ^ 2 * z ^ 2 ≤ z := by
      have h7 : c ^ 2 ≤ 1 := pow_le_one₀ (by linarith) h1
      nlinarith [mul_le_mul_of_nonneg_right h7 (sq_nonneg z)]
    nlinarith
  have c1 : 2 * z ^ 3 ≤ s * z ^ 2 + s⁻¹ * z ^ 4 := by
    have h5 : s * z ^ 2 + s⁻¹ * z ^ 4 - 2 * z ^ 3 = s⁻¹ * (s * z - z ^ 2) ^ 2 := by
      linear_combination (2 * z ^ 3 - s * z ^ 2) * hs1
    have h6 : 0 ≤ s⁻¹ * (s * z - z ^ 2) ^ 2 := by positivity
    linarith
  have c2 : 2 * z ≤ s + s⁻¹ * z ^ 2 := by
    have h5 : s + s⁻¹ * z ^ 2 - 2 * z = s⁻¹ * (s - z) ^ 2 := by
      linear_combination (2 * z - s) * hs1
    have h6 : 0 ≤ s⁻¹ * (s - z) ^ 2 := by positivity
    linarith
  have d1 : (c ^ 2 * (1 + z ^ 2) - 1 / 4) / (t + 1) ≤ 3 / 2 * (s + s⁻¹ * z ^ 2) / (t + 1) :=
    div_le_div_of_nonneg_right (by linarith) ht1.le
  have d2 : 0 ≤ (c ^ 2 * (1 + z ^ 2) - 1 / 4) / (t + 1) := div_nonneg b1 ht1.le
  have e1 : (1 - 2 * c) * z ^ 2 + c ^ 2 * (1 + z ^ 2) / (t + 1) - 1 / 4 / (t + 1) =
      -((2 * c - 1) * z ^ 2) + (c ^ 2 * (1 + z ^ 2) - 1 / 4) / (t + 1) := by ring
  rw [e1, abs_le]
  constructor <;> linarith

theorem remainder_le (ht : 0 ≤ t) (h0 : 1 / 2 ≤ c) (h1 : c ≤ 1) (hq : |q| ≤ 1) :
    (1 - 2 * c) * q ^ 2 + c ^ 2 * (1 + q ^ 2) / (t + 1) ≤ 2 / (t + 1) := by
  have h6 : q ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg q) hq
  have h7 : c ^ 2 ≤ 1 := pow_le_one₀ (by linarith) h1
  have h8 : (1 - 2 * c) * q ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg q)
  have h9 : c ^ 2 * (1 + q ^ 2) / (t + 1) ≤ 2 / (t + 1) :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg q]) (by positivity)
  linarith

 
theorem quarter_step (ht : 0 ≤ t) :
    t ^ (1 / 4 : ℝ) + (t + 1) ^ (1 / 4 : ℝ) / (4 * (t + 1)) ≤ (t + 1) ^ (1 / 4 : ℝ) := by
  have h1 : 0 < t + 1 := by positivity
  have h2 : (-1 : ℝ) ≤ -(t + 1)⁻¹ := neg_le_neg (inv_le_one_of_one_le₀ (by linarith))
  have h3 := rpow_one_add_le_one_add_mul_self h2 (p := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have h4 : 1 + -(t + 1)⁻¹ = t / (t + 1) := by
    field_simp
    ring
  have h5 : 0 < (t + 1) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h1 _
  rw [h4, Real.div_rpow ht h1.le, div_le_iff₀ h5] at h3
  have h6 : (t + 1) ^ (1 / 4 : ℝ) / (4 * (t + 1)) =
      1 / 4 * (t + 1)⁻¹ * (t + 1) ^ (1 / 4 : ℝ) := by
    field_simp
  rw [h6]
  linarith

end StepAlgebra

section Growth

variable {a : ℝ}

 
theorem le_of_quarter_increments (ha : 0 ≤ a) {x : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : ℕ, x (i + 1) ≤ x i + C * ((a + i + 1) ^ (1 / 4 : ℝ) / (a + i + 1))) (n : ℕ) :
    x n ≤ x 0 + 4 * C * (a + n) ^ (1 / 4 : ℝ) := by
  induction n with
  | zero =>
    have h1 : 0 ≤ (a + (0 : ℕ)) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by simpa using ha) _
    have h2 := mul_nonneg (mul_nonneg zero_le_four hC) h1
    linarith
  | succ n ih =>
    have h1 := quarter_step (t := a + n) (by positivity)
    have h2 := h n
    have h3 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by
      push_cast
      ring
    have h4 : (a + n + 1) ^ (1 / 4 : ℝ) / (4 * (a + n + 1)) =
        1 / 4 * ((a + n + 1) ^ (1 / 4 : ℝ) / (a + n + 1)) := by
      have h5 : a + n + 1 ≠ 0 := by positivity
      field_simp
    rw [h4] at h1
    have h5 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_four hC)
    rw [h3]
    linarith

theorem le_div_mul_rpow (ha : 0 < a) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    b ≤ b / a ^ (1 / 4 : ℝ) * (a + n) ^ (1 / 4 : ℝ) := by
  have h1 : 0 < a ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ha _
  have h2 : a ^ (1 / 4 : ℝ) ≤ (a + n) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow ha.le (by simp) (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  exact mul_le_mul_of_nonneg_left h2 hb

theorem remainder_bound {t w g m₂ m₄ A B k : ℝ} (hw : 0 < w) (ht : t = w ^ 2) (hg : 0 < g)
    (hm : 0 ≤ m₂) (h2 : t * m₂ ≤ A * g) (h4 : t ^ 2 * m₄ ≤ B * g) (hk : 1 ≤ k * g) :
    w⁻¹ * m₂ + w * m₄ + 3 / 2 * (w⁻¹ + w * m₂) / (t + 1) ≤
      (A + B + 3 / 2 * (k + A)) * (g / (t * w)) := by
  subst ht
  have h2' : m₂ ≤ A * g / w ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h4' : m₄ ≤ B * g / (w ^ 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have e1 : w⁻¹ * m₂ ≤ A * (g / (w ^ 2 * w)) := by
    refine (mul_le_mul_of_nonneg_left h2' (by positivity)).trans_eq ?_
    field_simp
  have e2 : w * m₄ ≤ B * (g / (w ^ 2 * w)) := by
    refine (mul_le_mul_of_nonneg_left h4' hw.le).trans_eq ?_
    field_simp
  have e3 : 3 / 2 * (w⁻¹ + w * m₂) / (w ^ 2 + 1) ≤ 3 / 2 * (k + A) * (g / (w ^ 2 * w)) := by
    have f1 : 0 ≤ 3 / 2 * (w⁻¹ + w * m₂) := by positivity
    have f2 : 3 / 2 * (w⁻¹ + w * m₂) / (w ^ 2 + 1) ≤ 3 / 2 * (w⁻¹ + w * m₂) / w ^ 2 :=
      div_le_div_of_nonneg_left f1 (by positivity) (by linarith)
    have f3 : w⁻¹ ≤ w⁻¹ * (k * g) := le_mul_of_one_le_right (by positivity) hk
    have f4 : w * m₂ ≤ w * (A * g / w ^ 2) := mul_le_mul_of_nonneg_left h2' hw.le
    refine f2.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add f3 f4)
      (by norm_num)) (by positivity)).trans_eq ?_)
    field_simp
  linarith

 
theorem summable_quarter (ha : 0 < a) :
    Summable fun n : ℕ => (a + n) ^ (1 / 4 : ℝ) / ((a + n) * √(a + n)) := by
  have h1 := (Real.summable_one_div_nat_add_rpow a (5 / 4)).2 (by norm_num)
  refine h1.congr fun n => ?_
  have ht : 0 < a + n := by positivity
  have h2 : 0 < (a + n) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos ht _
  have h3 : (a + n) * √(a + n) = (a + n) ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [add_comm (n : ℝ) a, abs_of_pos ht, h3, div_eq_div_iff h2.ne' (Real.rpow_pos_of_pos ht _).ne',
    one_mul, ← Real.rpow_add ht]
  norm_num

end Growth

section Moments

variable {L a : ℝ} (hL : 0 ≤ L) (Q₀ : Measure Bool) [IsProbabilityMeasure Q₀] (ha : 0 ≤ a)

theorem integrable_samplePrefix (n : ℕ) (g : (Fin n → Bool) → ℝ) :
    Integrable (fun ω => g (samplePrefix n ω)) coinLaw :=
  (Integrable.of_finite (f := g) (μ := coinLaw.map (samplePrefix n))).comp_measurable
    (measurable_samplePrefix n)

 
noncomputable def secondMoment (n : ℕ) : ℝ :=
  ∫ ω, criticalMean hL Q₀ ha n (samplePrefix n ω) ^ 2 ∂coinLaw

 
noncomputable def fourthMoment (n : ℕ) : ℝ :=
  ∫ ω, criticalMean hL Q₀ ha n (samplePrefix n ω) ^ 4 ∂coinLaw

theorem secondMoment_nonneg (n : ℕ) : 0 ≤ secondMoment hL Q₀ ha n :=
  integral_nonneg fun _ => sq_nonneg _

theorem criticalMean_sq_le_one (n : ℕ) (x : Fin n → Bool) :
    criticalMean hL Q₀ ha n x ^ 2 ≤ 1 := by
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_criticalMean_le hL Q₀ ha n x)

theorem secondMoment_le_one (n : ℕ) : secondMoment hL Q₀ ha n ≤ 1 := by
  have h := integral_mono (integrable_samplePrefix n fun x => criticalMean hL Q₀ ha n x ^ 2)
    (integrable_const (1 : ℝ)) fun ω => criticalMean_sq_le_one hL Q₀ ha n (samplePrefix n ω)
  rwa [integral_const, probReal_univ, one_smul] at h

theorem fourthMoment_le_one (n : ℕ) : fourthMoment hL Q₀ ha n ≤ 1 := by
  have h := integral_mono (integrable_samplePrefix n fun x => criticalMean hL Q₀ ha n x ^ 4)
    (integrable_const (1 : ℝ)) fun ω => by
      have h1 := criticalMean_sq_le_one hL Q₀ ha n (samplePrefix n ω)
      have h2 : criticalMean hL Q₀ ha n (samplePrefix n ω) ^ 4 =
        (criticalMean hL Q₀ ha n (samplePrefix n ω) ^ 2) ^ 2 := by ring
      simp only [h2]
      exact pow_le_one₀ (sq_nonneg _) h1
  rwa [integral_const, probReal_univ, one_smul] at h

theorem criticalMean_succ_eq (n : ℕ) (ω : ℕ → Bool) :
    criticalMean hL Q₀ ha (n + 1) (samplePrefix (n + 1) ω) =
      stepMean (a + n) (criticalGain hL Q₀ ha n (samplePrefix n ω))
        (criticalMean hL Q₀ ha n (samplePrefix n ω)) (signValue (ω n)) := by
  have h : a + n + 1 ≠ 0 := by positivity
  rw [stepMean, eq_div_iff h, mul_comm, criticalMean_succ]

 
theorem integral_comp_criticalMean_succ (F : ℝ → ℝ) (n : ℕ) :
    ∫ ω, F (criticalMean hL Q₀ ha (n + 1) (samplePrefix (n + 1) ω)) ∂coinLaw =
      ∫ ω, (F (stepMean (a + n) (criticalGain hL Q₀ ha n (samplePrefix n ω))
          (criticalMean hL Q₀ ha n (samplePrefix n ω)) 1) +
        F (stepMean (a + n) (criticalGain hL Q₀ ha n (samplePrefix n ω))
          (criticalMean hL Q₀ ha n (samplePrefix n ω)) (-1))) / 2 ∂coinLaw := by
  have hm : Measurable fun ω : ℕ → Bool => (samplePrefix n ω, ω n) :=
    (measurable_samplePrefix n).prodMk (measurable_pi_apply n)
  have hi : Integrable (fun z : (Fin n → Bool) × Bool => F (stepMean (a + n)
      (criticalGain hL Q₀ ha n z.1) (criticalMean hL Q₀ ha n z.1) (signValue z.2)))
      (coinLaw.map fun ω => (samplePrefix n ω, ω n)) := Integrable.of_finite
  have h1 := integral_prefix_next_of_integrable Intervention.fairCoin (n := n)
    (G := fun z => F (stepMean (a + n) (criticalGain hL Q₀ ha n z.1)
      (criticalMean hL Q₀ ha n z.1) (signValue z.2)))
    (measurable_of_countable _).stronglyMeasurable (hi.comp_measurable hm)
  have ht : signValue true = 1 := by simp [signValue]
  have hf : signValue false = -1 := by simp [signValue]
  simp only [criticalMean_succ_eq]
  rw [h1]
  simp only [integral_fairCoin_eq, ht, hf]

 
noncomputable def secondRemainder (n : ℕ) (x : Fin n → Bool) : ℝ :=
  (1 - 2 * criticalGain hL Q₀ ha n x) * criticalMean hL Q₀ ha n x ^ 2 +
    criticalGain hL Q₀ ha n x ^ 2 * (1 + criticalMean hL Q₀ ha n x ^ 2) / (a + n + 1)

 
theorem secondMoment_succ (n : ℕ) :
    (a + n + 1) * secondMoment hL Q₀ ha (n + 1) = (a + n) * secondMoment hL Q₀ ha n +
      ∫ ω, secondRemainder hL Q₀ ha n (samplePrefix n ω) ∂coinLaw := by
  have ht : 0 ≤ a + n := by positivity
  rw [secondMoment, integral_comp_criticalMean_succ hL Q₀ ha (fun z => z ^ 2),
    ← integral_const_mul, secondMoment, ← integral_const_mul, ← integral_add
      (integrable_samplePrefix n fun x => (a + n) * criticalMean hL Q₀ ha n x ^ 2)
      (integrable_samplePrefix n fun x => secondRemainder hL Q₀ ha n x)]
  exact integral_congr_ae (ae_of_all _ fun ω => second_step ht _ _)

theorem fourthMoment_succ_le (n : ℕ) :
    (a + n + 1) ^ 2 * fourthMoment hL Q₀ ha (n + 1) ≤ (a + n) ^ 2 * fourthMoment hL Q₀ ha n +
      7 * secondMoment hL Q₀ ha n + 1 / (a + n + 1) ^ 2 := by
  have ht : 0 ≤ a + n := by positivity
  have h4 := integrable_samplePrefix n fun x => (a + n) ^ 2 * criticalMean hL Q₀ ha n x ^ 4
  have h2 := integrable_samplePrefix n fun x => 7 * criticalMean hL Q₀ ha n x ^ 2
  have h0 : Integrable (fun _ : ℕ → Bool => 1 / (a + n + 1) ^ 2) coinLaw := integrable_const _
  have h42 : Integrable (fun ω => (a + n) ^ 2 * criticalMean hL Q₀ ha n (samplePrefix n ω) ^ 4 +
      7 * criticalMean hL Q₀ ha n (samplePrefix n ω) ^ 2) coinLaw := h4.add h2
  have hr : (a + n) ^ 2 * fourthMoment hL Q₀ ha n + 7 * secondMoment hL Q₀ ha n +
      1 / (a + n + 1) ^ 2 = ∫ ω, ((a + n) ^ 2 * criticalMean hL Q₀ ha n (samplePrefix n ω) ^ 4 +
        7 * criticalMean hL Q₀ ha n (samplePrefix n ω) ^ 2 + 1 / (a + n + 1) ^ 2) ∂coinLaw := by
    rw [integral_add h42 h0, integral_add h4 h2, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, fourthMoment, secondMoment]
  rw [hr, fourthMoment, integral_comp_criticalMean_succ hL Q₀ ha (fun z => z ^ 4),
    ← integral_const_mul]
  refine integral_mono (integrable_samplePrefix n fun x => (a + n + 1) ^ 2 *
    ((stepMean (a + n) (criticalGain hL Q₀ ha n x) (criticalMean hL Q₀ ha n x) 1 ^ 4 +
      stepMean (a + n) (criticalGain hL Q₀ ha n x) (criticalMean hL Q₀ ha n x) (-1) ^ 4) / 2))
    (h42.add h0) fun ω => ?_
  exact fourth_step ht (half_le_criticalGain hL Q₀ ha n _) (criticalGain_le_one hL Q₀ ha n _)
    (abs_criticalMean_le hL Q₀ ha n _)

end Moments

section Asymptotics

variable {L a : ℝ} (hL : 0 ≤ L) (Q₀ : Measure Bool) [IsProbabilityMeasure Q₀] (ha : 0 < a)

 
theorem exists_secondMoment_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
    (a + n) * secondMoment hL Q₀ ha.le n ≤ A * (a + n) ^ (1 / 4 : ℝ) := by
  have hg : 0 < a ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ha _
  refine ⟨a / a ^ (1 / 4 : ℝ) + 4 * 2, by positivity, fun n => ?_⟩
  have h1 := le_of_quarter_increments ha.le (C := 2) zero_le_two
    (x := fun n : ℕ => (a + n) * secondMoment hL Q₀ ha.le n) (fun i => by
      have ht : 0 ≤ a + i := by positivity
      have h2 := integral_mono
        (integrable_samplePrefix i fun x => secondRemainder hL Q₀ ha.le i x)
        (integrable_const (2 / (a + i + 1))) fun ω =>
          remainder_le ht (half_le_criticalGain hL Q₀ ha.le i (samplePrefix i ω))
            (criticalGain_le_one hL Q₀ ha.le i (samplePrefix i ω))
            (abs_criticalMean_le hL Q₀ ha.le i (samplePrefix i ω))
      rw [integral_const, probReal_univ, one_smul] at h2
      have h3 : (1 : ℝ) ≤ (a + i + 1) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have h4 : 2 / (a + i + 1) ≤ 2 * ((a + i + 1) ^ (1 / 4 : ℝ) / (a + i + 1)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h5 := secondMoment_succ hL Q₀ ha.le i
      have h6 : a + ((i + 1 : ℕ) : ℝ) = a + i + 1 := by
        push_cast
        ring
      rw [h6, h5]
      linarith) n
  have h2 := le_div_mul_rpow ha n ha.le
  have h3 : a * secondMoment hL Q₀ ha.le 0 ≤ a :=
    mul_le_of_le_one_right ha.le (secondMoment_le_one hL Q₀ ha.le 0)
  have h4 := add_mul (a / a ^ (1 / 4 : ℝ)) (4 * 2) ((a + n) ^ (1 / 4 : ℝ))
  simp only [Nat.cast_zero, add_zero] at h1
  rw [h4]
  linarith

 
theorem exists_fourthMoment_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
    (a + n) ^ 2 * fourthMoment hL Q₀ ha.le n ≤ B * (a + n) ^ (1 / 4 : ℝ) := by
  obtain ⟨A, hA0, hA⟩ := exists_secondMoment_le hL Q₀ ha
  have hg : 0 < a ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ha _
  have hC : 0 ≤ 7 * (A * ((a + 1) / a)) + 1 := by positivity
  refine ⟨a ^ 2 / a ^ (1 / 4 : ℝ) + 4 * (7 * (A * ((a + 1) / a)) + 1), by positivity,
    fun n => ?_⟩
  have h1 := le_of_quarter_increments ha.le (C := 7 * (A * ((a + 1) / a)) + 1) hC
    (x := fun n : ℕ => (a + n) ^ 2 * fourthMoment hL Q₀ ha.le n) (fun i => by
      have ht : 0 < a + i := by positivity
      have h3 : (1 : ℝ) ≤ (a + i + 1) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have h4 : 1 / (a + i + 1) ^ 2 ≤ (a + i + 1) ^ (1 / 4 : ℝ) / (a + i + 1) := by
        refine (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by nlinarith : a + i + 1 ≤ (a + i + 1) ^ 2)).trans ?_
        exact div_le_div_of_nonneg_right h3 (by positivity)
      have h5 : secondMoment hL Q₀ ha.le i ≤
          A * ((a + 1) / a) * ((a + i + 1) ^ (1 / 4 : ℝ) / (a + i + 1)) := by
        have g1 : (a + i) ^ (1 / 4 : ℝ) ≤ (a + i + 1) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow ht.le (by linarith) (by norm_num)
        have g2 : (a + i + 1) / (a + i) ≤ (a + 1) / a := by
          rw [div_le_div_iff₀ ht ha]
          have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          nlinarith
        have g3 : secondMoment hL Q₀ ha.le i ≤ A * (a + i) ^ (1 / 4 : ℝ) / (a + i) := by
          rw [le_div_iff₀ ht]
          linarith [hA i]
        have g4 : A * (a + i) ^ (1 / 4 : ℝ) / (a + i) ≤
            A * (a + i + 1) ^ (1 / 4 : ℝ) / (a + i) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g1 hA0) ht.le
        have g5 : A * (a + i + 1) ^ (1 / 4 : ℝ) / (a + i) =
            A * ((a + i + 1) / (a + i)) * ((a + i + 1) ^ (1 / 4 : ℝ) / (a + i + 1)) := by
          field_simp
        refine (g3.trans g4).trans (g5.trans_le ?_)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g2 hA0) (by positivity)
      have h7 := fourthMoment_succ_le hL Q₀ ha.le i
      have h6 : a + ((i + 1 : ℕ) : ℝ) = a + i + 1 := by
        push_cast
        ring
      rw [h6, add_mul, one_mul]
      linarith) n
  have h2 := le_div_mul_rpow ha n (sq_nonneg a)
  have h3 : a ^ 2 * fourthMoment hL Q₀ ha.le 0 ≤ a ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg a) (fourthMoment_le_one hL Q₀ ha.le 0)
  simp only [Nat.cast_zero, add_zero] at h1
  rw [add_mul]
  linarith

 
theorem exists_abs_secondRemainder_le (hL1 : L ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    |∫ ω, secondRemainder hL Q₀ ha.le n (samplePrefix n ω) ∂coinLaw - 1 / 4 / (a + n + 1)| ≤
      C * ((a + n) ^ (1 / 4 : ℝ) / ((a + n) * √(a + n))) := by
  obtain ⟨A, hA0, hA⟩ := exists_secondMoment_le hL Q₀ ha
  obtain ⟨B, hB0, hB⟩ := exists_fourthMoment_le hL Q₀ ha
  have hg : 0 < a ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ha _
  refine ⟨A + B + 3 / 2 * (1 / a ^ (1 / 4 : ℝ) + A), by positivity, fun n => ?_⟩
  have ht : 0 < a + n := by positivity
  have hw : 0 < √(a + n) := Real.sqrt_pos.2 ht
  have h2 := integrable_samplePrefix n fun x =>
    (√(a + n))⁻¹ * criticalMean hL Q₀ ha.le n x ^ 2
  have h4 := integrable_samplePrefix n fun x =>
    √(a + n) * criticalMean hL Q₀ ha.le n x ^ 4
  have h2' := integrable_samplePrefix n fun x =>
    √(a + n) * criticalMean hL Q₀ ha.le n x ^ 2
  have h0 : Integrable (fun _ : ℕ → Bool => (√(a + n))⁻¹) coinLaw := integrable_const _
  have h02 : Integrable (fun ω => (√(a + n))⁻¹ +
      √(a + n) * criticalMean hL Q₀ ha.le n (samplePrefix n ω) ^ 2) coinLaw := h0.add h2'
  have h24 : Integrable (fun ω => (√(a + n))⁻¹ * criticalMean hL Q₀ ha.le n (samplePrefix n ω) ^ 2 +
      √(a + n) * criticalMean hL Q₀ ha.le n (samplePrefix n ω) ^ 4) coinLaw := h2.add h4
  have h5 : Integrable (fun ω => 3 / 2 * ((√(a + n))⁻¹ +
      √(a + n) * criticalMean hL Q₀ ha.le n (samplePrefix n ω) ^ 2) / (a + n + 1)) coinLaw :=
    (h02.const_mul _).div_const _
  have h6 : ∫ ω, ((√(a + n))⁻¹ * criticalMean hL Q₀ ha.le n (samplePrefix n ω) ^ 2 +
      √(a + n) * criticalMean hL Q₀ ha.le n (samplePrefix n ω) ^ 4 + 3 / 2 * ((√(a + n))⁻¹ +
        √(a + n) * criticalMean hL Q₀ ha.le n (samplePrefix n ω) ^ 2) / (a + n + 1)) ∂coinLaw =
      (√(a + n))⁻¹ * secondMoment hL Q₀ ha.le n + √(a + n) * fourthMoment hL Q₀ ha.le n +
        3 / 2 * ((√(a + n))⁻¹ + √(a + n) * secondMoment hL Q₀ ha.le n) / (a + n + 1) := by
    rw [integral_add h24 h5, integral_add h2 h4, integral_div, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add h0 h2', integral_const_mul,
      integral_const, probReal_univ, one_smul, fourthMoment, secondMoment]
  have hr := integrable_samplePrefix n fun x => secondRemainder hL Q₀ ha.le n x
  have h7 : ∫ ω, secondRemainder hL Q₀ ha.le n (samplePrefix n ω) ∂coinLaw - 1 / 4 / (a + n + 1) =
      ∫ ω, (secondRemainder hL Q₀ ha.le n (samplePrefix n ω) - 1 / 4 / (a + n + 1)) ∂coinLaw := by
    rw [integral_sub hr (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [h7]
  refine (abs_integral_le_integral_abs.trans (integral_mono
    (hr.sub (integrable_const _)).abs (h24.add h5) fun ω => ?_)).trans ?_
  · have h8 := abs_remainder_le ht.le (half_le_criticalGain hL Q₀ ha.le n (samplePrefix n ω))
      (criticalGain_le_one hL Q₀ ha.le n (samplePrefix n ω))
      (abs_criticalMean_le hL Q₀ ha.le n (samplePrefix n ω))
      (criticalGain_sub_half_le hL Q₀ ha.le hL1 n (samplePrefix n ω)) (inv_pos.2 hw)
    rw [inv_inv] at h8
    exact h8
  · refine h6.trans_le ?_
    have h9 := le_div_mul_rpow ha n zero_le_one
    exact remainder_bound hw (Real.sq_sqrt ht.le).symm (Real.rpow_pos_of_pos ht _)
      (secondMoment_nonneg hL Q₀ ha.le n) (hA n) (hB n) h9

 
theorem exists_abs_secondMoment_sub_log_le (hL1 : L ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    |(a + n) * secondMoment hL Q₀ ha.le n - 1 / 4 * Real.log n| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_secondRemainder_le hL Q₀ ha hL1
  have hs := summable_quarter ha
  have hρ (i : ℕ) : 0 ≤ (a + i) ^ (1 / 4 : ℝ) / ((a + i) * √(a + i)) := by positivity
  have hlog : 0 ≤ Real.log (a + 1) := Real.log_nonneg (by linarith)
  have hT : 0 ≤ ∑' i : ℕ, (a + i) ^ (1 / 4 : ℝ) / ((a + i) * √(a + i)) := tsum_nonneg hρ
  refine ⟨a + C * ∑' i : ℕ, (a + i) ^ (1 / 4 : ℝ) / ((a + i) * √(a + i)) +
    1 / 4 * (1 + Real.log (a + 1)), by positivity, fun n => ?_⟩
  have h1 (n : ℕ) : (a + n) * secondMoment hL Q₀ ha.le n =
      a * secondMoment hL Q₀ ha.le 0 + 1 / 4 * ∑ i ∈ range n, (a + i + 1)⁻¹ +
        ∑ i ∈ range n, (∫ ω, secondRemainder hL Q₀ ha.le i (samplePrefix i ω) ∂coinLaw -
          1 / 4 / (a + i + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h6 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by
        push_cast
        ring
      rw [h6, secondMoment_succ hL Q₀ ha.le n, ih, sum_range_succ, sum_range_succ]
      ring
  have h2 : |∑ i ∈ range n, (∫ ω, secondRemainder hL Q₀ ha.le i (samplePrefix i ω) ∂coinLaw -
      1 / 4 / (a + i + 1))| ≤
        C * ∑' i : ℕ, (a + i) ^ (1 / 4 : ℝ) / ((a + i) * √(a + i)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hC i).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun i _ => hρ i) hC0
  have h3 : ∑ i ∈ range n, (a + i + 1)⁻¹ ≤ 1 + Real.log n := sum_le_one_add_log ha.le n
  have h4 : Real.log n - Real.log (a + 1) ≤ ∑ i ∈ range n, (a + i + 1)⁻¹ := by
    refine le_trans ?_ (log_sub_log_le_sum ha.le n)
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using hlog
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      linarith [Real.log_le_log hn0 (by linarith : (n : ℝ) ≤ a + n + 1)]
  have h5 : 0 ≤ a * secondMoment hL Q₀ ha.le 0 :=
    mul_nonneg ha.le (secondMoment_nonneg hL Q₀ ha.le 0)
  have h6 : a * secondMoment hL Q₀ ha.le 0 ≤ a :=
    mul_le_of_le_one_right ha.le (secondMoment_le_one hL Q₀ ha.le 0)
  have h7 := abs_le.1 h2
  rw [h1 n, abs_le]
  constructor <;> linarith [h7.1, h7.2]

end Asymptotics

section Centering

variable {L a : ℝ} (hL : 0 ≤ L) (Q₀ : Measure Bool) [IsProbabilityMeasure Q₀] (ha : 0 < a)

 
theorem mul_integral_empiricalMean_sign_sq {n : ℕ} (hn : 0 < n) :
    n * ∫ ω, empiricalMean signValue n (samplePrefix n ω) ^ 2 ∂coinLaw = 1 := by
  have hs : StronglyMeasurable signValue := (measurable_of_countable signValue).stronglyMeasurable
  have hi : MemLp signValue 2 Intervention.fairCoin :=
    MemLp.of_bound hs.aestronglyMeasurable 1 (ae_of_all _ fun y => (abs_signValue y).le)
  have h0 : ∫ y, signValue y ∂Intervention.fairCoin = 0 := by
    rw [integral_fairCoin_eq]
    norm_num [signValue]
  have hv : featureVariance Intervention.fairCoin signValue = 1 := by
    rw [featureVariance, h0, integral_fairCoin_eq]
    norm_num [signValue]
  have h1 := integral_sq_norm_empiricalMean_sub hs hi hn
  rw [hv, h0] at h1
  rw [← h1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [sub_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg n)]



theorem exists_abs_centering_sub_log_le (hL1 : L ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
    |n * ∫ ω, (criticalMean hL Q₀ ha.le n (samplePrefix n ω) -
        empiricalMean signValue n (samplePrefix n ω)) ^ 2 ∂coinLaw - 1 / 4 * Real.log n| ≤
      C * (1 + √(Real.log n)) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_secondMoment_sub_log_le hL Q₀ ha hL1
  refine ⟨a + 2 * C + 9 / 4, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : √(Real.log n) ^ 2 = Real.log n := Real.sq_sqrt (Real.log_natCast_nonneg n)
  have hr0 := Real.sqrt_nonneg (Real.log n)
  set r := √(Real.log n) with hr
  set R := 1 + r with hR
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hRR : R⁻¹ * R = 1 := inv_mul_cancel₀ hR0.ne'
  have i1 := integrable_samplePrefix n fun x => criticalMean hL Q₀ ha.le n x ^ 2
  have i2 := integrable_samplePrefix n fun x => empiricalMean signValue n x ^ 2
  have i3 := integrable_samplePrefix n fun x =>
    (criticalMean hL Q₀ ha.le n x - empiricalMean signValue n x) ^ 2
  have hV := mul_integral_empiricalMean_sign_sq hn
  have hM : ∫ ω, criticalMean hL Q₀ ha.le n (samplePrefix n ω) ^ 2 ∂coinLaw =
      secondMoment hL Q₀ ha.le n := rfl
  have key (q e : ℝ) : 2 * (q * e) ≤ R⁻¹ * q ^ 2 + R * e ^ 2 ∧
      -(2 * (q * e)) ≤ R⁻¹ * q ^ 2 + R * e ^ 2 := by
    have h1 : R⁻¹ * q ^ 2 + R * e ^ 2 - 2 * (q * e) = R⁻¹ * (q - R * e) ^ 2 := by
      linear_combination (2 * (q * e) - R * e ^ 2) * hRR
    have h2 : R⁻¹ * q ^ 2 + R * e ^ 2 + 2 * (q * e) = R⁻¹ * (q + R * e) ^ 2 := by
      linear_combination (-(2 * (q * e)) - R * e ^ 2) * hRR
    have h3 : 0 ≤ R⁻¹ * (q - R * e) ^ 2 := by positivity
    have h4 : 0 ≤ R⁻¹ * (q + R * e) ^ 2 := by positivity
    constructor <;> linarith
  have up := integral_mono i3 ((i1.const_mul (1 + R⁻¹)).add (i2.const_mul (1 + R))) fun ω => by
    have := (key (criticalMean hL Q₀ ha.le n (samplePrefix n ω))
      (empiricalMean signValue n (samplePrefix n ω))).2
    simp only [Pi.add_apply]
    linarith
  have lo := integral_mono ((i1.const_mul (1 - R⁻¹)).add (i2.const_mul (1 - R))) i3 fun ω => by
    have := (key (criticalMean hL Q₀ ha.le n (samplePrefix n ω))
      (empiricalMean signValue n (samplePrefix n ω))).1
    simp only [Pi.add_apply]
    linarith
  rw [integral_add' (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    hM] at up lo
  have up' := mul_le_mul_of_nonneg_left up hn0.le
  have lo' := mul_le_mul_of_nonneg_left lo hn0.le
  set S := secondMoment hL Q₀ ha.le n with hS
  set V := ∫ ω, empiricalMean signValue n (samplePrefix n ω) ^ 2 ∂coinLaw with hVdef
  set D := ∫ ω, (criticalMean hL Q₀ ha.le n (samplePrefix n ω) -
    empiricalMean signValue n (samplePrefix n ω)) ^ 2 ∂coinLaw with hD
  have hS0 : 0 ≤ S := secondMoment_nonneg hL Q₀ ha.le n
  have hS1 : S ≤ 1 := secondMoment_le_one hL Q₀ ha.le n
  have hSa : a * S ≤ a := mul_le_of_le_one_right ha.le hS1
  have hSa0 : 0 ≤ a * S := mul_nonneg ha.le hS0
  have h1 := abs_le.1 (hC n)
  have hX : n * S ≤ (1 / 4 + C) * R ^ 2 := by nlinarith [h1.2]
  have hX' : R⁻¹ * (n * S) ≤ (1 / 4 + C) * R := by
    refine (mul_le_mul_of_nonneg_left hX (inv_pos.2 hR0).le).trans_eq ?_
    linear_combination ((1 / 4 + C) * R) * hRR
  have hCR : C ≤ C * R := le_mul_of_one_le_right hC0 hR1
  have haR : a ≤ a * R := le_mul_of_one_le_right ha.le hR1
  have e1 : n * ((1 + R⁻¹) * S + (1 + R) * V) = n * S + R⁻¹ * (n * S) + (1 + R) * (n * V) := by
    ring
  have e2 : n * ((1 - R⁻¹) * S + (1 - R) * V) = n * S - R⁻¹ * (n * S) + (1 - R) * (n * V) := by
    ring
  rw [e1, hV] at up'
  rw [e2, hV] at lo'
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2]

 
theorem tendsto_centering_critical (hL1 : L ≤ 1) :
    Tendsto (fun n : ℕ => n * ∫ ω, (criticalMean hL Q₀ ha.le n (samplePrefix n ω) -
      empiricalMean signValue n (samplePrefix n ω)) ^ 2 ∂coinLaw) atTop atTop := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_centering_sub_log_le hL Q₀ ha hL1
  have h1 : Tendsto (fun n : ℕ => √(Real.log n) + -(C + (C + 1) ^ 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h2 := (abs_le.1 (hC n hn)).1
  have h3 : √(Real.log n) ^ 2 = Real.log n := Real.sq_sqrt (Real.log_natCast_nonneg n)
  nlinarith [sq_nonneg (√(Real.log n) / 2 - (C + 1))]

end Centering





theorem exists_rule_critical_slope {L a : ℝ} (hL : 0 ≤ L) (hL1 : L ≤ 1) (ha : 0 < a)
    (Q₀ : Measure Bool) [IsProbabilityMeasure Q₀] :
    ∃ (R : HarmonicRule Bool a) (M : Mixture R) (lam : ℝ), 2 * (1 + L) * lam = 1 ∧
      (∀ x, R.opinion 0 x = Q₀) ∧ M.WithinBudget (fun n => lam * n) ∧
      Nonempty (M.BoundedOperators signValue L) ∧
      Tendsto (fun n : ℕ => n * ∫ ω, (∫ y, signValue y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean signValue n (samplePrefix n ω)) ^ 2 ∂coinLaw) atTop atTop :=
  ⟨criticalRule hL Q₀ ha.le, criticalMixture hL Q₀ ha.le, criticalWeight L,
    by linarith [criticalWeight_mul hL], fun _ => rfl, withinBudget_criticalMixture hL Q₀ ha.le,
    ⟨criticalOperators hL Q₀ ha.le⟩, tendsto_centering_critical hL Q₀ ha hL1⟩

end CovarianceLoss.PrintedSteps
