import CovarianceLoss.GaussianInterval.ContinuationCollapse
import CovarianceLoss.GaussianInterval.RareFreeze
import CovarianceLoss.Intervention.CountableState












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open CovarianceLoss.Intervention (pointFeature inner_pointFeature norm_pointFeature
  stronglyMeasurable_pointFeature)
open scoped ENNReal Topology RealInnerProductSpace

universe u

section Series

 
theorem summable_exp_neg_mul_sqrt {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ => Real.exp (-(c * √n)) := by
  have h1 : Summable fun n : ℕ => 24 / c ^ 4 * (1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  refine Summable.of_norm_bounded_eventually_nat h1 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < c * √n := mul_pos hc (Real.sqrt_pos.2 hn0)
  have h2 := Real.pow_div_factorial_le_exp (c * √n) hs.le 4
  have h3 : (c * √n) ^ 4 = c ^ 4 * (n : ℝ) ^ 2 := by
    rw [mul_pow, show (√(n : ℝ)) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt hn0.le]
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h3, h4] at h2
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg]
  refine (inv_anti₀ (by positivity) h2).trans_eq ?_
  field_simp

end Series

section Sample

variable {P : Measure ℕ} [IsProbabilityMeasure P] {c₀ : ℝ}
  (hP : ∀ x : ℕ, P.real {x} = c₀ * ((x : ℝ) + 1) ^ (-(17 / 16) : ℝ))

include hP

open scoped Classical in


theorem ae_eventually_le_hitCount :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ n : ℕ in atTop,
      8 * √2 * c₀ / 3 * √n ≤ (hitCount (Ici ((2 * n) ^ 8)) (samplePrefix n ω) : ℝ) := by
  have hc := powerLaw_const_pos hP
  set c₁ : ℝ := 8 * √2 * c₀ with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set p : ℕ → ℝ := fun n => P.real (Ici ((2 * n) ^ 8)) with hp
  have hlim : ∀ᶠ n : ℕ in atTop, 2 * c₁ / 3 < √n * p n :=
    (tendsto_sqrt_mul_powerLaw_tail hP).eventually_const_lt (by linarith)
  have hmul (n : ℕ) : (n : ℝ) * p n = √n * (√n * p n) := by
    rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hsum : Summable fun n : ℕ => Real.exp (-(n * p n / 8)) := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_exp_neg_mul_sqrt (by positivity : 0 < c₁ / 12)) ?_
    filter_upwards [hlim] with n hn
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, hmul]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left hn.le (Real.sqrt_nonneg (n : ℝ))
    linarith
  have hBC : ∑' n : ℕ, (Measure.infinitePi fun _ : ℕ => P)
      {ω | (hitCount (Ici ((2 * n) ^ 8)) (samplePrefix n ω) : ℝ) ≤ n * p n / 2} ≠ ∞ := by
    refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (infinitePi_real_hitCount_le P measurableSet_Ici n)
  filter_upwards [ae_eventually_notMem hBC] with ω hω
  filter_upwards [hω, hlim] with n h1 h2
  rw [not_le, hmul] at h1
  have h3 := mul_le_mul_of_nonneg_left h2.le (Real.sqrt_nonneg (n : ℝ))
  linarith

end Sample

namespace HarmonicRule

variable {a : ℝ} (Q₀ : Measure ℕ) [IsProbabilityMeasure Q₀] (ha : 0 < a)
  {P : Measure ℕ} [IsProbabilityMeasure P] {c₀ : ℝ}
  (hP : ∀ x : ℕ, P.real {x} = c₀ * ((x : ℝ) + 1) ^ (-(17 / 16) : ℝ))

include hP

 
theorem ae_eventually_le_real_largeSeen :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ n : ℕ in atTop, 2 * √2 * c₀ * √n ≤
      (a + n) * ((rareRule Q₀ ha).opinion n (samplePrefix n ω)).real
        (largeSeen n (samplePrefix n ω)) := by
  classical
  have hc := powerLaw_const_pos hP
  filter_upwards [ae_eventually_le_hitCount hP, (rareWeight_eLpNorm_le hP).1] with ω h1 h2
  have h3 : ∀ᶠ n : ℕ in atTop, rareWeight ω ≤ 2 * √2 * c₀ / 3 * √n := by
    have h4 : Tendsto (fun n : ℕ => 2 * √2 * c₀ / 3 * √n) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    exact h4.eventually_ge_atTop _
  filter_upwards [h1, h3] with n h4 h5
  have h6 := hitCount_sub_used_le (refreshMixture Q₀ ha.le measurableSet_rareFrozen) ha.le
    (measurableSet_largeSeen n (samplePrefix n ω)) n ω
  rw [hitCount_largeSeen, used_refreshMixture] at h6
  have h7 := sum_rareFrozen_le h2 n
  refine le_trans ?_ h6
  linarith

section Collapse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : ℕ → H} {B : ℝ}
  (hB : ∀ y, ‖Φ y‖ ≤ B)

include hB

 
theorem ae_tendsto_mul_sq_terminal_error_rareRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ => n *
      ∫ y, ‖(rareRule Q₀ ha).terminalFeature Φ n (samplePrefix n ω) y -
        ∫ z, Φ z ∂(rareRule Q₀ ha).opinion n (samplePrefix n ω)‖ ^ 2
          ∂(continuation ((rareRule Q₀ ha).future n) (samplePrefix n ω))) atTop (𝓝 0) := by
  have hc := powerLaw_const_pos hP
  filter_upwards [ae_eventually_le_real_largeSeen Q₀ ha hP] with ω hω
  set c₃ : ℝ := 2 * √2 * c₀ / (a + 2) with hc₃
  have hc₃0 : 0 < c₃ := by positivity
  set r : ℕ → ℕ := fun n => ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊ with hr
  have hq : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hq2 : Tendsto (fun n : ℕ => Real.exp (-(c₃ * (n : ℝ) ^ (1 / 4 : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₃0)
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  refine squeeze_zero' (g := fun n : ℕ => 4 * B ^ 2 * ((n : ℝ) ^ (-(1 / 4) : ℝ) + (n : ℝ)⁻¹) +
    B ^ 2 * Real.exp (-(c₃ * (n : ℝ) ^ (1 / 4 : ℝ))) + B ^ 2 * (n : ℝ)⁻¹)
    (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg n)
      (integral_nonneg fun _ => sq_nonneg _)) ?_ ?_
  · filter_upwards [hω, eventually_ge_atTop 2] with n h1 hn
    have hn0 : (0 : ℝ) < n := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hn1 : (1 : ℝ) ≤ n := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    have hss : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
    have hrn : r n ≤ n := by
      refine Nat.ceil_le.2 ?_
      calc (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = n := Real.rpow_one _
    have hrn2 : n + r n ≤ n ^ 2 := by nlinarith
    have hδ : c₃ / √n * (a + 2 * n) ≤ (a + n) * ((rareRule Q₀ ha).opinion n
        (samplePrefix n ω)).real (largeSeen n (samplePrefix n ω)) := by
      refine le_trans ?_ h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hs]
      have h2 : a + 2 * n ≤ (a + 2) * n := by nlinarith
      calc c₃ * (a + 2 * n) ≤ c₃ * ((a + 2) * n) := mul_le_mul_of_nonneg_left h2 hc₃0.le
        _ = 2 * √2 * c₀ * n := by
            rw [hc₃]
            field_simp
        _ = 2 * √2 * c₀ * √n * √n := by rw [mul_assoc (2 * √2 * c₀), hss]
    have h3 := integral_sq_terminal_error_rareRule_le Q₀ ha hB hδ hrn hrn2
    have hr1 : (n : ℝ) ^ (3 / 4 : ℝ) ≤ r n := Nat.le_ceil _
    have hr2 : (r n : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h4 : c₃ * (n : ℝ) ^ (1 / 4 : ℝ) ≤ c₃ / √n * r n := by
      have h5 : (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) / √n := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn0]
        norm_num
      rw [h5]
      calc c₃ * ((n : ℝ) ^ (3 / 4 : ℝ) / √n) ≤ c₃ * (r n / √n) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr1 hs.le) hc₃0.le
        _ = c₃ / √n * r n := by ring
    have h6 : (n : ℝ) * (4 * B ^ 2 * r n / (a + n + 1) ^ 2) ≤
        4 * B ^ 2 * ((n : ℝ) ^ (-(1 / 4) : ℝ) + (n : ℝ)⁻¹) := by
      have h7 : (n : ℝ) ^ (-(1 / 4) : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) / n := by
        rw [← Real.rpow_sub_one hn0.ne']
        norm_num
      have h8 : (n : ℝ) ^ 2 ≤ (a + n + 1) ^ 2 := pow_le_pow_left₀ hn0.le (by linarith) 2
      calc (n : ℝ) * (4 * B ^ 2 * r n / (a + n + 1) ^ 2)
          ≤ n * (4 * B ^ 2 * r n / (n : ℝ) ^ 2) := by gcongr
        _ = 4 * B ^ 2 * (r n / n) := by field_simp
        _ ≤ 4 * B ^ 2 * (((n : ℝ) ^ (3 / 4 : ℝ) + 1) / n) := by gcongr
        _ = 4 * B ^ 2 * ((n : ℝ) ^ (-(1 / 4) : ℝ) + (n : ℝ)⁻¹) := by
            rw [h7]
            field_simp
    have h9 : (n : ℝ) * (B ^ 2 * Real.exp (-(c₃ / √n * r n)) / (a + n + r n + 1)) ≤
        B ^ 2 * Real.exp (-(c₃ * (n : ℝ) ^ (1 / 4 : ℝ))) := by
      have h10 : (n : ℝ) / (a + n + r n + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ r n := Nat.cast_nonneg _
        linarith
      calc (n : ℝ) * (B ^ 2 * Real.exp (-(c₃ / √n * r n)) / (a + n + r n + 1))
          = n / (a + n + r n + 1) * (B ^ 2 * Real.exp (-(c₃ / √n * r n))) := by ring
        _ ≤ 1 * (B ^ 2 * Real.exp (-(c₃ * (n : ℝ) ^ (1 / 4 : ℝ)))) := by
            refine mul_le_mul h10 (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.2 (neg_le_neg h4)) (sq_nonneg B)) (by positivity) zero_le_one
        _ = B ^ 2 * Real.exp (-(c₃ * (n : ℝ) ^ (1 / 4 : ℝ))) := one_mul _
    have h11 : (n : ℝ) * (B ^ 2 / (a + (n : ℝ) ^ 2 + 1)) ≤ B ^ 2 * (n : ℝ)⁻¹ := by
      calc (n : ℝ) * (B ^ 2 / (a + (n : ℝ) ^ 2 + 1)) ≤ n * (B ^ 2 / (n : ℝ) ^ 2) := by
            have h12 : (n : ℝ) ^ 2 ≤ a + (n : ℝ) ^ 2 + 1 := by linarith
            gcongr
        _ = B ^ 2 * (n : ℝ)⁻¹ := by field_simp
    refine (mul_le_mul_of_nonneg_left h3 hn0.le).trans ?_
    rw [mul_add, mul_add]
    exact add_le_add (add_le_add h6 h9) h11
  · simpa using (((hq.add hinv).const_mul (4 * B ^ 2)).add (hq2.const_mul (B ^ 2))).add
      (hinv.const_mul (B ^ 2))

 
theorem ae_tendsto_featureLoss_rareRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      (rareRule Q₀ ha).featureLoss Φ n (samplePrefix n ω)) atTop (𝓝 (featureVariance P Φ)) := by
  have hΦ : StronglyMeasurable Φ := StronglyMeasurable.of_discrete
  filter_upwards [ae_tendsto_mul_sq_terminal_error_rareRule Q₀ ha hP hB,
    ae_tendsto_featureVariance_rareRule Q₀ ha hP hB] with ω h1 h2
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) / (a + n + 1)) atTop (𝓝 1) := by
    have h4 : Tendsto (fun n : ℕ => 1 - (a + 1) / (a + n + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1
        (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)))
    rw [sub_zero] at h4
    refine h4.congr fun n => ?_
    have : a + n + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h5 := (h3.mul h2).sub h1
  rw [one_mul, sub_zero] at h5
  refine h5.congr fun n => ?_
  have h6 := (rareRule Q₀ ha).integral_norm_sq_terminalFeature ha hΦ n (samplePrefix n ω)
    (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB))
  simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)] at h6
  rw [integral_const_mul] at h6
  rw [h6, sub_sub_cancel]

 
theorem terminalConcentrates_rareRule : (rareRule Q₀ ha).TerminalConcentrates P Φ := by
  have hΦ : StronglyMeasurable Φ := StronglyMeasurable.of_discrete
  refine TerminalConcentrates.of_second_moment ha hΦ hB
    (GaussianInterval.vanishesInProbability_of_ae (fun n => measurable_of_countable _) ?_)
  filter_upwards [ae_tendsto_mul_sq_terminal_error_rareRule Q₀ ha hP hB] with ω h1
  have h2 := ENNReal.tendsto_ofReal h1.abs
  rw [abs_zero, ENNReal.ofReal_zero] at h2
  refine h2.congr fun n => ?_
  have h6 := (rareRule Q₀ ha).integral_norm_sq_terminalFeature ha hΦ n (samplePrefix n ω)
    (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB))
  simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)] at h6
  rw [integral_const_mul] at h6
  rw [h6, sub_zero]

 
theorem tendsto_credibleBall_rareRule (hC : featureCovariance P Φ ≠ 0) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, Φ y ∂P ∈
      (rareRule Q₀ ha).credibleBall Φ α n (samplePrefix n ω)}) atTop (𝓝 0) :=
  tendsto_measure_credibleBall_zero StronglyMeasurable.of_discrete hB
    (tendstoInMeasure_centering_rareRule Q₀ ha hP hB) (terminalConcentrates_rareRule Q₀ ha hP hB)
      hC hα

 
theorem tendsto_equalTailed_rareRule {ℓ : H} (hℓ : 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ⟪ℓ, ∫ y, Φ y ∂P⟫ ∈ equalTailed
      ((rareRule Q₀ ha).terminalLaw (fun y => ⟪ℓ, Φ y⟫) n (samplePrefix n ω)) α}) atTop (𝓝 0) :=
  tendsto_measure_equalTailed_zero StronglyMeasurable.of_discrete hB
    (tendstoInMeasure_centering_rareRule Q₀ ha hP hB) (terminalConcentrates_rareRule Q₀ ha hP hB)
      ha hℓ hα

end Collapse

end HarmonicRule

section PointFeature

open scoped lp

 
theorem inner_featureCovariance_pointFeature {E : Type u} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E] [MeasurableSpace ℓ²(E, ℝ)] [BorelSpace ℓ²(E, ℝ)]
    (P : Measure E) [IsProbabilityMeasure P] (x : E) :
    ⟪pointFeature x, featureCovariance P pointFeature (pointFeature x)⟫ =
      P.real {x} * (1 - P.real {x}) := by
  have h1 (y : E) : ⟪pointFeature x, pointFeature y⟫ =
      ({x} : Set E).indicator (fun _ => (1 : ℝ)) y := by
    classical
    rw [inner_pointFeature]
    by_cases h : y = x
    · rw [h, indicator_of_mem (mem_singleton x), pointFeature, lp.single_apply_self]
    · rw [indicator_of_notMem h, pointFeature, lp.single_apply_ne _ _ _ (Ne.symm h)]
  have h2 : ∀ y, ‖({x} : Set E).indicator (fun _ => (1 : ℝ)) y‖ ^ 2 =
      ({x} : Set E).indicator (fun _ => (1 : ℝ)) y := fun y => by
    by_cases h : y ∈ ({x} : Set E)
    · rw [indicator_of_mem h, norm_one, one_pow]
    · rw [indicator_of_notMem h, norm_zero, zero_pow two_ne_zero]
  rw [real_inner_comm, featureCovariance_diagonal (MemLp.of_bound
    stronglyMeasurable_pointFeature.aestronglyMeasurable 1
      (ae_of_all _ fun y => (norm_pointFeature y).le))]
  simp only [h1]
  rw [featureVariance]
  simp only [h2]
  rw [integral_indicator_const _ (measurableSet_singleton x), smul_eq_mul, mul_one,
    Real.norm_of_nonneg measureReal_nonneg]
  ring

end PointFeature










theorem countable_full_sequence_collapse (P : Measure ℕ) [IsProbabilityMeasure P] {c₀ : ℝ}
    (hP : ∀ x : ℕ, P.real {x} = c₀ * ((x : ℝ) + 1) ^ (-(17 / 16) : ℝ)) {a : ℝ} (ha : 0 < a) :
    (∀ n x, ((HarmonicRule.rareRule P ha).smoothing n).sectR x ∘ₘ
        (HarmonicRule.rareRule P ha).opinion n x = (HarmonicRule.rareRule P ha).opinion n x) ∧
      (∀ n (x : Fin n → ℕ) (y : ℕ), (x ∈ rareFrozen n →
          (HarmonicRule.rareRule P ha).smoothing n (x, y) =
            (HarmonicRule.rareRule P ha).opinion n x) ∧
        (x ∉ rareFrozen n →
          (HarmonicRule.rareRule P ha).smoothing n (x, y) = Measure.dirac y)) ∧
      (∀ n (x : Fin n → ℕ), 0 < (Measure.pi fun _ : Fin n => P).real {x}) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
        √n * (tvDist ((HarmonicRule.rareRule P ha).opinion n (samplePrefix n ω))
          (empiricalLaw (samplePrefix n ω)) / 2)) atTop (𝓝 0)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun ω : ℕ → ℕ =>
        √n * (tvDist ((HarmonicRule.rareRule P ha).opinion n (samplePrefix n ω))
          (empiricalLaw (samplePrefix n ω)) / 2)) 2 (Measure.infinitePi fun _ : ℕ => P)) atTop
        (𝓝 0) ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : ℕ → H} {B : ℝ},
        (∀ y, ‖Φ y‖ ≤ B) →
          (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
            (HarmonicRule.rareRule P ha).featureLoss Φ n (samplePrefix n ω)) atTop
              (𝓝 (featureVariance P Φ))) ∧
          ∀ α ∈ Ioo (0 : ℝ) 1,
            (featureCovariance P Φ ≠ 0 → Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
              {ω | ∫ y, Φ y ∂P ∈ (HarmonicRule.rareRule P ha).credibleBall Φ α n
                (samplePrefix n ω)}) atTop (𝓝 0)) ∧
            ∀ ℓ : H, 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫ → Tendsto (fun n =>
              (Measure.infinitePi fun _ : ℕ => P) {ω | ⟪ℓ, ∫ y, Φ y ∂P⟫ ∈ equalTailed
                ((HarmonicRule.rareRule P ha).terminalLaw (fun y => ⟪ℓ, Φ y⟫) n
                  (samplePrefix n ω)) α}) atTop (𝓝 0) := by
  refine ⟨fun n x => (HarmonicRule.rareRule P ha).invariant n x,
    fun n x y => ⟨fun h => HarmonicRule.rareRule_smoothing_of_mem P ha h y,
      fun h => HarmonicRule.rareRule_smoothing_of_notMem P ha h y⟩,
    fun n x => powerLaw_pi_singleton_pos hP x,
    HarmonicRule.ae_tendsto_sqrt_mul_half_tvDist_rareRule P ha hP,
    HarmonicRule.tendsto_eLpNorm_sqrt_mul_half_tvDist_rareRule P ha hP, ?_⟩
  intro H _ _ _ _ _ _ Φ B hB
  exact ⟨HarmonicRule.ae_tendsto_featureLoss_rareRule P ha hP hB, fun α hα =>
    ⟨fun hC => HarmonicRule.tendsto_credibleBall_rareRule P ha hP hB hC hα.1,
      fun ℓ hℓ => HarmonicRule.tendsto_equalTailed_rareRule P ha hP hB hℓ hα⟩⟩

section PointMasses

open scoped lp

noncomputable local instance : MeasurableSpace ℓ²(ℕ, ℝ) := borel _

local instance : BorelSpace ℓ²(ℕ, ℝ) := ⟨rfl⟩




theorem countable_collapse_pointFeature (P : Measure ℕ) [IsProbabilityMeasure P] {c₀ : ℝ}
    (hP : ∀ x : ℕ, P.real {x} = c₀ * ((x : ℝ) + 1) ^ (-(17 / 16) : ℝ)) {a : ℝ} (ha : 0 < a)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    featureCovariance P pointFeature ≠ 0 ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, pointFeature y ∂P ∈
        (HarmonicRule.rareRule P ha).credibleBall pointFeature α n (samplePrefix n ω)}) atTop
          (𝓝 0) := by
  have h1 : featureCovariance P pointFeature ≠ 0 := by
    intro h
    have h2 := inner_featureCovariance_pointFeature P 0
    rw [h, zero_apply, inner_zero_right] at h2
    have h3 := powerLaw_pos hP 0
    have h4 := powerLaw_pos hP 1
    have h5 : P.real {0} + P.real {1} ≤ 1 := by
      rw [← measureReal_union (by simp) (measurableSet_singleton 1)]
      exact measureReal_le_one
    have h6 := mul_pos h3 (by linarith : 0 < 1 - P.real {0})
    linarith
  exact ⟨h1, HarmonicRule.tendsto_credibleBall_rareRule P ha hP
    (fun y => (norm_pointFeature y).le) h1 hα.1⟩

end PointMasses

end CovarianceLoss.GaussianInterval
