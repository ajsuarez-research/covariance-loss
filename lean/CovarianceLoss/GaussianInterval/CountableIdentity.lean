import CovarianceLoss.GaussianInterval.RareCollapse
import CovarianceLoss.GaussianInterval.WindowEvents
import CovarianceLoss.Intervention.HilbertCoverage
import Mathlib.Data.Nat.Nth













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.Interior
open CovarianceLoss.Intervention (Mixture Calibrated calibrated_of_ae pointFeature
  norm_pointFeature)
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u v

section SupportPartition

open Classical in
 
noncomputable def supportPoint (P : Measure ℕ) (j : ℕ) : ℕ := Nat.nth (fun x => P {x} ≠ 0) j

open Classical in
 
noncomputable def supportCell (P : Measure ℕ) (J : ℕ) (y : ℕ) : Fin (J + 1) :=
  if h : ∃ j : Fin J, y = supportPoint P j then h.choose.castSucc else Fin.last J

variable {P : Measure ℕ} (hP : {x : ℕ | P {x} ≠ 0}.Infinite)

include hP

theorem measure_supportPoint_ne_zero (j : ℕ) : P {supportPoint P j} ≠ 0 :=
  Nat.nth_mem_of_infinite (p := fun x => P {x} ≠ 0) hP j

theorem strictMono_supportPoint : StrictMono (supportPoint P) :=
  Nat.nth_strictMono (p := fun x => P {x} ≠ 0) hP

theorem range_supportPoint : range (supportPoint P) = {x : ℕ | P {x} ≠ 0} :=
  Nat.range_nth_of_infinite (p := fun x => P {x} ≠ 0) hP

theorem supportCell_supportPoint {J : ℕ} (j : Fin J) :
    supportCell P J (supportPoint P j) = j.castSucc := by
  have h : ∃ i : Fin J, supportPoint P j = supportPoint P i := ⟨j, rfl⟩
  rw [supportCell, dite_eq_left h]
  exact congrArg _ (Fin.ext ((strictMono_supportPoint hP).injective h.choose_spec).symm)

 
theorem supportCell_preimage_castSucc {J : ℕ} (j : Fin J) :
    supportCell P J ⁻¹' {j.castSucc} = {supportPoint P j} := by
  ext y
  rw [mem_preimage, mem_singleton_iff, mem_singleton_iff]
  refine ⟨fun h => ?_, fun h => by rw [h, supportCell_supportPoint hP]⟩
  by_cases hy : ∃ i : Fin J, y = supportPoint P i
  · obtain ⟨i, hi⟩ := hy
    rw [hi, supportCell_supportPoint hP] at h
    rw [hi, Fin.castSucc_injective _ h]
  · rw [supportCell, dite_eq_right hy] at h
    exact absurd h (Fin.castSucc_lt_last j).ne'

omit hP in
 
theorem supportCell_preimage_last {J : ℕ} :
    supportCell P J ⁻¹' {Fin.last J} = {y | ∀ j : Fin J, y ≠ supportPoint P j} := by
  ext y
  rw [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  by_cases hy : ∃ i : Fin J, y = supportPoint P i
  · rw [supportCell, dite_eq_left hy]
    exact ⟨fun h => absurd h (Fin.castSucc_lt_last _).ne, fun h => absurd hy.choose_spec (h _)⟩
  · rw [supportCell, dite_eq_right hy]
    exact ⟨fun _ j hj => hy ⟨j, hj⟩, fun _ => rfl⟩

 
theorem positiveCells_supportCell (J : ℕ) : PositiveCells P (supportCell P J) where
  measurable := Measurable.of_discrete
  ne_zero j := by
    induction j using Fin.lastCases with
    | last =>
      rw [supportCell_preimage_last]
      refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (measure_supportPoint_ne_zero hP J))
        (measure_mono (singleton_subset_iff.2 fun j hj => ?_)))
      exact j.isLt.ne' ((strictMono_supportPoint hP).injective hj)
    | cast j =>
      rw [supportCell_preimage_castSucc hP]
      exact measure_supportPoint_ne_zero hP j

end SupportPartition

namespace HarmonicRule

section EveryHistory

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
  (ha : 0 < a) {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : E → H} {B : ℝ}

 
theorem featureLoss_polyaRule [StandardBorelSpace E] [Nonempty E]
    (hΦ : StronglyMeasurable Φ) (n : ℕ) (x : Fin n → E) :
    (polyaRule Q₀ ha).featureLoss Φ n x = 0 := by
  have h (k : ℕ) (z : History (Fin n → E) E k) : (polyaRule Q₀ ha).stepDeficit Φ n k z = 0 := by
    have h1 (y : E) : (polyaRule Q₀ ha).futureSmoothing n k (z, y) = Measure.dirac y := by
      rw [futureSmoothing, Kernel.comap_apply]
      exact polyaRule_smoothing Q₀ ha _ _ y
    rw [stepDeficit, kernelLoss]
    refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans (integral_zero _ _)
    change featureVariance ((polyaRule Q₀ ha).futureSmoothing n k (z, y)) Φ = 0
    have h2 : ∫ x, ‖Φ x‖ ^ 2 ∂(Measure.dirac y) = ‖Φ y‖ ^ 2 :=
      integral_dirac' (fun x => ‖Φ x‖ ^ 2) y (hΦ.norm.pow 2)
    rw [h1, featureVariance, h2, integral_dirac' _ _ hΦ, sub_self]
  simp only [featureLoss, pathLoss, h, integral_zero, zero_div, tsum_zero, mul_zero]

omit [CompleteSpace H] in
 
noncomputable def identityMixture [MeasurableSingletonClass E] : Mixture (polyaRule Q₀ ha) where
  weight _ _ := 0
  kernel _ := Kernel.deterministic Prod.snd measurable_snd
  markov_kernel _ := inferInstance
  measurable_weight _ := measurable_const
  weight_nonneg _ _ := le_rfl
  weight_le_one _ _ := zero_le_one
  invariant i x := by
    have h : (Kernel.deterministic Prod.snd measurable_snd : Kernel ((Fin i → E) × E) E).sectR x =
        Kernel.id := by
      ext y : 1
      rw [Kernel.sectR_apply, Kernel.deterministic_apply, Kernel.id_apply]
    rw [h, Measure.id_comp]
  smoothing_eq i x y := by
    rw [polyaRule_smoothing, sub_zero, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul,
      add_zero]

end EveryHistory

section Countable

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a)

 
theorem half_tvDist_polyaRule_le {n : ℕ} (hn : 0 < n) (ω : ℕ → E) :
    tvDist ((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) (empiricalLaw (samplePrefix n ω)) / 2 ≤
      a / (a + n) := by
  have h := half_tvDist_le_used (identityMixture Q₀ ha) ha.le hn ω
  have h1 : (identityMixture Q₀ ha).used n (samplePrefix n ω) = 0 :=
    Finset.sum_eq_zero fun i _ => rfl
  rwa [h1, add_zero] at h

 
theorem ae_tendsto_half_tvDist_polyaRule [Countable E] (P : Measure E) [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      tvDist ((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) P / 2) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_half_tvDist_empiricalLaw P] with ω h1
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg tvDist_nonneg two_pos.le) ?_
    (by simpa using (tendsto_const_div_add_nat (a := a) a).add h1)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : NeZero n := ⟨hn.ne'⟩
  have h3 := tvDist_triangle ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))
    (empiricalLaw (samplePrefix n ω)) P
  have h4 := half_tvDist_polyaRule_le Q₀ ha hn ω
  linarith

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : E → H} {B : ℝ}

 
theorem norm_sqrt_smul_centering_polyaRule_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (n : ℕ) (ω : ℕ → E) :
    ‖√n • (∫ y, Φ y ∂((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) -
      empiricalMean Φ n (samplePrefix n ω))‖ ≤ 2 * a * B * (√n / (a + n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : NeZero n := ⟨hn.ne'⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (ω 0))
  have h1 : empiricalMean Φ n (samplePrefix n ω) =
      ∫ y, Φ y ∂(empiricalLaw (samplePrefix n ω)) := by
    rw [empiricalLaw, integral_weightedAtoms (samplePrefix n ω) (w := fun _ => (n : ℝ)⁻¹)
      (fun _ => by positivity) hΦ, empiricalMean, Finset.smul_sum]
  rw [h1, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_sub_le_tvDist hΦ hB)
    (Real.sqrt_nonneg _)).trans ?_
  have h2 := mul_le_mul_of_nonneg_left (half_tvDist_polyaRule_le Q₀ ha hn ω)
    (mul_nonneg (mul_nonneg two_pos.le hB0) (Real.sqrt_nonneg n))
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_)) <;> ring

variable [Countable E] [StandardBorelSpace E] [Nonempty E] {P : Measure E} [IsProbabilityMeasure P]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem ae_tendsto_traceNorm_polyaRule (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      traceNorm (featureCovariance ((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) Φ -
        featureCovariance P Φ)) atTop (𝓝 0) := by
  have hΦ : StronglyMeasurable Φ := StronglyMeasurable.of_discrete
  filter_upwards [ae_tendsto_half_tvDist_polyaRule Q₀ ha P] with ω hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    fun n => traceNorm_featureCovariance_sub_le ((polyaRule Q₀ ha).opinion n (samplePrefix n ω)) P
      hΦ hB
  have h := ENNReal.tendsto_ofReal (hω.const_mul (6 * B ^ 2))
  rwa [mul_zero, ENNReal.ofReal_zero] at h




theorem calibrated_polyaRule (hB : ∀ y, ‖Φ y‖ ≤ B) : Calibrated (polyaRule Q₀ ha) P Φ := by
  have hΦ : StronglyMeasurable Φ := StronglyMeasurable.of_discrete
  refine calibrated_of_ae _ ha hΦ hB (ae_tendsto_traceNorm_polyaRule Q₀ ha hB)
    (ae_of_all _ fun ω => by simp only [featureLoss_polyaRule Q₀ ha hΦ]; exact tendsto_const_nhds)
      (tendstoInMeasure_of_tendsto_ae (fun n => ?_) (ae_of_all _ fun ω => ?_))
  · exact (((hΦ.integral_kernel (κ := (polyaRule Q₀ ha).opinion n)).comp_measurable
      (measurable_samplePrefix n)).sub ((Intervention.stronglyMeasurable_empiricalMean hΦ
        n).comp_measurable (measurable_samplePrefix n))).const_smul _ |>.aestronglyMeasurable
  · exact squeeze_zero_norm (fun n => norm_sqrt_smul_centering_polyaRule_le Q₀ ha hΦ hB n ω)
      (tendsto_const_mul_sqrt_div ha _)

end Countable

end HarmonicRule







theorem countable_identity_noncontiguity (P : Measure ℕ) [IsProbabilityMeasure P]
    (hP : {x : ℕ | P {x} ≠ 0}.Infinite) (Q₀ : Measure ℕ) [IsProbabilityMeasure Q₀] {a : ℝ}
    (ha : 0 < a) :
    (∀ i (x : Fin i → ℕ) y, (HarmonicRule.polyaRule Q₀ ha).smoothing i (x, y) = Measure.dirac y) ∧
    (∃ A : ℕ → Set (ℕ → ℕ), (∀ n, MeasurableSet[prefixFiltration ℕ (2 * n)] (A n)) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) (A n)) atTop (𝓝 0) ∧
      Tendsto (fun n => hybridLaw (HarmonicRule.polyaRule Q₀ ha) P n (A n)) atTop (𝓝 1)) ∧
    ¬ WindowContiguity (HarmonicRule.polyaRule Q₀ ha) P 2 ∧
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (Φ : ℕ → H) (B : ℝ),
        (∀ y, ‖Φ y‖ ≤ B) → Calibrated (HarmonicRule.polyaRule Q₀ ha) P Φ := by
  have hc (J : ℕ) : ∃ c : ℕ → Fin (J + 1), PositiveCells P c :=
    ⟨supportCell P J, positiveCells_supportCell hP J⟩
  exact ⟨HarmonicRule.polyaRule_smoothing Q₀ ha, exists_separating_events Q₀ ha hc,
    not_windowContiguity_polyaRule Q₀ ha hc,
    fun Φ B hB => HarmonicRule.calibrated_polyaRule Q₀ ha hB⟩

section PointMasses

open scoped lp

noncomputable local instance : MeasurableSpace ℓ²(ℕ, ℝ) := borel _

local instance : BorelSpace ℓ²(ℕ, ℝ) := ⟨rfl⟩




theorem countable_identity_pointFeature (P : Measure ℕ) [IsProbabilityMeasure P]
    (hP : {x : ℕ | P {x} ≠ 0}.Infinite) (Q₀ : Measure ℕ) [IsProbabilityMeasure Q₀] {a : ℝ}
    (ha : 0 < a) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    featureCovariance P pointFeature ≠ 0 ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, pointFeature y ∂P ∈
        (HarmonicRule.polyaRule Q₀ ha).credibleBall pointFeature α n (samplePrefix n ω)}) atTop
          (𝓝 (ENNReal.ofReal (1 - α))) := by
  have h1 : featureCovariance P pointFeature ≠ 0 := by
    intro h
    have h2 := inner_featureCovariance_pointFeature P (supportPoint P 0)
    rw [h, zero_apply, inner_zero_right] at h2
    have h3 (j : ℕ) : 0 < P.real {supportPoint P j} :=
      ENNReal.toReal_pos (measure_supportPoint_ne_zero hP j) (measure_ne_top _ _)
    have h4 : supportPoint P 0 ≠ supportPoint P 1 :=
      (strictMono_supportPoint hP zero_lt_one).ne
    have h5 : P.real {supportPoint P 0} + P.real {supportPoint P 1} ≤ 1 := by
      rw [← measureReal_union (by simpa using h4) (measurableSet_singleton _)]
      exact measureReal_le_one
    have h6 := mul_pos (h3 0) (by linarith [h3 1] : 0 < 1 - P.real {supportPoint P 0})
    linarith
  exact ⟨h1, (HarmonicRule.calibrated_polyaRule Q₀ ha
    fun y => (norm_pointFeature y).le).ball h1 α hα⟩

end PointMasses

end CovarianceLoss.GaussianInterval
