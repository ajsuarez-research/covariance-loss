import CovarianceLoss.GaussianInterval.BayesianBootstrap
import CovarianceLoss.GaussianInterval.RareRepeat
import CovarianceLoss.GaussianInterval.VariationBounds
import CovarianceLoss.Intervention.Coverage











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Intervention CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology RealInnerProductSpace

universe u

theorem tendsto_inv_sqrt_natCast : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

section Variation

variable {E : Type u} [MeasurableSpace E]

 
theorem real_empiricalLaw {n : ℕ} (x : Fin n → E) {A : Set E} (hA : MeasurableSet A) :
    (empiricalLaw x).real A = empiricalMean (A.indicator fun _ => (1 : ℝ)) n x := by
  have h := integral_weightedAtoms (x := x) (w := fun _ => (n : ℝ)⁻¹) (fun _ => by positivity)
    (Φ := A.indicator fun _ => (1 : ℝ)) (stronglyMeasurable_const.indicator hA)
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_one] at h
  rw [empiricalLaw, h, empiricalMean, Finset.smul_sum]

 
theorem half_tvDist_le_used {a : ℝ} {R : HarmonicRule E a} (M : Mixture R) (ha : 0 ≤ a) {n : ℕ}
    (hn : 0 < n) (ω : ℕ → E) :
    tvDist (R.opinion n (samplePrefix n ω)) (empiricalLaw (samplePrefix n ω)) / 2 ≤
      (a + M.used n (samplePrefix n ω)) / (a + n) := by
  have : NeZero n := ⟨hn.ne'⟩
  refine half_tvDist_le_of_events _ _ fun A hA => ?_
  rw [real_empiricalLaw _ hA]
  exact abs_measureReal_sub_le_used M ha hA hn ω

 
theorem ae_tendsto_half_tvDist_empiricalLaw [Countable E] [MeasurableSingletonClass E]
    (P : Measure E) [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => tvDist (empiricalLaw (samplePrefix n ω)) P / 2) atTop (𝓝 0) := by
  have h1 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ x : E, Tendsto (fun n =>
      empMean (({x} : Set E).indicator fun _ => (1 : ℝ)) n (samplePrefix n ω)) atTop
        (𝓝 (P.real {x})) := by
    refine ae_all_iff.2 fun x => ?_
    have h := ae_tendsto_empMean (P := P)
      (φ := ({x} : Set E).indicator fun _ => (1 : ℝ))
      (measurable_const.indicator (measurableSet_singleton x))
      ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton x))
    rwa [integral_indicator_const _ (measurableSet_singleton x), smul_eq_mul, mul_one] at h
  filter_upwards [h1] with ω hω
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_half_tvDist fun x => ?_
  have h2 := (tendsto_add_atTop_iff_nat 1).2 (hω x)
  refine h2.congr fun n => ?_
  rw [real_empiricalLaw _ (measurableSet_singleton x), empiricalMean_real]

end Variation

namespace HarmonicRule

variable {a : ℝ} (Q₀ : Measure ℕ) [IsProbabilityMeasure Q₀] (ha : 0 < a)



noncomputable def rareRule : HarmonicRule ℕ a :=
  refreshOn Q₀ ha.le (S := rareFrozen) measurableSet_rareFrozen

theorem rareRule_opinion_zero (x : Fin 0 → ℕ) : (rareRule Q₀ ha).opinion 0 x = Q₀ := rfl

theorem rareRule_smoothing_of_mem {i : ℕ} {z : Fin i → ℕ} (hz : z ∈ rareFrozen i) (y : ℕ) :
    (rareRule Q₀ ha).smoothing i (z, y) = (rareRule Q₀ ha).opinion i z :=
  refreshOn_smoothing_of_mem Q₀ ha.le measurableSet_rareFrozen hz y

theorem rareRule_smoothing_of_notMem {i : ℕ} {z : Fin i → ℕ} (hz : z ∉ rareFrozen i) (y : ℕ) :
    (rareRule Q₀ ha).smoothing i (z, y) = Measure.dirac y :=
  refreshOn_smoothing_of_notMem Q₀ ha.le measurableSet_rareFrozen hz y

 
theorem half_tvDist_rareRule_le {ω : ℕ → ℕ} (hω : Summable fun m : ℕ =>
    (rareRepeat m).indicator (fun _ => ((m : ℝ) + 1) ^ 2) ω) {n : ℕ} (hn : 0 < n) :
    tvDist ((rareRule Q₀ ha).opinion n (samplePrefix n ω)) (empiricalLaw (samplePrefix n ω)) / 2 ≤
      (a + rareWeight ω) / (a + n) := by
  refine (half_tvDist_le_used (refreshMixture Q₀ ha.le measurableSet_rareFrozen) ha.le hn
    ω).trans ?_
  rw [used_refreshMixture]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (sum_rareFrozen_le hω n)) (by positivity)

 
theorem sqrt_mul_half_tvDist_rareRule_le {ω : ℕ → ℕ} (hω : Summable fun m : ℕ =>
    (rareRepeat m).indicator (fun _ => ((m : ℝ) + 1) ^ 2) ω) (n : ℕ) :
    √n * (tvDist ((rareRule Q₀ ha).opinion n (samplePrefix n ω))
      (empiricalLaw (samplePrefix n ω)) / 2) ≤ (√n)⁻¹ * (a + rareWeight ω) := by
  have hF := rareWeight_nonneg ω
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  refine (mul_le_mul_of_nonneg_left (half_tvDist_rareRule_le Q₀ ha hω hn) hs.le).trans ?_
  have h1 : (a + rareWeight ω) / (a + n) ≤ (a + rareWeight ω) / n :=
    div_le_div_of_nonneg_left (by positivity) hn0 (by linarith)
  refine (mul_le_mul_of_nonneg_left h1 hs.le).trans_eq ?_
  have h2 : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
  field_simp
  nlinarith

section Limits

variable {P : Measure ℕ} [IsProbabilityMeasure P] {c₀ : ℝ}
  (hP : ∀ x : ℕ, P.real {x} = c₀ * ((x : ℝ) + 1) ^ (-(17 / 16) : ℝ))

include hP

 
theorem ae_tendsto_sqrt_mul_half_tvDist_rareRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      √n * (tvDist ((rareRule Q₀ ha).opinion n (samplePrefix n ω))
        (empiricalLaw (samplePrefix n ω)) / 2)) atTop (𝓝 0) := by
  filter_upwards [(rareWeight_eLpNorm_le hP).1] with ω hω
  refine squeeze_zero (fun n => mul_nonneg (Real.sqrt_nonneg _)
    (div_nonneg tvDist_nonneg two_pos.le)) (sqrt_mul_half_tvDist_rareRule_le Q₀ ha hω) ?_
  simpa using tendsto_inv_sqrt_natCast.mul_const (a + rareWeight ω)

 
theorem tendsto_eLpNorm_sqrt_mul_half_tvDist_rareRule :
    Tendsto (fun n : ℕ => eLpNorm (fun ω : ℕ → ℕ =>
      √n * (tvDist ((rareRule Q₀ ha).opinion n (samplePrefix n ω))
        (empiricalLaw (samplePrefix n ω)) / 2)) 2 (Measure.infinitePi fun _ : ℕ => P)) atTop
      (𝓝 0) := by
  obtain ⟨h1, h2⟩ := rareWeight_eLpNorm_le hP
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  set C : ℝ≥0∞ := ENNReal.ofReal a + ENNReal.ofReal (∑' m : ℕ, c₀ / ((m : ℝ) + 1) ^ 2) with hC
  have hCt : C ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hF : eLpNorm (fun ω => a + rareWeight ω) 2 μ ≤ C := by
    refine (eLpNorm_add_le (f := fun _ : ℕ → ℕ => a) (g := rareWeight) one_le_two).trans
      (add_le_add (le_of_eq ?_) h2)
    rw [eLpNorm_const _ two_ne_zero (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one,
      Real.eNorm_of_nonneg ha.le]
  have hm (n : ℕ) : AEStronglyMeasurable (fun ω : ℕ → ℕ =>
      √n * (tvDist ((rareRule Q₀ ha).opinion n (samplePrefix n ω))
        (empiricalLaw (samplePrefix n ω)) / 2)) μ :=
    ((measurable_of_countable fun x : Fin n → ℕ => √n * (tvDist ((rareRule Q₀ ha).opinion n x)
      (empiricalLaw x) / 2)).comp (measurable_samplePrefix n)).aestronglyMeasurable
  have h3 (n : ℕ) : eLpNorm (fun ω : ℕ → ℕ =>
      √n * (tvDist ((rareRule Q₀ ha).opinion n (samplePrefix n ω))
        (empiricalLaw (samplePrefix n ω)) / 2)) 2 μ ≤ ENNReal.ofReal (√n)⁻¹ * C := by
    refine (eLpNorm_mono_ae_real (hm n) (g := fun ω => (√n)⁻¹ * (a + rareWeight ω)) ?_).trans ?_
    · filter_upwards [h1] with ω hω
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (div_nonneg tvDist_nonneg two_pos.le))]
      exact sqrt_mul_half_tvDist_rareRule_le Q₀ ha hω n
    · have h4 := eLpNorm_const_smul (μ := μ) (p := 2) ((√(n : ℝ))⁻¹) (fun ω => a + rareWeight ω)
      have h5 : ((√(n : ℝ))⁻¹ • fun ω => a + rareWeight ω) =
          fun ω => (√(n : ℝ))⁻¹ * (a + rareWeight ω) := rfl
      rw [h5] at h4
      rw [h4, Real.eNorm_of_nonneg (by positivity)]
      gcongr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) h3
  have h6 : Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ))⁻¹) atTop (𝓝 (ENNReal.ofReal 0)) :=
    ENNReal.tendsto_ofReal tendsto_inv_sqrt_natCast
  rw [ENNReal.ofReal_zero] at h6
  simpa using ENNReal.Tendsto.mul_const h6 (Or.inr hCt)

 
theorem ae_tendsto_half_tvDist_rareRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      tvDist ((rareRule Q₀ ha).opinion n (samplePrefix n ω)) P / 2) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_sqrt_mul_half_tvDist_rareRule Q₀ ha hP,
    ae_tendsto_half_tvDist_empiricalLaw P] with ω h1 h2
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg tvDist_nonneg two_pos.le) ?_
    (by simpa using h1.add h2)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : NeZero n := ⟨hn.ne'⟩
  have h3 := tvDist_triangle ((rareRule Q₀ ha).opinion n (samplePrefix n ω))
    (empiricalLaw (samplePrefix n ω)) P
  have h4 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have h5 : 0 ≤ tvDist ((rareRule Q₀ ha).opinion n (samplePrefix n ω))
    (empiricalLaw (samplePrefix n ω)) / 2 := div_nonneg tvDist_nonneg two_pos.le
  nlinarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : ℕ → H} {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B)

include hB

 
theorem ae_tendsto_centering_rareRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      √n • (∫ y, Φ y ∂((rareRule Q₀ ha).opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop (𝓝 0) := by
  have hΦ : StronglyMeasurable Φ := StronglyMeasurable.of_discrete
  filter_upwards [ae_tendsto_sqrt_mul_half_tvDist_rareRule Q₀ ha hP] with ω hω
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (by simpa using hω.mul_const (2 * B))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : NeZero n := ⟨hn.ne'⟩
  have h1 : empiricalMean Φ n (samplePrefix n ω) =
      ∫ y, Φ y ∂(empiricalLaw (samplePrefix n ω)) := by
    rw [empiricalLaw, integral_weightedAtoms (samplePrefix n ω) (w := fun _ => (n : ℝ)⁻¹)
      (fun _ => by positivity) hΦ, empiricalMean, Finset.smul_sum]
  rw [h1, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_sub_le_tvDist hΦ hB)
    (Real.sqrt_nonneg _)).trans_eq ?_
  ring

theorem ae_tendsto_featureVariance_rareRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      featureVariance ((rareRule Q₀ ha).opinion n (samplePrefix n ω)) Φ) atTop
        (𝓝 (featureVariance P Φ)) := by
  have hΦ : StronglyMeasurable Φ := StronglyMeasurable.of_discrete
  filter_upwards [ae_tendsto_half_tvDist_rareRule Q₀ ha hP] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n =>
    abs_featureVariance_sub_le ((rareRule Q₀ ha).opinion n (samplePrefix n ω)) P hΦ hB) ?_
  simpa using hω.const_mul (6 * B ^ 2)

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

 
theorem ae_tendsto_traceNorm_rareRule :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      traceNorm (featureCovariance ((rareRule Q₀ ha).opinion n (samplePrefix n ω)) Φ -
        featureCovariance P Φ)) atTop (𝓝 0) := by
  have hΦ : StronglyMeasurable Φ := StronglyMeasurable.of_discrete
  filter_upwards [ae_tendsto_half_tvDist_rareRule Q₀ ha hP] with ω hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    fun n => traceNorm_featureCovariance_sub_le ((rareRule Q₀ ha).opinion n (samplePrefix n ω)) P
      hΦ hB
  have h := ENNReal.tendsto_ofReal (hω.const_mul (6 * B ^ 2))
  rwa [mul_zero, ENNReal.ofReal_zero] at h

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem tendstoInMeasure_centering_rareRule :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω =>
      √n • (∫ y, Φ y ∂((rareRule Q₀ ha).opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0 := by
  have hΦ : StronglyMeasurable Φ := StronglyMeasurable.of_discrete
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) (ae_tendsto_centering_rareRule Q₀ ha hP hB)
  exact (((hΦ.integral_kernel (κ := (rareRule Q₀ ha).opinion n)).comp_measurable
    (measurable_samplePrefix n)).sub ((Intervention.stronglyMeasurable_empiricalMean hΦ
      n).comp_measurable (measurable_samplePrefix n))).const_smul _ |>.aestronglyMeasurable



theorem tendstoInDistribution_inner_rareRule (ℓ : H) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ν : Measure Ω} [IsProbabilityMeasure ν] {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟪ℓ, featureCovariance P Φ ℓ⟫.toNNReal) ν) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℕ) =>
      √n * ⟪ℓ, ∫ y, Φ y ∂((rareRule Q₀ ha).opinion n (samplePrefix n ω)) - ∫ y, Φ y ∂P⟫) atTop Z
        (fun _ => Measure.infinitePi fun _ : ℕ => P) ν :=
  Mixture.tendstoInDistribution_inner_of_centering (rareRule Q₀ ha)
    StronglyMeasurable.of_discrete hB (tendstoInMeasure_centering_rareRule Q₀ ha hP hB) ℓ hZ

end Limits

end HarmonicRule

end CovarianceLoss.GaussianInterval
