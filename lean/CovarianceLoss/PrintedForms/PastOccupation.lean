import CovarianceLoss.GaussianInterval.CellCoverage
import CovarianceLoss.GaussianInterval.DisplacementTest
import CovarianceLoss.GaussianInterval.EmpiricalCoverage
import CovarianceLoss.GaussianInterval.HighLevelConverse
import CovarianceLoss.GaussianInterval.UniformCoverage
import CovarianceLoss.HilbertStickLimit
import CovarianceLoss.IntegrableContinuation
import CovarianceLoss.Intervention.HilbertCoverage






















namespace CovarianceLoss.PrintedForms

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.Intervention CovarianceLoss.JointPath
open scoped ENNReal Topology RealInnerProductSpace

universe u

section SecondMoment

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {C : ℝ} {P : Measure E} [IsProbabilityMeasure P]




theorem tendsto_integral_sq_centredSum {g : ∀ n, (Fin n → E) → E → H}
    (hg : ∀ n, StronglyMeasurable fun z : (Fin n → E) × E => g n z.1 z.2)
    (hC : ∀ n x y, ‖g n x y‖ ≤ C)
    (h : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, nextVariance P g i (samplePrefix i ω))
      atTop 0) :
    Tendsto (fun n : ℕ => ∫ ω, ‖(√n)⁻¹ • centredSum P g n ω‖ ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  have hm (i : ℕ) : StronglyMeasurable fun ω : ℕ → E => nextVariance P g i (samplePrefix i ω) :=
    (stronglyMeasurable_nextVariance hg i).comp_measurable (measurable_samplePrefix i)
  have hV0 (n : ℕ) (ω : ℕ → E) :
      0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, nextVariance P g i (samplePrefix i ω) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => nextVariance_nonneg i _)
  have hV1 (n : ℕ) (ω : ℕ → E) :
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, nextVariance P g i (samplePrefix i ω)| ≤ (2 * C) ^ 2 := by
    rw [abs_of_nonneg (hV0 n ω)]
    have h1 := Finset.sum_le_card_nsmul (Finset.range n)
      (fun i => nextVariance P g i (samplePrefix i ω)) ((2 * C) ^ 2)
      fun i _ => nextVariance_le hC i _
    rw [Finset.card_range, nsmul_eq_mul] at h1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using sq_nonneg (2 * C)
    · rw [inv_mul_le_iff₀ (by exact_mod_cast hn)]
      exact h1
  rw [tendstoInMeasure_iff_norm] at h
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at h
  have h2 := tendsto_integral_abs_of_tendsto_measure
    (μ := fun _ : ℕ => Measure.infinitePi fun _ : ℕ => P)
    (X := fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, nextVariance P g i (samplePrefix i ω))
    (fun n => ((Finset.stronglyMeasurable_fun_sum _ fun i _ => hm i).const_mul
      _).aestronglyMeasurable) (fun n => ae_of_all _ (hV1 n)) h
  refine h2.congr fun n => ?_
  simp only [abs_of_nonneg (hV0 n _)]
  have h3 (i : ℕ) : Integrable (fun ω => nextVariance P g i (samplePrefix i ω))
      (Measure.infinitePi fun _ : ℕ => P) :=
    Integrable.of_bound (hm i).aestronglyMeasurable ((2 * C) ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (nextVariance_nonneg i _)]
      exact nextVariance_le hC i _)
  rw [integral_const_mul, integral_finsetSum _ fun i _ => h3 i, ← integral_sq_centredSum hg hC n,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg n)]




theorem tendsto_integral_sq_residuals {a B : ℝ} (R : HarmonicRule E a) {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hvar : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, nextVariance P (R.displacement Φ) i (samplePrefix i ω)) atTop 0) :
    Tendsto (fun n : ℕ => ∫ ω, ‖(√n)⁻¹ • ∑ i ∈ Finset.range n,
      (R.displacement Φ i (samplePrefix i ω) (ω i) -
        ∫ y, R.displacement Φ i (samplePrefix i ω) y ∂P)‖ ^ 2
          ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) :=
  tendsto_integral_sq_centredSum (R.stronglyMeasurable_displacement hΦ)
    (R.norm_displacement_le hB) hvar

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem nextVariance_displacement_le_four_mul {a B : ℝ} (R : HarmonicRule E a) {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ) (x : Fin n → E) :
    nextVariance P (R.displacement Φ) n x ≤ 4 * B ^ 2 := by
  have h := R.nextVariance_displacement_le (P := P) hΦ n x (δ := 2 * B)
    (R.norm_displacement_le hB n x)
  calc _ ≤ _ := h
    _ = 4 * B ^ 2 := by ring

end SecondMoment

section Quantiles

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} {P : Measure E} [IsProbabilityMeasure P] {B : ℝ}




theorem converges_quantile (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ} (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P])
    (hV : ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P])
    (hΩ : ConvergesInProbability P (R.futureLoss f) 0) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ConvergesInProbability P (fun n x => √n * (lawQuantile (R.terminalLaw f n x) u -
      ∫ y, f y ∂(R.opinion n x))) (√Var[f; P] * normalQuantile u) := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.2 hv
  have h := (R.futureLoss_vanishes_iff ha hf hB hV).1 hΩ
  refine VanishesInProbability.of_small h fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ := exists_abs_lawQuantile_sub_lt hu (div_pos hε hs)
  have h1 : 0 < min δ 1 := lt_min hδ zero_lt_one
  have h2 : min δ 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have h3 : 0 < (min δ 1).toReal := ENNReal.toReal_pos h1.ne' h2
  refine ⟨√Var[f; P] * (min δ 1).toReal, mul_pos hs h3, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn x hx
  have hn' : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [centredErrorLaw, wassersteinTwo_rescale _ hv, ENNReal.ofReal_mul hs.le,
    ENNReal.ofReal_toReal h2] at hx
  have h4 := (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top).1 hx
  have : IsProbabilityMeasure ((R.terminalLaw f n x).map fun y =>
      √n / √Var[f; P] * (y - ∫ z, z ∂(R.terminalLaw f n x))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h5 := hδ' _ (h4.trans_le (min_le_left _ _))
  rw [lawQuantile_rescale _ (div_pos hn' hs) _ hu, R.integral_terminalLaw ha hf hB] at h5
  refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
  have h6 : √n * (lawQuantile (R.terminalLaw f n x) u - ∫ y, f y ∂(R.opinion n x)) -
      √Var[f; P] * normalQuantile u = √Var[f; P] * (√n / √Var[f; P] *
        (lawQuantile (R.terminalLaw f n x) u - ∫ y, f y ∂(R.opinion n x)) - normalQuantile u) := by
    field_simp
  rw [h6, abs_mul, abs_of_pos hs]
  calc _ < √Var[f; P] * (ε / √Var[f; P]) := mul_lt_mul_of_pos_left h5 hs
    _ = ε := by field_simp

end Quantiles

section Projections

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Φ : E → H} {B a : ℝ} {P : Measure E} [IsProbabilityMeasure P]

omit [StandardBorelSpace E] [Nonempty E] in
private theorem variance_inner (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (ℓ : H)
    (p : Measure E) [IsProbabilityMeasure p] :
    Var[fun y => ⟪ℓ, Φ y⟫; p] = ⟪featureCovariance p Φ ℓ, ℓ⟫ := by
  have hf : Measurable fun y => ⟪ℓ, Φ y⟫ := (stronglyMeasurable_inner_left hΦ ℓ).measurable
  rw [featureCovariance_diagonal (memLp_two_of_norm_le hΦ hB p),
    featureVariance_eq_variance (memLp_two_of_abs_le hf (abs_inner_le_of_norm_le hB ℓ))]

omit [StandardBorelSpace E] [Nonempty E] in
private theorem converges_variance_inner (R : HarmonicRule E a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ x, ‖Φ x‖ ≤ B) (hC : VanishesInProbability P fun n x =>
      traceNorm (featureCovariance (R.opinion n x) Φ - featureCovariance P Φ)) (ℓ : H) :
    ConvergesInProbability P (fun n x => Var[fun y => ⟪ℓ, Φ y⟫; R.opinion n x])
      Var[fun y => ⟪ℓ, Φ y⟫; P] := by
  refine hC.of_le_const_mul (c := ‖ℓ‖ₑ ^ 2) (by simp) (Eventually.of_forall fun n x => ?_)
  beta_reduce
  rw [variance_inner hΦ hB, variance_inner hΦ hB, ← inner_sub_left, ← Real.norm_eq_abs, ofReal_norm]
  exact enorm_inner_self_le_traceNorm
    (featureCovariance (R.opinion n x) Φ - featureCovariance P Φ) ℓ

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [IsProbabilityMeasure P] in
private theorem converges_futureLoss_inner (R : HarmonicRule E a) (ha : 0 < a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)
    (hΩ : ConvergesInProbability P (R.featureLoss Φ) 0) (ℓ : H) :
    ConvergesInProbability P (R.futureLoss fun y => ⟪ℓ, Φ y⟫) 0 := by
  have hf : Measurable fun y => ⟪ℓ, Φ y⟫ := (stronglyMeasurable_inner_left hΦ ℓ).measurable
  refine hΩ.of_le_const_mul (c := ENNReal.ofReal (‖ℓ‖ ^ 2)) ENNReal.ofReal_ne_top
    (Eventually.of_forall fun n x => ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), sub_zero, sub_zero, abs_of_nonneg
    (R.terminalBounds ha hf (abs_inner_le_of_norm_le hB ℓ) n x).loss_nonneg]
  exact ENNReal.ofReal_le_ofReal ((R.futureLoss_inner_le ha.le hΦ hB ℓ n x).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)))



theorem tendstoInDistribution_opinion_inner (R : HarmonicRule E a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0) (ℓ : H) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
      √n * ⟪ℓ, ∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, Φ y ∂P⟫) atTop id
        (fun _ => Measure.infinitePi fun _ : ℕ => P)
        (gaussianReal 0 ⟪ℓ, featureCovariance P Φ ℓ⟫.toNNReal) := by
  obtain ⟨G, hG, h0, hC, hu⟩ := HarmonicRule.exists_feature_gaussian P hΦ hB
  have := hG
  have h1 := (tendstoInDistribution_opinion_of_centering R hΦ (memLp_two_of_norm_le hΦ hB P)
    hc h0 hC).continuous_comp (g := fun z : H => ⟪ℓ, z⟫) (by fun_prop)
  have h2 : (gaussianReal 0 ⟪ℓ, featureCovariance P Φ ℓ⟫.toNNReal) =
      (G : Measure H).map fun x => ⟪ℓ, x⟫ := by
    rw [hu, real_inner_comm, featureCovariance_diagonal (memLp_two_of_norm_le hΦ hB P)]
  refine ⟨fun n => ?_, by fun_prop, ?_⟩
  · refine (h1.forall_aemeasurable n).congr (ae_of_all _ fun ω => ?_)
    simp only [Function.comp_apply, inner_smul_right]
  · have h3 := h1.tendsto
    convert h3 using 1
    · funext n
      apply Subtype.ext
      refine Measure.map_congr (ae_of_all _ fun ω => ?_)
      simp only [Function.comp_apply, inner_smul_right]
    · congr 1
      apply Subtype.ext
      change (gaussianReal 0 ⟪ℓ, featureCovariance P Φ ℓ⟫.toNNReal).map id =
        (G : Measure H).map ((fun z : H => ⟪ℓ, z⟫) ∘ id)
      rw [Measure.map_id, h2]
      rfl




theorem vanishes_wassersteinTwo_inner (R : HarmonicRule E a) (ha : 0 < a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)
    (hC : VanishesInProbability P fun n x =>
      traceNorm (featureCovariance (R.opinion n x) Φ - featureCovariance P Φ))
    (hΩ : ConvergesInProbability P (R.featureLoss Φ) 0) (ℓ : H) :
    VanishesInProbability P fun n x => wassersteinTwo
      (centredErrorLaw (R.terminalLaw fun y => ⟪ℓ, Φ y⟫) n x)
      (gaussianReal 0 ⟪ℓ, featureCovariance P Φ ℓ⟫.toNNReal) := by
  have hf : Measurable fun y => ⟪ℓ, Φ y⟫ := (stronglyMeasurable_inner_left hΦ ℓ).measurable
  have h := (R.futureLoss_vanishes_iff ha hf (abs_inner_le_of_norm_le hB ℓ)
    (converges_variance_inner R hΦ hB hC ℓ)).1 (converges_futureLoss_inner R ha hΦ hB hΩ ℓ)
  rwa [variance_inner hΦ hB, real_inner_comm] at h



theorem tendstoInMeasure_quantile_inner (R : HarmonicRule E a) (ha : 0 < a)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)
    (hC : VanishesInProbability P fun n x =>
      traceNorm (featureCovariance (R.opinion n x) Φ - featureCovariance P Φ))
    (hΩ : ConvergesInProbability P (R.featureLoss Φ) 0)
    {ℓ : H} (hℓ : 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n * (lawQuantile
        (R.terminalLaw (fun y => ⟪ℓ, Φ y⟫) n (samplePrefix n ω)) u -
          ⟪ℓ, ∫ y, Φ y ∂(R.opinion n (samplePrefix n ω))⟫)) atTop
      (fun _ => √⟪ℓ, featureCovariance P Φ ℓ⟫ * normalQuantile u) := by
  have hf : Measurable fun y => ⟪ℓ, Φ y⟫ := (stronglyMeasurable_inner_left hΦ ℓ).measurable
  have hv : 0 < Var[fun y => ⟪ℓ, Φ y⟫; P] := by
    rw [variance_inner hΦ hB, real_inner_comm]
    exact hℓ
  have h := convergesInProbability_iff.1 (converges_quantile R ha hf (abs_inner_le_of_norm_le hB ℓ)
    hv (converges_variance_inner R hΦ hB hC ℓ) (converges_futureLoss_inner R ha hΦ hB hΩ ℓ) hu)
  rw [variance_inner hΦ hB, real_inner_comm] at h
  have he (n : ℕ) (x : Fin n → E) :
      ∫ y, ⟪ℓ, Φ y⟫ ∂(R.opinion n x) = ⟪ℓ, ∫ y, Φ y ∂(R.opinion n x)⟫ :=
    integral_inner (integrable_of_norm_le hΦ hB _) ℓ
  simpa only [he] using h

 
theorem terminalLaw_inner_eq_map (R : HarmonicRule E a) (ha : 0 < a) (hΦ : Measurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (ℓ : H) (n : ℕ) (x : Fin n → E) :
    R.terminalLaw (fun y => ⟪ℓ, Φ y⟫) n x =
      (continuation (R.future n) x).map fun ω => ⟪ℓ, R.terminalFeature Φ n x ω⟫ :=
  R.terminalLaw_inner_eq ha.le hΦ.stronglyMeasurable hB ℓ n x
    (R.tendsto_terminalFeature ha n x hΦ.stronglyMeasurable
      (Integrable.of_bound hΦ.stronglyMeasurable.aestronglyMeasurable B (ae_of_all _ hB)))













theorem past_occupation_and_empirical_equivalence (R : HarmonicRule E a) (ha : 0 < a)
    (hΦ : Measurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    (TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, nextVariance P (R.displacement Φ) i (samplePrefix i ω)) atTop 0 →
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => (√n)⁻¹ *
        ‖∑ i ∈ Finset.range n, nextMean P (R.displacement Φ) i (samplePrefix i ω)‖) atTop 0 →
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
          empiricalMean Φ n (samplePrefix n ω))) atTop 0 ∧
      ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ (∫ z, z ∂(G : Measure H)) = 0 ∧
        featureCovariance (G : Measure H) id = featureCovariance P Φ ∧
        TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
          √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, Φ y ∂P)) atTop id
            (fun _ => Measure.infinitePi fun _ : ℕ => P) (G : Measure H)) ∧
    ((VanishesInProbability P fun n x =>
        traceNorm (featureCovariance (R.opinion n x) Φ - featureCovariance P Φ)) →
      ConvergesInProbability P (R.featureLoss Φ) 0 →
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
          empiricalMean Φ n (samplePrefix n ω))) atTop 0 →
      ∀ α ∈ Ioo (0 : ℝ) 1,
        (featureCovariance P Φ ≠ 0 → Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
          {ω | ∫ y, Φ y ∂P ∈ R.credibleBall Φ α n (samplePrefix n ω)}) atTop
          (𝓝 (ENNReal.ofReal (1 - α)))) ∧
        ∀ ℓ : H, 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫ →
          Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
            {ω | ⟪ℓ, ∫ y, Φ y ∂P⟫ ∈
              equalTailed (R.terminalLaw (fun y => ⟪ℓ, Φ y⟫) n (samplePrefix n ω)) α}) atTop
            (𝓝 (ENNReal.ofReal (1 - α)))) := by
  have hs := hΦ.stronglyMeasurable
  refine ⟨fun hvar hmean => ?_, fun hC hΩ hc α hα => ⟨fun hP => ?_, fun ℓ hℓ => ?_⟩⟩
  · obtain ⟨G, hG, h0, hG', -⟩ := HarmonicRule.exists_feature_gaussian P hs hB
    have := hG
    exact ⟨R.tendstoInMeasure_centering ha.le hs hB hvar hmean, G, hG, h0, hG',
      tendstoInDistribution_opinion_hilbert R ha.le hs hB hvar hmean h0 hG'⟩
  · obtain ⟨-, -, -, -, -, h⟩ := ball_radius_and_coverage R ha hs hB hC hΩ hc hP hα
    exact h
  · exact R.tendsto_coverage_inner ha hs hB hC hΩ hc hℓ hα

end Projections

end CovarianceLoss.PrintedForms
