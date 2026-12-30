import CovarianceLoss.TraceNorm
import CovarianceLoss.GaussianInterval.PastOccupation
import CovarianceLoss.HarmonicFeatureLoss










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

section InProbability

variable {E : Type*} [MeasurableSpace E] {P : Measure E}



theorem convergesInProbability_iff {X : ∀ n, (Fin n → E) → ℝ} {c : ℝ} :
    ConvergesInProbability P X c ↔ TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun n ω => X n (samplePrefix n ω)) atTop fun _ => c := by
  simp only [ConvergesInProbability, VanishesInProbability, TendstoInMeasure, edist_dist,
    Real.dist_eq]

theorem vanishesInProbability_enorm_iff {F : Type*} [NormedAddCommGroup F]
    {X : ∀ n, (Fin n → E) → F} :
    VanishesInProbability P (fun n x => ‖X n x‖ₑ) ↔
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun n ω => X n (samplePrefix n ω)) atTop 0 := by
  simp only [VanishesInProbability, TendstoInMeasure, Pi.zero_apply, edist_zero_right]

end InProbability

section TraceNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]



noncomputable def traceNorm (A : H →L[ℝ] H) : ℝ≥0∞ :=
  ⨆ (d : ℕ) (u : Fin d → H) (v : Fin d → H) (_ : Orthonormal ℝ u) (_ : Orthonormal ℝ v),
    ∑ i, ‖⟪A (u i), v i⟫‖ₑ

theorem traceNorm_le_ofReal_iff {A : H →L[ℝ] H} {C : ℝ} (hC : 0 ≤ C) :
    traceNorm A ≤ ENNReal.ofReal C ↔ TraceNormLE A C := by
  simp only [traceNorm, iSup_le_iff, TraceNormLE]
  refine forall_congr' fun d => forall_congr' fun u => forall_congr' fun v =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [← ENNReal.ofReal_le_ofReal_iff hC, ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
  simp only [ofReal_norm]

 
theorem enorm_inner_self_le_traceNorm (A : H →L[ℝ] H) (ℓ : H) :
    ‖⟪A ℓ, ℓ⟫‖ₑ ≤ ‖ℓ‖ₑ ^ 2 * traceNorm A := by
  by_cases hℓ : ℓ = 0
  · simp [hℓ]
  by_cases ht : traceNorm A = ∞
  · rw [ht, ENNReal.mul_top (by simpa using hℓ)]
    exact le_top
  have h1 : TraceNormLE A (traceNorm A).toReal :=
    (traceNorm_le_ofReal_iff ENNReal.toReal_nonneg).1 (ENNReal.ofReal_toReal ht).ge
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (h1.coeff ℓ ℓ)).trans_eq ?_
  rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht, ← pow_two,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm]

end TraceNorm

section FeatureLoss

variable {𝒳 E H : Type*} [MeasurableSpace 𝒳] [MeasurableSpace E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {Φ : E → H} {B : ℝ}

omit [InnerProductSpace ℝ H] in
theorem integrable_of_norm_le (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (p : Measure E)
    [IsProbabilityMeasure p] : Integrable Φ p :=
  Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)

omit [InnerProductSpace ℝ H] in
theorem memLp_two_of_norm_le (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (p : Measure E)
    [IsProbabilityMeasure p] : MemLp Φ 2 p :=
  MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)

omit [MeasurableSpace E] in
theorem abs_inner_le_of_norm_le (hB : ∀ x, ‖Φ x‖ ≤ B) (ℓ : H) (x : E) :
    |⟪ℓ, Φ x⟫| ≤ ‖ℓ‖ * B :=
  (abs_real_inner_le_norm ℓ (Φ x)).trans (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg ℓ))

theorem stronglyMeasurable_inner_left (hΦ : StronglyMeasurable Φ) (ℓ : H) :
    StronglyMeasurable fun y => ⟪ℓ, Φ y⟫ :=
  stronglyMeasurable_const.inner hΦ

theorem featureVariance_nonneg [CompleteSpace H] (hΦ : StronglyMeasurable Φ)
    (hB : ∀ x, ‖Φ x‖ ≤ B) (p : Measure E) [IsProbabilityMeasure p] : 0 ≤ featureVariance p Φ := by
  rw [featureVariance_eq (memLp_two_of_norm_le hΦ hB p)]
  exact integral_nonneg fun _ => sq_nonneg _

theorem featureVariance_le (hB : ∀ x, ‖Φ x‖ ≤ B) (p : Measure E) [IsProbabilityMeasure p] :
    featureVariance p Φ ≤ B ^ 2 := by
  have h1 : ∫ x, ‖Φ x‖ ^ 2 ∂p ≤ B ^ 2 :=
    (le_abs_self _).trans (abs_integral_le_of_abs_le fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)
  rw [featureVariance]
  linarith [sq_nonneg ‖∫ x, Φ x ∂p‖]

 
theorem variance_inner_le [CompleteSpace H] (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)
    (ℓ : H) (p : Measure E) [IsProbabilityMeasure p] :
    Var[fun y => ⟪ℓ, Φ y⟫; p] ≤ ‖ℓ‖ ^ 2 * featureVariance p Φ := by
  have hi := integrable_of_norm_le hΦ hB p
  have h1 : MemLp (fun x => Φ x - ∫ y, Φ y ∂p) 2 p :=
    (memLp_two_of_norm_le hΦ hB p).sub (memLp_const _)
  rw [variance_eq_integral (stronglyMeasurable_inner_left hΦ ℓ).measurable.aemeasurable,
    featureVariance_eq (memLp_two_of_norm_le hΦ hB p), ← integral_const_mul, integral_inner hi]
  refine integral_mono (((h1.const_inner (𝕜 := ℝ) ℓ).integrable_sq).congr
    (ae_of_all _ fun x => ?_)) (h1.norm.integrable_sq.const_mul _) fun x => ?_
  · simp only [inner_sub_right]
  · change (⟪ℓ, Φ x⟫ - ⟪ℓ, ∫ y, Φ y ∂p⟫) ^ 2 ≤ ‖ℓ‖ ^ 2 * ‖Φ x - ∫ y, Φ y ∂p‖ ^ 2
    rw [← inner_sub_right, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

 
theorem summable_harmonic_loss {c : ℕ → ℝ} {C s : ℝ} (hs : 0 ≤ s) (h0 : ∀ k, 0 ≤ c k)
    (hC : ∀ k, c k ≤ C) : Summable fun k : ℕ => c k / ((s + k + 1) * (s + k + 2)) := by
  have h1 : Summable fun k : ℕ => C * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left C
  refine Summable.of_nonneg_of_le (fun k => div_nonneg (h0 k) (by positivity)) (fun k => ?_) h1
  have h2 : (((k + 1 : ℕ) : ℝ)) ^ 2 ≤ (s + k + 1) * (s + k + 2) := by
    push_cast
    nlinarith [mul_nonneg hs (Nat.cast_nonneg (α := ℝ) k), Nat.cast_nonneg (α := ℝ) k]
  rw [mul_one_div]
  exact div_le_div₀ ((h0 k).trans (hC k)) (hC k) (by positivity) h2

end FeatureLoss

 
theorem localTilt_zero {E : Type*} [MeasurableSpace E] (P : Measure E) (g : E → ℝ) (n : ℕ) :
    localTilt P g n 0 = P := by
  simp [localTilt, scoreTilt]

 
theorem measurableSet_mem_equalTailed {𝒳 : Type*} [MeasurableSpace 𝒳] (κ : Kernel 𝒳 ℝ)
    [IsMarkovKernel κ] (c α : ℝ) : MeasurableSet {x | c ∈ equalTailed (κ x) α} := by
  have h1 : Measurable fun x => (κ x).toProbabilityMeasure := κ.measurable.subtype_mk
  have h3 (p : ℝ) : Measurable fun x => lawQuantile (κ x) p :=
    Measurable.comp (g := fun z : ProbabilityMeasure ℝ × ℝ => lawQuantile (z.1 : Measure ℝ) z.2)
      (f := fun x => ((κ x).toProbabilityMeasure, p)) measurable_lawQuantile
      (h1.prodMk measurable_const)
  exact (measurableSet_le (h3 _) measurable_const).inter (measurableSet_le measurable_const (h3 _))

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {P : Measure E} [IsProbabilityMeasure P] {B : ℝ}





theorem tendsto_coverage (ha : 0 < a) {f : E → ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P])
    (hV : ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P])
    (hΩ : ConvergesInProbability P (R.futureLoss f) 0)
    (hc : ConvergesInProbability P
      (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ∫ y, f y ∂P ∈ equalTailed (R.terminalLaw f n (samplePrefix n ω)) α}) atTop
      (𝓝 (ENNReal.ofReal (1 - α))) := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have hceil : VanishesInProbability P fun n x =>
      ENNReal.ofReal (Var[f; R.opinion n x] - Var[f; P]) :=
    hV.mono (Eventually.of_forall fun n x => ENNReal.ofReal_le_ofReal (le_abs_self _))
  have h := (R.local_coverage_converse_ceiling ha hf hB hv (D := Ioo 0 1) subset_rfl
    subset_closure hceil).2
  have hlim : VanishesInProbability P fun n x => wassersteinTwo
      (empiricalErrorLaw (R.terminalLaw f) f n x) (gaussianReal 0 Var[f; P].toNNReal) := by
    refine (h.out 4 2).1 ?_
    exact ⟨hc, hΩ, hV⟩
  have h1 := tendsto_coverageProb hf hB hv hlim (h := fun _ => 0) (M := 0) (by simp) hα
  refine h1.congr fun n => ?_
  simp only [coverageProb, localTilt_zero]
  exact (measure_samplePrefix P (measurableSet_mem_equalTailed (R.terminalLaw f n) _ _)).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H}

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem futureLoss_inner_le [CompleteSpace H] (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ x, ‖Φ x‖ ≤ B) (ℓ : H) (n : ℕ) (x : Fin n → E) :
    R.futureLoss (fun y => ⟪ℓ, Φ y⟫) n x ≤ ‖ℓ‖ ^ 2 * R.featureLoss Φ n x := by
  set μ := continuation (R.future n) x with hμ
  set D : ℕ → (ℕ → E) → ℝ := fun k ω => kernelLoss (R.future n k (withStart x k ω))
    ((R.futureSmoothing n k).sectR (withStart x k ω)) Φ with hD
  have hs : 0 ≤ a + n := by positivity
  have hv (p : Measure E) [IsProbabilityMeasure p] : 0 ≤ featureVariance p Φ :=
    featureVariance_nonneg hΦ hB p
  have hm (k : ℕ) : StronglyMeasurable (D k) :=
    (stronglyMeasurable_kernelLoss hΦ (R.future n k) (R.futureSmoothing n k)).comp_measurable
      (measurable_withStart x k)
  have hm' (k : ℕ) (z : History (Fin n → E) E k) :
      StronglyMeasurable fun y => featureVariance (R.futureSmoothing n k (z, y)) Φ :=
    (((hΦ.norm.pow 2).integral_kernel (κ := R.futureSmoothing n k)).sub
      ((hΦ.integral_kernel (κ := R.futureSmoothing n k)).norm.pow 2)).comp_measurable
        measurable_prodMk_left
  have hD0 (k : ℕ) (ω : ℕ → E) : 0 ≤ D k ω := integral_nonneg fun y => hv _
  have hD1 (k : ℕ) (ω : ℕ → E) : D k ω ≤ B ^ 2 :=
    (le_abs_self _).trans (abs_integral_le_of_abs_le fun y => by
      rw [abs_of_nonneg (hv _)]
      exact featureVariance_le hB _)
  have hDi (k : ℕ) : Integrable (D k) μ :=
    Integrable.of_bound (hm k).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hD0 k ω)]
      exact hD1 k ω)
  have h1 (k : ℕ) (ω : ℕ → E) :
      pathStepLoss (R.future n) (R.futureSmoothing n) (fun y => ⟪ℓ, Φ y⟫) x k ω ≤
        ‖ℓ‖ ^ 2 * D k ω := by
    rw [pathStepLoss, hD]
    simp only [kernelLoss]
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => variance_nonneg _ _) ?_
      (ae_of_all _ fun y => variance_inner_le hΦ hB ℓ _)
    refine (Integrable.of_bound (hm' k _).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun y => ?_)).const_mul _
    rw [Real.norm_eq_abs, abs_of_nonneg (hv _)]
    exact featureVariance_le hB _
  have h2 (k : ℕ) : ∫ ω, pathStepLoss (R.future n) (R.futureSmoothing n) (fun y => ⟪ℓ, Φ y⟫) x k ω
      ∂μ ≤ ‖ℓ‖ ^ 2 * ∫ ω, D k ω ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg
      (ae_of_all _ fun ω => integral_nonneg fun y => variance_nonneg _ _)
      ((hDi k).const_mul _) (ae_of_all _ (h1 k))
  have h3 (k : ℕ) : ∫ ω, D k ω ∂μ ≤ B ^ 2 := by
    refine (integral_mono (hDi k) (integrable_const (B ^ 2)) (hD1 k)).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  have h4 : Summable fun k : ℕ => (‖ℓ‖ ^ 2 * ∫ ω, D k ω ∂μ) /
      ((a + n + k + 1) * (a + n + k + 2)) :=
    summable_harmonic_loss (c := fun k => ‖ℓ‖ ^ 2 * ∫ ω, D k ω ∂μ) (C := ‖ℓ‖ ^ 2 * B ^ 2) hs
      (fun k => mul_nonneg (sq_nonneg ‖ℓ‖) (integral_nonneg (hD0 k)))
      fun k => mul_le_mul_of_nonneg_left (h3 k) (sq_nonneg ‖ℓ‖)
  have h5 (k : ℕ) : (∫ ω, pathStepLoss (R.future n) (R.futureSmoothing n) (fun y => ⟪ℓ, Φ y⟫) x k ω
      ∂μ) / ((a + n + k + 1) * (a + n + k + 2)) ≤
        (‖ℓ‖ ^ 2 * ∫ ω, D k ω ∂μ) / ((a + n + k + 1) * (a + n + k + 2)) :=
    div_le_div_of_nonneg_right (h2 k) (by positivity)
  have h6 : Summable fun k : ℕ =>
      (∫ ω, pathStepLoss (R.future n) (R.futureSmoothing n) (fun y => ⟪ℓ, Φ y⟫) x k ω ∂μ) /
        ((a + n + k + 1) * (a + n + k + 2)) :=
    Summable.of_nonneg_of_le (fun k => div_nonneg (integral_nonneg fun ω =>
      integral_nonneg fun y => variance_nonneg _ _) (by positivity)) h5 h4
  rw [futureLoss, featureLoss, pathLoss, pathLoss, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) n)
  rw [← tsum_mul_left]
  simp only [← mul_div_assoc]
  exact h6.tsum_le_tsum h5 h4




theorem terminalLaw_inner_eq [CompleteSpace H] (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ x, ‖Φ x‖ ≤ B) (ℓ : H) (n : ℕ) (x : Fin n → E) {Θ : (ℕ → E) → H}
    (hΘ : ∀ᵐ ω ∂(continuation (R.future n) x), Tendsto
      (fun k => ∫ y, Φ y ∂(R.future n k (withStart x k ω))) atTop (𝓝 (Θ ω))) :
    R.terminalLaw (fun y => ⟪ℓ, Φ y⟫) n x =
      (continuation (R.future n) x).map fun ω => ⟪ℓ, Θ ω⟫ := by
  have hf : Measurable fun y => ⟪ℓ, Φ y⟫ := (stronglyMeasurable_inner_left hΦ ℓ).measurable
  rw [R.terminalLaw_apply hf]
  refine Measure.map_congr ?_
  filter_upwards [hΘ, (R.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hf
    (abs_inner_le_of_norm_le hB ℓ) x] with ω h1 h2
  refine tendsto_nhds_unique h2 (((tendsto_const_nhds (x := ℓ)).inner h1).congr fun k => ?_)
  rw [pathMean, integral_inner (integrable_of_norm_le hΦ hB _)]

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]






theorem tendsto_coverage_inner (ha : 0 < a) (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)
    (hC : VanishesInProbability P fun n x =>
      traceNorm (featureCovariance (R.opinion n x) Φ - featureCovariance P Φ))
    (hΩ : ConvergesInProbability P (R.featureLoss Φ) 0)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0)
    {ℓ : H} (hℓ : 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ⟪ℓ, ∫ y, Φ y ∂P⟫ ∈
        equalTailed (R.terminalLaw (fun y => ⟪ℓ, Φ y⟫) n (samplePrefix n ω)) α}) atTop
      (𝓝 (ENNReal.ofReal (1 - α))) := by
  have hf : Measurable fun y => ⟪ℓ, Φ y⟫ := (stronglyMeasurable_inner_left hΦ ℓ).measurable
  have hfB := abs_inner_le_of_norm_le hB ℓ
  have hvar (p : Measure E) [IsProbabilityMeasure p] :
      Var[fun y => ⟪ℓ, Φ y⟫; p] = ⟪featureCovariance p Φ ℓ, ℓ⟫ := by
    rw [featureCovariance_diagonal (memLp_two_of_norm_le hΦ hB p),
      featureVariance_eq_variance (memLp_two_of_abs_le hf hfB)]
  have hv : 0 < Var[fun y => ⟪ℓ, Φ y⟫; P] := by
    rw [hvar, real_inner_comm]
    exact hℓ
  have hV : ConvergesInProbability P (fun n x => Var[fun y => ⟪ℓ, Φ y⟫; R.opinion n x])
      Var[fun y => ⟪ℓ, Φ y⟫; P] := by
    refine hC.of_le_const_mul (c := ‖ℓ‖ₑ ^ 2) (by simp) (Eventually.of_forall fun n x => ?_)
    beta_reduce
    rw [hvar, hvar, ← inner_sub_left, ← Real.norm_eq_abs, ofReal_norm]
    exact enorm_inner_self_le_traceNorm
      (featureCovariance (R.opinion n x) Φ - featureCovariance P Φ) ℓ
  have hΩ' : ConvergesInProbability P (R.futureLoss fun y => ⟪ℓ, Φ y⟫) 0 := by
    refine hΩ.of_le_const_mul (c := ENNReal.ofReal (‖ℓ‖ ^ 2)) ENNReal.ofReal_ne_top
      (Eventually.of_forall fun n x => ?_)
    rw [← ENNReal.ofReal_mul (sq_nonneg _), sub_zero, sub_zero,
      abs_of_nonneg (R.terminalBounds ha hf hfB n x).loss_nonneg]
    exact ENNReal.ofReal_le_ofReal ((R.futureLoss_inner_le ha.le hΦ hB ℓ n x).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)))
  have hc' : ConvergesInProbability P (fun n x =>
      √n * (∫ y, ⟪ℓ, Φ y⟫ ∂(R.opinion n x) - empMean (fun y => ⟪ℓ, Φ y⟫) n x)) 0 := by
    have h1 := (vanishesInProbability_enorm_iff (P := P) (X := fun n (x : Fin n → E) =>
      √n • (∫ y, Φ y ∂(R.opinion n x) - empiricalMean Φ n x))).2 hc
    refine h1.of_le_const_mul (c := ‖ℓ‖ₑ) (by simp) (Eventually.of_forall fun n x => ?_)
    have h2 : √n * (∫ y, ⟪ℓ, Φ y⟫ ∂(R.opinion n x) - empMean (fun y => ⟪ℓ, Φ y⟫) n x) =
        ⟪ℓ, √n • (∫ y, Φ y ∂(R.opinion n x) - empiricalMean Φ n x)⟫ := by
      rw [integral_inner (integrable_of_norm_le hΦ hB _), empMean, empiricalMean,
        real_inner_smul_right, inner_sub_right, real_inner_smul_right, inner_sum]
    beta_reduce
    rw [sub_zero, h2, ← Real.norm_eq_abs, ofReal_norm]
    exact eNorm_inner_le_eNorm _ _
  have h3 := R.tendsto_coverage ha hf hfB hv hV hΩ' hc' hα
  rwa [integral_inner (integrable_of_norm_le hΦ hB P)] at h3

end HarmonicRule

end CovarianceLoss.GaussianInterval
