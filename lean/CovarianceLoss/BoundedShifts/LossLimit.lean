import CovarianceLoss.BoundedShifts.BoundedRange
import CovarianceLoss.ClippedExample
import CovarianceLoss.GaussianInterval.CeilingConditions
import CovarianceLoss.GaussianInterval.PastOccupation
import CovarianceLoss.GaussianInterval.StoppedFunctional
















namespace CovarianceLoss.BoundedShifts

open CovarianceLoss.GaussianInterval
open CovarianceLoss.GaussianInterval.HarmonicRule (polyaRule abs_le_one_of_sq_eq_one
  variance_of_sq_eq_one)
open CovarianceLoss.GaussianInterval.Clipped (clippedNormal clipped_loss
  integrable_sq_clippedNormal)
open CovarianceLoss.GaussianInterval.SingleLevel (halfSign measurable_halfSign halfSign_sq
  integral_halfSign)
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology unitInterval

universe u

section Identity

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a B : ℝ} {f : E → ℝ}



theorem futureLoss_eq_variance_sub (R : HarmonicRule E a) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (n : ℕ) (x : Fin n → E) :
    R.futureLoss f n x = n / (a + n + 1) * Var[f; R.opinion n x] -
      ∫ z, z ^ 2 ∂(centredErrorLaw (R.terminalLaw f) n x) := by
  rw [centredErrorLaw, integral_map (by fun_prop) (by fun_prop), R.integral_terminalLaw ha hf hB,
    R.covariance_loss_identity ha hf hB, sub_sub_cancel]

end Identity

section Switch

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} {g : E → ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a)
  {P : Measure E} [IsProbabilityMeasure P] [NullSingletonClass P]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν] {T : Ω → ℝ}

omit [Nonempty E] in


theorem tendstoInDistribution_statistic (R : HarmonicRule E a)
    (hR : ∀ n (x : Fin n → E), Function.Injective x →
      R.opinion n x = (polyaRule Q₀ ha).opinion n x)
    (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1) (hP : ∫ z, g z ∂P = 0)
    (hT : HasLaw T (gaussianReal 0 1) ν) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) => √n * R.predictiveMean g n (samplePrefix n ω)) atTop T
      (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  have h1 : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, g y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean g n (samplePrefix n ω))) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => ((((R.measurable_predictiveMean hg n).sub (measurable_empMean hg n)).const_mul
        √n).comp (measurable_samplePrefix n)).aestronglyMeasurable)
      (DistinctLimits.ae_displacement (P := P) Q₀ ha R hR hg hg1)
  have h2 := R.tendstoInDistribution_of_centering hg.stronglyMeasurable h1
    (tendstoInDistribution_empMean hg (memLp_two_of_abs_le hg (abs_le_one_of_sq_eq_one hg1))
      (by rwa [variance_of_sq_eq_one hg hg1 hP, Real.toNNReal_one]))
  simpa only [hP, sub_zero, smul_eq_mul, HarmonicRule.predictiveMean] using h2

omit [Nonempty E] in


theorem tendstoInDistribution_of_sub_indicator (R : HarmonicRule E a)
    (hR : ∀ n (x : Fin n → E), Function.Injective x →
      R.opinion n x = (polyaRule Q₀ ha).opinion n x)
    (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1) (hP : ∫ z, g z ∂P = 0)
    (hT : HasLaw T (gaussianReal 0 1) ν) {X : ∀ n, (Fin n → E) → ℝ} (hX : ∀ n, Measurable (X n))
    (ℓ ρ : ℝ) (h : ConvergesInProbability P (fun n x =>
      X n x - (Icc (-ρ) ρ).indicator (fun _ => ℓ) (√n * R.predictiveMean g n x)) 0) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => X n (samplePrefix n ω)) atTop
      (fun ω => (Icc (-ρ) ρ).indicator (fun _ => ℓ) (T ω))
      (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  have h1 := tendstoInDistribution_statistic Q₀ ha R hR hg hg1 hP hT
  have hf : Measurable ((Icc (-ρ) ρ).indicator fun _ : ℝ => ℓ) :=
    measurable_const.indicator measurableSet_Icc
  have h2 : ∀ᵐ t ∂gaussianReal 0 1, t ∉ frontier (Icc (-ρ) ρ) := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rcases le_or_gt (-ρ) ρ with h | h
    · rw [frontier_Icc h]
      exact (toFinite _).measure_zero _
    · rw [Icc_eq_empty h.not_ge, frontier_empty, measure_empty]
  have h3 : ∀ᵐ ω ∂ν, ContinuousAt ((Icc (-ρ) ρ).indicator fun _ : ℝ => ℓ) (T ω) := by
    rw [← hT.map_eq] at h2
    exact (ae_of_ae_map hT.aemeasurable h2).mono fun ω h =>
      continuousOn_const.continuousAt_indicator h
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (tendstoInDistribution_comp_of_ae_continuousAt h1
      (fun n => hf.comp_aemeasurable (h1.forall_aemeasurable n))
      (hf.comp_aemeasurable hT.aemeasurable) h3)
    ((convergesInProbability_iff.1 h).congr_left fun n => ae_of_all _ fun ω => ?_)
    fun n => ((hX n).comp (measurable_samplePrefix n)).aemeasurable
  rfl

variable [MeasurableEq E] {A : HarmonicRule E a}
  (hA : ∀ n (x : Fin n → E), Function.Injective x →
    A.opinion n x = (polyaRule Q₀ ha).opinion n x)
  (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1) (hP : ∫ z, g z ∂P = 0)
  {c : ℝ} (hc : 0 ≤ c) (ρ : ℝ)
  (hW : Tendsto (fun p : Σ n, Fin n → E =>
    wassersteinTwo (centredErrorLaw (A.terminalLaw g) p.1 p.2) (clippedNormal c))
      (distinctHistories (A.predictiveMean g)) (𝓝 0))

include hg1 hP hc hW



theorem ae_tendsto_futureLoss_switch_sub :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
      (switchRule A (polyaRule Q₀ ha) hA (measurableSet_centred Q₀ ha hg ρ)).futureLoss g n
          (samplePrefix n ω) -
        (Icc (-ρ) ρ).indicator (fun _ => ∫ z, max (z ^ 2 - c ^ 2) 0 ∂gaussianReal 0 1)
          (√n * (switchRule A (polyaRule Q₀ ha) hA
            (measurableSet_centred Q₀ ha hg ρ)).predictiveMean g n (samplePrefix n ω)))
      atTop (𝓝 0) := by
  have h1 := tendsto_futureLoss_switch Q₀ ha hA hg hg1 (measurableSet_centred Q₀ ha hg ρ)
    (integrable_sq_clippedNormal hc) hW
  rw [(clipped_loss hc).1] at h1
  have hS := switchRule_opinion_eq_polyaRule Q₀ ha hA (measurableSet_centred Q₀ ha hg ρ)
  filter_upwards [DistinctLimits.ae_transfer (P := P) Q₀ ha _ hS hg hg1 hP h1,
    ae_injective_samplePrefix P] with ω h2 h3
  refine h2.congr fun n => ?_
  simp only [HarmonicRule.predictiveMean, hS n _ (h3 n)]
  congr 1
  simp only [indicator_apply, centred, HarmonicRule.predictiveMean, mem_ofPred_eq, mem_Icc, abs_le]

 
theorem convergesInProbability_futureLoss_switch_sub :
    ConvergesInProbability P (fun n x =>
      (switchRule A (polyaRule Q₀ ha) hA (measurableSet_centred Q₀ ha hg ρ)).futureLoss g n x -
        (Icc (-ρ) ρ).indicator (fun _ => ∫ z, max (z ^ 2 - c ^ 2) 0 ∂gaussianReal 0 1)
          (√n * (switchRule A (polyaRule Q₀ ha) hA
            (measurableSet_centred Q₀ ha hg ρ)).predictiveMean g n x)) 0 := by
  rw [convergesInProbability_iff]
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_)
    (ae_tendsto_futureLoss_switch_sub Q₀ ha hA hg hg1 hP hc ρ hW)
  exact (((HarmonicRule.measurable_futureLoss _ ha hg (abs_le_one_of_sq_eq_one hg1) n).sub
    ((measurable_const.indicator measurableSet_Icc).comp
      ((HarmonicRule.measurable_predictiveMean _ hg n).const_mul _))).comp
        (measurable_samplePrefix n)).aestronglyMeasurable

 
theorem tendstoInDistribution_futureLoss_switch (hT : HasLaw T (gaussianReal 0 1) ν) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
      (switchRule A (polyaRule Q₀ ha) hA (measurableSet_centred Q₀ ha hg ρ)).futureLoss g n
        (samplePrefix n ω)) atTop
      (fun ω => (Icc (-ρ) ρ).indicator
        (fun _ => ∫ z, max (z ^ 2 - c ^ 2) 0 ∂gaussianReal 0 1) (T ω))
      (fun _ => Measure.infinitePi fun _ : ℕ => P) ν :=
  tendstoInDistribution_of_sub_indicator Q₀ ha _
    (switchRule_opinion_eq_polyaRule Q₀ ha hA (measurableSet_centred Q₀ ha hg ρ)) hg hg1 hP hT
    (HarmonicRule.measurable_futureLoss _ ha hg (abs_le_one_of_sq_eq_one hg1)) _ ρ
    (convergesInProbability_futureLoss_switch_sub Q₀ ha hA hg hg1 hP hc ρ hW)

end Switch

section Limit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω} {T : Ω → ℝ} {c : ℝ}

 
theorem measure_lossLimit_pos (hc : 0 ≤ c) (ρ : ℝ) :
    ν {ω | 0 < (Icc (-ρ) ρ).indicator
      (fun _ => ∫ z, max (z ^ 2 - c ^ 2) 0 ∂gaussianReal 0 1) (T ω)} = ν {ω | |T ω| ≤ ρ} := by
  congr 1
  ext ω
  by_cases h : |T ω| ≤ ρ
  · simp only [mem_ofPred_eq, indicator_of_mem (mem_Icc.2 (abs_le.1 h)), h, (clipped_loss hc).2]
  · simp only [mem_ofPred_eq, indicator_of_notMem (fun h1 => h (abs_le.2 (mem_Icc.1 h1))), h,
      lt_irrefl]

 
theorem measure_abs_le_pos (hT : HasLaw T (gaussianReal 0 1) ν) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < ν {ω | |T ω| ≤ ρ} := by
  rw [hT.measure_eq (p := fun t => |t| ≤ ρ) (measurableSet_le continuous_abs.measurable
    measurable_const)]
  exact (gaussianReal_Ioo_pos 0 one_ne_zero (neg_lt_self hρ)).trans_le
    (measure_mono fun t ht => (abs_lt.2 ht).le)

end Limit

section Example

variable {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν] {T : Ω → ℝ}

 
theorem convergesInProbability_futureLoss_boundedRangeRule_sub :
    ConvergesInProbability (volume : Measure I) (fun n x =>
      (boundedRangeRule ha hM).futureLoss halfSign n x -
        (Icc (-1) 1).indicator (fun _ => ∫ z, max (z ^ 2 - (M + 2) ^ 2) 0 ∂gaussianReal 0 1)
          (√n * (boundedRangeRule ha hM).predictiveMean halfSign n x)) 0 :=
  convergesInProbability_futureLoss_switch_sub volume ha (clippedPart_opinion ha hM)
    measurable_halfSign halfSign_sq integral_halfSign (cutoff_nonneg hM) 1
      (tendsto_wassersteinTwo_clippedPart ha hM)



theorem tendstoInDistribution_futureLoss_boundedRangeRule (hT : HasLaw T (gaussianReal 0 1) ν) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → I) =>
      (boundedRangeRule ha hM).futureLoss halfSign n (samplePrefix n ω)) atTop
      (fun ω => (Icc (-1) 1).indicator
        (fun _ => ∫ z, max (z ^ 2 - (M + 2) ^ 2) 0 ∂gaussianReal 0 1) (T ω))
      (fun _ => Measure.infinitePi fun _ : ℕ => (volume : Measure I)) ν :=
  tendstoInDistribution_futureLoss_switch volume ha (clippedPart_opinion ha hM)
    measurable_halfSign halfSign_sq integral_halfSign (cutoff_nonneg hM) 1
      (tendsto_wassersteinTwo_clippedPart ha hM) hT

 
theorem boundedRangeRule_conclusions_fail :
    (¬VanishesInProbability (volume : Measure I) fun n x => wassersteinTwo
      (empiricalErrorLaw ((boundedRangeRule ha hM).terminalLaw halfSign) halfSign n x)
        (gaussianReal 0 Var[halfSign; (volume : Measure I)].toNNReal)) ∧
    (¬VanishesInProbability (volume : Measure I) fun n x => wassersteinTwo
      (empiricalErrorLaw ((boundedRangeRule ha hM).terminalLaw halfSign) halfSign n x)
        (empiricalErrorLaw (bootstrapKernel measurable_halfSign) halfSign n x)) ∧
    ¬(ConvergesInProbability (volume : Measure I) (fun n x =>
        √n * (∫ y, halfSign y ∂((boundedRangeRule ha hM).opinion n x) - empMean halfSign n x)) 0 ∧
      ConvergesInProbability (volume : Measure I) ((boundedRangeRule ha hM).futureLoss halfSign) 0 ∧
      ConvergesInProbability (volume : Measure I)
        (fun n x => Var[halfSign; (boundedRangeRule ha hM).opinion n x])
          Var[halfSign; (volume : Measure I)]) := by
  have hv : 0 < Var[halfSign; (volume : Measure I)] := variance_halfSign ▸ one_pos
  have h1 := ((boundedRangeRule ha hM).local_coverage_converse_ceiling (D := Ioo 0 1) ha
    measurable_halfSign (abs_le_one_of_sq_eq_one halfSign_sq) hv subset_rfl subset_closure
      (variance_ceiling_boundedRangeRule ha hM)).2
  have h2 := not_converges_futureLoss_boundedRangeRule ha hM
  refine ⟨fun h => ?_, fun h => ?_, fun h => h2 h.2.1⟩
  · have h3 := (h1.out 2 4).1 h
    exact h2 h3.2.1
  · have h3 := (h1.out 3 4).1 h
    exact h2 h3.2.1

end Example

end CovarianceLoss.BoundedShifts
