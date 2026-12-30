import CovarianceLoss.HorizonInterval
import CovarianceLoss.Intervention.ShiftedCentering

open MeasureTheory ProbabilityTheory Filter Topology Set
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ} {B : ℝ}
  {P : Measure E} [IsProbabilityMeasure P] {k : ℕ → ℕ} {r : ℝ}
  {c : ℕ → ℝ} {d α : ℝ}

omit [StandardBorelSpace E] [Nonempty E] in
theorem tendsto_parameter_opinion_Icc (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hσ : 0 < Var[f; P]) (hcent : ConvergesInProbability P
      (fun n x ↦ √n * (∫ y, f y ∂R.opinion n x - empMean f n x)) 0)
    (s t : ℝ) :
    Tendsto (fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ ↦ P)
      {ω | √n / √Var[f; P] * (∫ y, f y ∂P - ∫ y, f y ∂R.opinion n (samplePrefix n ω))
        ∈ Icc s t}) atTop (𝓝 (gaussianReal 0 1 (Icc s t))) := by
  have hs := Real.sqrt_pos.mpr hσ
  have hna := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.mpr hσ).ne'
  let Z := fun (n : ℕ) (ω : ℕ → E) ↦ √(n : ℝ) * (∫ y, f y ∂R.opinion n (samplePrefix n ω) -
    empMean f n (samplePrefix n ω))
  have he (e η : ℝ) (hη : 0 < η) :
      Tendsto (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ P)
        {ω | η ≤ |e - Z n ω - e|}) atTop (𝓝 0) := by
    refine (hcent.tendsto_measure_le_abs hη).congr fun n ↦ ?_
    congr 1
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, sub_right_comm e, sub_self, zero_sub, abs_neg]
  have h := tendsto_measure_between (Intervention.tendsto_measure_empMean_Icc hf hB hσ)
    (he (-(√Var[f; P] * t))) (he (-(√Var[f; P] * s)))
  rw [gaussianReal_Icc_div _ hσ, zero_div, neg_zero] at h
  refine h.congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_Icc, Z]
  set q := ∫ y, f y ∂R.opinion n (samplePrefix n ω)
  set e := empMean f n (samplePrefix n ω)
  have h1 : √n / √Var[f; P] * (∫ y, f y ∂P - q) =
      -(√n * (e - ∫ y, f y ∂P) + √n * (q - e)) / √Var[f; P] := by ring
  rw [h1, le_div_iff₀ hs, div_le_iff₀ hs]
  constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

include ha in
theorem _root_.CovarianceLoss.PrintedSteps.tendsto_adjusted_coverage_of_prefixLoss (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hσ : 0 < Var[f; P]) (hr : 1 < r)
    (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop (𝓝 r))
    (hv : ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P])
    (hl : ConvergesInProbability P (fun n x => R.prefixLoss f n x (k n)) 0)
    (hcent : ConvergesInProbability P
      (fun n x => √n * (∫ y, f y ∂R.opinion n x - empMean f n x)) 0)
    (hd : 0 < d) (hc : Tendsto c atTop (𝓝 d)) (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | (∫ y, f y ∂P) ∈ equalTailed
        (R.adjustedHorizonLaw f n (samplePrefix n ω) (k n) (c n)) α})
      atTop (𝓝 (gaussianReal 0 1 (Icc (-(d * √(1 - r⁻¹) * normalQuantile (1 - α / 2)))
        (d * √(1 - r⁻¹) * normalQuantile (1 - α / 2))))) := by
  have hp : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hp' : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hna := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hν (n : ℕ) (ω : ℕ → E) := R.isProbabilityMeasure_adjustedHorizonLaw
    hf n (samplePrefix n ω) (k n) (c n)
  have hq {p : ℝ} (h : p ∈ Ioo (0 : ℝ) 1) (η : ℝ) (hη : 0 < η) :
      Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
        {ω | η ≤ |lawQuantile
          ((R.adjustedHorizonLaw f n (samplePrefix n ω) (k n) (c n)).map
            (fun z => √n / √Var[f; P] * (z - ∫ y, f y ∂R.opinion n (samplePrefix n ω)))) p -
          d * √(1 - r⁻¹) * normalQuantile p|}) atTop (𝓝 0) := by
    have ht := _root_.CovarianceLoss.PrintedSteps.conditional_quantile_of_prefixLoss R ha hf hB hσ hr hk hv hl hd hc h
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
    simpa only [ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] using ht
  refine tendsto_coverage_of_quantiles
    (μ := fun _ => Measure.infinitePi fun _ : ℕ => P)
    (ν := fun n ω => R.adjustedHorizonLaw f n (samplePrefix n ω) (k n) (c n))
    (c := fun n ω => ∫ y, f y ∂R.opinion n (samplePrefix n ω))
    (θ := fun _ _ => ∫ y, f y ∂P) (r := fun n => √n / √Var[f; P])
    ?_ hα ?_ (hq hp') (R.tendsto_parameter_opinion_Icc hf hB hσ hcent)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos (Real.sqrt_pos.2 (by exact_mod_cast hn)) (Real.sqrt_pos.mpr hσ)
  · rw [normalQuantile_one_sub hp.1 hp.2, mul_neg, neg_neg]
    exact hq hp

include ha in
theorem tendsto_adjusted_coverage (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hσ : 0 < Var[f; P]) (hr : 1 < r)
    (hk : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k n) / n) atTop (𝓝 r))
    (hv : ConvergesInProbability P (fun n x ↦ Var[f; R.opinion n x]) Var[f; P])
    (hl : ConvergesInProbability P (R.futureLoss f) 0)
    (hcent : ConvergesInProbability P
      (fun n x ↦ √n * (∫ y, f y ∂R.opinion n x - empMean f n x)) 0)
    (hd : 0 < d) (hc : Tendsto c atTop (𝓝 d)) (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (Measure.infinitePi fun _ : ℕ ↦ P)
      {ω | (∫ y, f y ∂P) ∈ equalTailed
        (R.adjustedHorizonLaw f n (samplePrefix n ω) (k n) (c n)) α})
      atTop (𝓝 (gaussianReal 0 1 (Icc (-(d * √(1 - r⁻¹) * normalQuantile (1 - α / 2)))
        (d * √(1 - r⁻¹) * normalQuantile (1 - α / 2))))) := by
  exact _root_.CovarianceLoss.PrintedSteps.tendsto_adjusted_coverage_of_prefixLoss R ha hf hB hσ hr hk hv
    (R.conditional_prefixLoss_of_total ha hf hB hl) hcent hd hc hα

end CovarianceLoss.GaussianInterval.HarmonicRule
