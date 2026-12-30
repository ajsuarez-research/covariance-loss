import CovarianceLoss.HorizonQuantile
import CovarianceLoss.GaussianInterval.SingleLevel

open MeasureTheory ProbabilityTheory Filter Topology Set
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ} {B : ℝ}

noncomputable def adjustedHorizonLaw (f : E → ℝ) (n : ℕ) (x : Fin n → E) (k : ℕ) (c : ℝ) :
    Measure ℝ :=
  (continuation (R.future n) x).map fun ω ↦
    (∫ y, f y ∂R.opinion n x) + c * (pathMean (R.future n) f x k ω - ∫ y, f y ∂R.opinion n x)

omit [StandardBorelSpace E] [Nonempty E] in
theorem adjustedHorizonLaw_one (n : ℕ) (x : Fin n → E) (k : ℕ) :
    R.adjustedHorizonLaw f n x k 1 =
      (continuation (R.future n) x).map (pathMean (R.future n) f x k) := by
  simp [adjustedHorizonLaw]

omit [StandardBorelSpace E] [Nonempty E] in
theorem isProbabilityMeasure_adjustedHorizonLaw (hf : Measurable f)
    (n : ℕ) (x : Fin n → E) (k : ℕ) (c : ℝ) :
    IsProbabilityMeasure (R.adjustedHorizonLaw f n x k c) := by
  have hm : Measurable (pathMean (R.future n) f x k) :=
    (hf.stronglyMeasurable.integral_kernel (κ := R.future n k)).measurable.comp
      (measurable_withStart x k)
  unfold adjustedHorizonLaw
  refine ⟨?_⟩
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]

omit [StandardBorelSpace E] [Nonempty E] in
theorem adjustedHorizonLaw_rescale (hf : Measurable f)
    (n : ℕ) (x : Fin n → E) (k : ℕ) (c σ : ℝ) :
    (R.adjustedHorizonLaw f n x k c).map (fun z ↦ √n / σ * (z - ∫ y, f y ∂R.opinion n x)) =
      (R.scaledHorizonLaw f n x k : Measure ℝ).map (fun z ↦ c / σ * z) := by
  have hm : Measurable (pathMean (R.future n) f x k) :=
    (hf.stronglyMeasurable.integral_kernel (κ := R.future n k)).measurable.comp
      (measurable_withStart x k)
  rw [adjustedHorizonLaw, scaledHorizonLaw_real _ hf, Measure.coe_toProbabilityMeasure,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext ω
  simp only [Function.comp_apply]
  ring

variable {P : Measure E} {k : ℕ → ℕ} {r : ℝ}
  {c : ℕ → ℝ} {d : ℝ}

include ha in
theorem _root_.CovarianceLoss.PrintedSteps.conditional_quantile_of_prefixLoss (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hσ : 0 < Var[f; P]) (hr : 1 < r)
    (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop (𝓝 r))
    (hv : ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P])
    (hl : ConvergesInProbability P (fun n x => R.prefixLoss f n x (k n)) 0)
    (hd : 0 < d) (hc : Tendsto c atTop (𝓝 d)) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ConvergesInProbability P (fun n x => lawQuantile
      ((R.adjustedHorizonLaw f n x (k n) (c n)).map
        (fun z => √n / √Var[f; P] * (z - ∫ y, f y ∂R.opinion n x))) p)
      (d * √(1 - r⁻¹) * normalQuantile p) := by
  refine VanishesUnder.transfer (S := Measure.infinitePi fun _ : ℕ => P)
    ((vanishesUnder_prefix P _).mpr hv) ((vanishesUnder_prefix P _).mpr hl) ?_
  intro n hn ω hV hL
  let x := fun i => samplePrefix (n i) (ω i)
  have hV' : Tendsto (fun i => Var[f; R.opinion (n i) (x i)]) atTop (𝓝 Var[f; P]) :=
    tendsto_abs_error_iff.mp hV
  have hL' : Tendsto (fun i => R.prefixLoss f (n i) (x i) (k (n i))) atTop (𝓝 0) :=
    tendsto_abs_error_iff.mp hL
  have hq := _root_.CovarianceLoss.PrintedSteps.tendsto_quantile_of_prefixLoss R ha hf hB hn x hr (k := k ∘ n) (hk.comp hn)
    hσ hV' hL' hp
  have hs := (hc.comp hn).div_const √Var[f; P] |>.mul hq
  have he : d / √Var[f; P] * (√(1 - r⁻¹) * √Var[f; P] * normalQuantile p) =
      d * √(1 - r⁻¹) * normalQuantile p := by
    have hp' : 0 < √Var[f; P] := Real.sqrt_pos.mpr hσ
    field_simp
  rw [he] at hs
  apply tendsto_abs_error_iff.mpr
  refine hs.congr' ?_
  filter_upwards [(hc.comp hn).eventually_const_lt hd] with i hi
  rw [R.adjustedHorizonLaw_rescale hf]
  exact (lawQuantile_map_const_mul _ (div_pos hi (Real.sqrt_pos.mpr hσ)) hp).symm

include ha in
theorem conditional_horizon_quantile (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hσ : 0 < Var[f; P]) (hr : 1 < r)
    (hk : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k n) / n) atTop (𝓝 r))
    (hv : ConvergesInProbability P (fun n x ↦ Var[f; R.opinion n x]) Var[f; P])
    (hl : ConvergesInProbability P (R.futureLoss f) 0)
    (hd : 0 < d) (hc : Tendsto c atTop (𝓝 d)) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ConvergesInProbability P (fun n x ↦ lawQuantile
      ((R.adjustedHorizonLaw f n x (k n) (c n)).map
        (fun z ↦ √n / √Var[f; P] * (z - ∫ y, f y ∂R.opinion n x))) p)
      (d * √(1 - r⁻¹) * normalQuantile p) := by
  exact _root_.CovarianceLoss.PrintedSteps.conditional_quantile_of_prefixLoss R ha hf hB hσ hr hk hv
    (R.conditional_prefixLoss_of_total ha hf hB hl) hd hc hp

end CovarianceLoss.GaussianInterval.HarmonicRule
