import CovarianceLoss.PolyaStick
import CovarianceLoss.FeatureLaws
import CovarianceLoss.TraceVariance

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) {f : E → ℝ} {B : ℝ}

theorem stick_charFun_le (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (n : ℕ) (x : Fin n → E) {v : ℝ} (hv : 0 ≤ v) (hvB : v ≤ B ^ 2) (t : ℝ) :
    ‖charFun (R.scaledStickLaw ha f n x : Measure ℝ) t - (Real.exp (-(t ^ 2 / 2 * v)) : ℂ)‖ ≤
      HarmonicPath.gaussianError t B (a + n) 0 |featureVariance (R.opinion n x) f - v| n := by
  obtain ⟨hm, hb⟩ := stick_terminalBounds (by positivity : 0 < a + n) (R.opinion n x)
    hf hB (n := n) (by linarith)
  have h := hb.gaussian v hv hvB t
  have hF : Measurable (fun p : ProbabilityMeasure E ↦ ∫ y, f y ∂(p : Measure E)) :=
    (hf.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable
  rw [hm, Measure.map_map (by fun_prop) hF] at h
  rw [featureVariance_eq_variance (memLp_two_of_abs_le hf hB), scaledStickLaw,
    Measure.coe_toProbabilityMeasure]
  exact h

theorem tendsto_stick_scalar (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    {v : ℝ≥0} (hvB : (v : ℝ) ≤ B ^ 2)
    (hv : Tendsto (fun i ↦ featureVariance (R.opinion (n i) (x i)) f) atTop (𝓝 (v : ℝ))) :
    Tendsto (fun i ↦ R.scaledStickLaw ha f (n i) (x i)) atTop
      (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
  have hg : charFun (gaussianReal 0 v) t = (Real.exp (-(t ^ 2 / 2 * v)) : ℂ) := by
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hd : Tendsto (fun i ↦ |featureVariance (R.opinion (n i) (x i)) f - v|) atTop (𝓝 0) :=
    by simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hv
  rw [Measure.coe_toProbabilityMeasure, hg, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ R.stick_charFun_le ha hf hB _ (x i) v.coe_nonneg hvB t)
    (tendsto_gaussianError ha.le hn tendsto_const_nhds hd t B)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

omit [StandardBorelSpace E] [Nonempty E] in
theorem map_inner_scaledStickLaw (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (u : H) (n : ℕ) (x : Fin n → E) :
    (R.scaledStickLaw ha Φ n x).map (fun z ↦ ⟪u, z⟫) =
      R.scaledStickLaw ha (fun y ↦ ⟪u, Φ y⟫) n x := by
  have hm : Measurable (fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E)) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  have hF : Measurable (fun z : H ↦ √n • (z - ∫ y, Φ y ∂R.opinion n x)) := by fun_prop
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, scaledStickLaw, scaledStickLaw,
    Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
    Measure.map_map (by fun_prop) (hF.comp hm)]
  congr 1
  funext p
  simp only [Function.comp_apply, real_inner_smul_right, inner_sub_right,
    integral_inner (integrable_of_norm_le hΦ hB (R.opinion n x)),
    integral_inner (integrable_of_norm_le hΦ hB (p : Measure E)), smul_eq_mul]

theorem tendsto_stick_inner (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (u : H) {p : Measure E} [IsProbabilityMeasure p]
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    (hv : Tendsto (fun i ↦ featureVariance (R.opinion (n i) (x i)) (fun y ↦ ⟪u, Φ y⟫))
      atTop (𝓝 (featureVariance p (fun y ↦ ⟪u, Φ y⟫)))) :
    Tendsto (fun i ↦ (R.scaledStickLaw ha Φ (n i) (x i)).map (fun z ↦ ⟪u, z⟫)) atTop
      (𝓝 (gaussianReal 0 (featureVariance p (fun y ↦ ⟪u, Φ y⟫)).toNNReal).toProbabilityMeasure) := by
  have hf := stronglyMeasurable_inner_left hΦ u
  have hb : ∀ y, ‖⟪u, Φ y⟫‖ ≤ ‖u‖ * B := abs_inner_le_of_norm_le hB u
  have he := Real.coe_toNNReal _ (featureVariance_nonneg hf hb p)
  simp_rw [R.map_inner_scaledStickLaw ha hΦ hB]
  exact R.tendsto_stick_scalar ha hf.measurable (abs_inner_le_of_norm_le hB u) hn x
    (he.le.trans (featureVariance_le hb p)) (by rwa [he])

end CovarianceLoss.GaussianInterval.HarmonicRule
