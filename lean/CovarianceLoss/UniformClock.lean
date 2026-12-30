import CovarianceLoss.GaussianInterval.UrnMixtureLimit
import CovarianceLoss.BoundedLipschitz
import CovarianceLoss.HorizonFourth

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology

namespace CovarianceLoss.GaussianInterval

open HarmonicRule

universe u

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem boundedLipschitz_smul_target_le (μ γ : Measure H) [IsProbabilityMeasure γ]
    (hi : Integrable (id : H → H) γ) (s t : ℝ) :
    boundedLipschitz μ (γ.map fun z => s • z) ≤
      boundedLipschitz μ (γ.map fun z => t • z) +
        ENNReal.ofReal (|s - t| * ∫ z, ‖z‖ ∂γ) := by
  refine iSup_le fun f => iSup_le fun hb => iSup_le fun hf => ?_
  have hi' (r : ℝ) : Integrable (fun z => f (r • z)) γ := by
    refine Integrable.of_bound (hf.continuous.comp
      (continuous_const.smul continuous_id)).aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hb _
  have hs (r : ℝ) : (∫ z, f z ∂(γ.map fun z => r • z)) = ∫ z, f (r • z) ∂γ :=
    integral_map (by fun_prop) hf.continuous.aestronglyMeasurable
  have hd : |(∫ z, f z ∂(γ.map fun z => t • z)) - ∫ z, f z ∂(γ.map fun z => s • z)| ≤
      |s - t| * ∫ z, ‖z‖ ∂γ := by
    rw [hs, hs, ← integral_sub (hi' t) (hi' s), ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.norm.const_mul _) (ae_of_all _ fun z => ?_)
    have h := hf.dist_le_mul (t • z) (s • z)
    simpa only [dist_eq_norm_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm t,
      NNReal.coe_one, one_mul] using h
  refine le_trans ?_ (add_le_add (boundedLipschitz_test μ
    (γ.map fun z => t • z) hb hf) le_rfl)
  rw [← ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by positivity))]
  exact ENNReal.ofReal_le_ofReal ((abs_sub_le _ _ _).trans (add_le_add le_rfl hd))

theorem tendsto_boundedLipschitz_smul_target {μ : ℕ → Measure H} {γ : Measure H}
    [IsProbabilityMeasure γ] (hi : Integrable (id : H → H) γ) {s : ℕ → ℝ} {t : ℝ}
    (hs : Tendsto s atTop (𝓝 t))
    (hw : Tendsto (fun i => wassersteinTwo (μ i) (γ.map fun z => t • z)) atTop (𝓝 0)) :
    Tendsto (fun i => boundedLipschitz (μ i) (γ.map fun z => s i • z)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => |s i - t| * ∫ z, ‖z‖ ∂γ) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_mul] using
      ((hs.sub_const t).abs.mul_const (∫ z, ‖z‖ ∂γ))
  have h := hw.add ((ENNReal.continuous_ofReal.tendsto 0).comp ht)
  rw [ENNReal.ofReal_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun i => (boundedLipschitz_smul_target_le (μ i) γ hi (s i) t).trans ?_
  exact add_le_add (boundedLipschitz_le_wassersteinTwo _ _) le_rfl

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {P : Measure E}
  [IsProbabilityMeasure P] [CompleteSpace H] [SecondCountableTopology H] {Φ : E → H}
  {B : ℝ} {G : ProbabilityMeasure H} [IsGaussian (G : Measure H)]

theorem uniform_boundedLipschitz_polyaRule (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (h0 : ∫ z, z ∂(G : Measure H) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance P Φ)
    (Q₁ : Measure E) [IsProbabilityMeasure Q₁] {b : ℝ} (hb : 0 < b)
    (x : ∀ n, Fin n → E)
    (hC : Tendsto (fun n => traceNorm (featureCovariance ((polyaRule Q₁ hb).opinion n (x n)) Φ -
      featureCovariance P Φ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (j : ℝ) / (b + n + j) ∈ Icc ε (1 - ε) →
      boundedLipschitz ((polyaRule Q₁ hb).scaledHorizonLaw Φ n (x n) j : Measure H)
        ((G : Measure H).map fun z => √((j : ℝ) / (b + n + j)) • z) < δ := by
  by_contra h
  have hbad := not_eventually.1 h
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop hbad
  push Not at h1
  choose j hj h2 using h1
  obtain ⟨v, hv, ψ, hψ, h3⟩ := isCompact_Icc.tendsto_subseq hj
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hε.trans_le hv.1, by linarith [hv.2]⟩
  have hn := (hφ.comp hψ).tendsto_atTop
  have hw := tendsto_scaledHorizonLaw_polyaRule hΦ hB h0 hG Q₁ hb hn
    (fun i => x (φ (ψ i))) (hC.comp hn) hv' (j := j ∘ ψ) h3
  have ht := (polyaRule Q₁ hb).horizon_wasserstein_of_weak hb hΦ hB
    (fun i => x (φ (ψ i))) hw
  rw [Measure.coe_toProbabilityMeasure] at ht
  have hl := tendsto_boundedLipschitz_smul_target IsGaussian.integrable_id
    (Real.continuous_sqrt.continuousAt.tendsto.comp h3) ht
  obtain ⟨i, hi⟩ := (hl.eventually (gt_mem_nhds hδ)).exists
  exact (not_lt.mpr (h2 (ψ i))) hi

end CovarianceLoss.GaussianInterval
