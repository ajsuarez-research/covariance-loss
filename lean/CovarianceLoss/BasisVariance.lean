import CovarianceLoss.BetaMarginals
import Mathlib.Analysis.InnerProductSpace.l2Space

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {Ω E H ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

omit [CompleteSpace H] in
theorem countable_orthonormal [TopologicalSpace.SeparableSpace H]
    {b : ι → H} (hb : Orthonormal ℝ b) : Countable ι := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  choose f hf using fun i ↦ hd.exists_dist_lt (b i) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨f, fun i j hij ↦ ?_⟩
  by_contra h
  have hdist := dist_triangle_right (b i) (b j) (d (f j))
  have hi := hf i
  rw [hij] at hi
  have hlt := hdist.trans_lt (add_lt_add hi (hf j))
  rw [dist_eq_norm] at hlt
  have he := norm_sub_sq_real (b i) (b j)
  rw [hb.1 i, hb.1 j, hb.inner_eq_zero h] at he
  nlinarith [norm_nonneg (b i - b j)]

omit [IsProbabilityMeasure q] [CompleteSpace H] in
theorem integral_parseval [Countable ι] (b : HilbertBasis ι ℝ H) (hi : MemLp Φ 2 q) :
    HasSum (fun i ↦ ∫ x, ‖⟪b i, Φ x⟫‖ ^ 2 ∂q) (∫ x, ‖Φ x‖ ^ 2 ∂q) := by
  refine hasSum_integral_of_dominated_convergence (fun i x ↦ ‖⟪b i, Φ x⟫‖ ^ 2) ?_ ?_
    (Eventually.of_forall fun x ↦ b.summable_norm_inner_sq (Φ x)) ?_
    (Eventually.of_forall fun x ↦ b.hasSum_norm_inner_sq (Φ x))
  · exact fun i ↦ (hi.const_inner (𝕜 := ℝ) (b i)).norm.integrable_sq.1
  · intro i
    exact Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg (sq_nonneg _)).le
  · simp_rw [b.tsum_norm_inner_sq]
    exact hi.norm.integrable_sq

theorem featureVariance_trace [Countable ι] (b : HilbertBasis ι ℝ H) (hi : MemLp Φ 2 q) :
    HasSum (fun i ↦ featureVariance q (fun x ↦ ⟪b i, Φ x⟫)) (featureVariance q Φ) := by
  have h := (integral_parseval b hi).sub (b.hasSum_norm_inner_sq (∫ x, Φ x ∂q))
  simp only [featureVariance, integral_inner (hi.integrable (by norm_num))]
  exact h

theorem kernelLoss_trace [Countable ι] (b : HilbertBasis ι ℝ H) {K : Kernel E E}
    [IsMarkovKernel K] (hK : K ∘ₘ q = q) (hi : MemLp Φ 2 q) :
    HasSum (fun i ↦ kernelLoss q K (fun x ↦ ⟪b i, Φ x⟫)) (kernelLoss q K Φ) := by
  obtain ⟨ht, _, he, _⟩ := invariant_variance hK hi
  rw [he]
  refine ((featureVariance_trace b hi).sub (featureVariance_trace b ht)).congr_fun fun i ↦ ?_
  rw [(invariant_variance hK (hi.const_inner (𝕜 := ℝ) (b i))).2.2.1]
  have hi' : Integrable Φ (K ∘ₘ q) := by
    rw [hK]
    exact hi.integrable (by norm_num)
  have h : (fun x ↦ ⟪b i, ∫ y, Φ y ∂K x⟫) =ᵐ[q] fun x ↦ ∫ y, ⟪b i, Φ y⟫ ∂K x := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp hi'] with x hx
    exact (integral_inner hx _).symm
  simp only [featureVariance, integral_congr_ae h]
  congr 2
  exact integral_congr_ae (h.symm.fun_comp (fun r : ℝ ↦ ‖r‖ ^ 2))

theorem variance_from_directions [TopologicalSpace.SeparableSpace H]
    {V : Ω → H} (hi : MemLp Φ 2 q) (hv : MemLp V 2 μ) (c : H) (s : ℝ)
    (hd : ∀ u : H, (∫ ω, ‖⟪u, V ω - c⟫‖ ^ 2 ∂μ) =
      featureVariance q (fun x ↦ ⟪u, Φ x⟫) / (s + 1)) :
    (∫ ω, ‖V ω - c‖ ^ 2 ∂μ) = featureVariance q Φ / (s + 1) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  let : Countable w := countable_orthonormal b.orthonormal
  have hl := integral_parseval b (hv.sub (memLp_const c))
  have hr := (featureVariance_trace b hi).div_const (s + 1)
  exact (hl.congr_fun (fun i ↦ (hd (b i)).symm)).unique hr

theorem variance_via_basis [TopologicalSpace.SeparableSpace H]
    {M : Kernel Ω E} [IsMarkovKernel M] {s : ℝ} (hs : 0 < s)
    (h : BetaMarginals μ M q s) (hm : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    (∫ ω, ‖(∫ x, Φ x ∂M ω) - ∫ x, Φ x ∂q‖ ^ 2 ∂μ) = featureVariance q Φ / (s + 1) := by
  have he := mixture_of_rectangles hs (rectangles_of_beta hs h)
  have hiM : MemLp Φ 2 (M ∘ₘ μ) := by rwa [he]
  refine variance_from_directions hi (memLp_feature_mean hiM) _ s fun u ↦ ?_
  have hsm : StronglyMeasurable (fun x ↦ ⟪u, Φ x⟫) := stronglyMeasurable_const.inner hm
  refine Eq.trans (integral_congr_ae ?_) (variance_of_beta hs h hsm (hi.const_inner u))
  filter_upwards [Measure.ae_integrable_of_integrable_comp (hiM.integrable (by norm_num))]
    with ω hω
  rw [inner_sub_right, integral_inner hω, integral_inner (hi.integrable (by norm_num))]

end CovarianceLoss.HilbertCoupling
