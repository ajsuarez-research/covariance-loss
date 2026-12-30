import CovarianceLoss.FixedKernel.HistoryCoupling
import CovarianceLoss.HarmonicFeatureLoss
import CovarianceLoss.SpectralCollapse.RadiusMoment










namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {K : Kernel E E}
  [IsMarkovKernel K] {a : ℝ} {R : HarmonicRule E a}

 
theorem UsesKernel.map_draw (h : UsesKernel R K) (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) :
    (continuation (R.future n) x).map (fun y => y k) = R.opinion n x := by
  have hs : 0 < a + n := by positivity
  have h1 : (drawSequence E).map (fun y => y k) = evaluation E := by
    ext m : 1
    rw [Kernel.map_apply _ (measurable_pi_apply k), drawSequence_apply]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (m : Measure E)) k).map_eq
  rw [h.continuation_eq_mixture ha n x, Measure.map_comp _ _ (measurable_pi_apply k), h1]
  exact evaluation_comp_rowStickLaw K hs _ (h.comp_opinion n x)

 
theorem UsesKernel.future_comp (h : UsesKernel R K) (ha : 0 < a) (n : ℕ) (x : Fin n → E) (k : ℕ) :
    R.future n k ∘ₘ (continuation (R.future n) x).map (withStart x k) = R.opinion n x := by
  have hm : Measurable fun y : ℕ → E => (withStart x k y, y k) :=
    (measurable_withStart x k).prodMk (measurable_pi_apply k)
  have h1 := congrArg (Measure.map Prod.snd) (continuation_draw (R.future n) x k).map_eq
  rw [Measure.map_map measurable_snd hm] at h1
  exact (Measure.snd_compProd _ _).symm.trans (h1.symm.trans (h.map_draw ha n x k))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

omit [StandardBorelSpace E] [Nonempty E] [IsMarkovKernel K] [CompleteSpace H] in


theorem UsesKernel.stepDeficit_eq (h : UsesKernel R K) (n k : ℕ) (z : History (Fin n → E) E k) :
    R.stepDeficit Φ n k z = ∫ y, featureVariance (K y) Φ ∂(R.future n k z) := by
  rw [HarmonicRule.stepDeficit, kernelLoss]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact congrArg (fun μ : Measure E => featureVariance μ Φ) (h (n + k) (Fin.append z.1 z.2) y)

 
theorem UsesKernel.integral_stepDeficit (h : UsesKernel R K) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    ∫ y, R.stepDeficit Φ n k (withStart x k y) ∂(continuation (R.future n) x) =
      kernelLoss (R.opinion n x) K Φ := by
  have hv : StronglyMeasurable fun y => featureVariance (K y) Φ :=
    ((hΦ.norm.pow 2).integral_kernel (κ := K)).sub ((hΦ.integral_kernel (κ := K)).norm.pow 2)
  have h1 : Integrable (fun y => featureVariance (K y) Φ)
      (R.future n k ∘ₘ (continuation (R.future n) x).map (withStart x k)) := by
    rw [h.future_comp ha n x k]
    exact (invariant_variance (h.comp_opinion n x) hi).2.1
  have h2 := setIntegral_feature_mean h1 Set.univ
  rw [Measure.restrict_univ, h.future_comp ha n x k,
    integral_map (measurable_withStart x k).aemeasurable
      (hv.integral_kernel (κ := R.future n k)).aestronglyMeasurable] at h2
  simp_rw [h.stepDeficit_eq]
  exact h2

 
theorem UsesKernel.featureLoss_eq (h : UsesKernel R K) (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    R.featureLoss Φ n x = n * (kernelLoss (R.opinion n x) K Φ / (a + n + 1)) := by
  have hb : 0 < a + n + 1 := by positivity
  rw [HarmonicRule.featureLoss, pathLoss]
  simp_rw [h.integral_stepDeficit ha n x hΦ hi]
  congr 1
  have h1 := ((SpectralCollapse.hasSum_inv_mul_inv_succ hb).mul_left
    (kernelLoss (R.opinion n x) K Φ)).tsum_eq
  rw [div_eq_mul_inv, ← h1]
  refine tsum_congr fun k => ?_
  rw [div_eq_mul_inv, mul_inv, show a + n + k + 1 = a + n + 1 + k by ring,
    show a + n + k + 2 = a + n + 1 + k + 1 by ring]

 
theorem UsesKernel.featureLoss_eq_coupling (h : UsesKernel R K) (ha : 0 < a) (n : ℕ)
    (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    R.featureLoss Φ n x = n * ∫ p, ‖∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E) -
      ∫ z, Φ z ∂(directing K p.1 : Measure E)‖ ^ 2 ∂(rowCoupling K (a + n) (R.opinion n x)) := by
  rw [h.featureLoss_eq ha n x hΦ hi, h.integral_norm_sq_rowCoupling ha n x hΦ hi]

end CovarianceLoss.FixedKernel
