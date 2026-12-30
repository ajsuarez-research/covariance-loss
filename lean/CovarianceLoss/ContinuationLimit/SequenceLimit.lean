import CovarianceLoss.ContinuationLimit.RuleLimit
import CovarianceLoss.WeakTransport
import Mathlib.MeasureTheory.Measure.LevyConvergence











namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u



theorem tendsto_wassersteinTwo_of_charFun {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {Q : ℕ → ProbabilityMeasure F}
    {P : ProbabilityMeasure F} {K : ℝ≥0}
    (hK : ∀ j, ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(Q j : Measure F) ≤ K)
    (h : ∀ t, Tendsto (fun j => charFun (Q j : Measure F) t) atTop
      (𝓝 (charFun (P : Measure F) t))) :
    Tendsto (fun j => wassersteinTwo (Q j : Measure F) (P : Measure F)) atTop (𝓝 0) := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  exact tendsto_wassersteinTwo_of_fourth (ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 h) hK

section Limit

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℕ → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Φ : E → F} {B : ℝ}

 
theorem tendsto_charFun_errorLaw (R : ∀ j, HarmonicRule E (a j)) (ha : ∀ j, 0 < a j)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) {n m : ℕ → ℕ} (x : ∀ j, Fin (n j) → E)
    (hm : ∀ j, (m j : ℝ) ≤ a j + n j) (hs : Tendsto (fun j => a j + n j) atTop atTop)
    (hr : Tendsto (fun j => (m j : ℝ) * (a j + n j + 1)⁻¹) atTop (𝓝 1)) (t : F) {v : ℝ}
    (hv : 0 ≤ v) (hvB : v ≤ (‖t‖ * B) ^ 2)
    (hV : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ k,
      ∫ y, |smoothedVariance (R j) (fun z => ⟪t, Φ z⟫) (n j + k)
        (Fin.append (x j) (samplePrefix k y)) - v|
          ∂(continuation ((R j).future (n j)) (x j)) ≤ ε) :
    Tendsto (fun j => charFun (errorLaw (R j) Φ (m j) (n j) (x j)) t) atTop
      (𝓝 (Real.exp (-(v / 2)) : ℂ)) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (1 ^ 2 / 2 * (‖t‖ * B) ^ 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact Real.exp_pos _
  have h1 := tendsto_gaussianError_of_ratio hs hr 1 (‖t‖ * B) (ε / c)
  rw [← hc, one_pow, one_div, show c * (2⁻¹ * (ε / c)) = ε / 2 by field_simp] at h1
  filter_upwards [h1.eventually (gt_mem_nhds (half_lt_self hε)), hV (ε / c) (by positivity)]
    with j hj1 hj2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact (norm_charFun_errorLaw_sub_le (R j) (ha j) hΦ hB (hm j) (x j) t hv hvB hj2).trans_lt hj1






theorem tendsto_wassersteinTwo_errorLaw (R : ∀ j, HarmonicRule E (a j)) (ha : ∀ j, 0 < a j)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) {n m : ℕ → ℕ} (x : ∀ j, Fin (n j) → E)
    (hm : ∀ j, (m j : ℝ) ≤ a j + n j) (hs : Tendsto (fun j => a j + n j) atTop atTop)
    (hr : Tendsto (fun j => (m j : ℝ) * (a j + n j + 1)⁻¹) atTop (𝓝 1)) {ν : Measure F}
    [IsProbabilityMeasure ν] {v : F → ℝ} (hν : ∀ t, charFun ν t = (Real.exp (-(v t / 2)) : ℂ))
    (hv : ∀ t, 0 ≤ v t) (hvB : ∀ t, v t ≤ (‖t‖ * B) ^ 2)
    (hV : ∀ t, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ k,
      ∫ y, |smoothedVariance (R j) (fun z => ⟪t, Φ z⟫) (n j + k)
        (Fin.append (x j) (samplePrefix k y)) - v t|
          ∂(continuation ((R j).future (n j)) (x j)) ≤ ε) :
    Tendsto (fun j => wassersteinTwo (errorLaw (R j) Φ (m j) (n j) (x j)) ν) atTop (𝓝 0) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hp := fun j => isProbabilityMeasure_errorLaw (R j) hΦ (m j) (n j) (x j)
  refine tendsto_wassersteinTwo_of_charFun
    (Q := fun j => ⟨errorLaw (R j) Φ (m j) (n j) (x j), hp j⟩) (P := ⟨ν, inferInstance⟩)
    (fun j => lintegral_errorLaw_pow_four_le (R j) (ha j) hΦ hB (hm j) (x j)) fun t => ?_
  change Tendsto (fun j => charFun (errorLaw (R j) Φ (m j) (n j) (x j)) t) atTop
    (𝓝 (charFun ν t))
  rw [hν t]
  exact tendsto_charFun_errorLaw R ha hΦ hB x hm hs hr t (hv t) (hvB t) (hV t)

end Limit

end CovarianceLoss.ContinuationLimit
