import CovarianceLoss.TraceClass.ExactLoss

















namespace CovarianceLoss.ReverseRoute

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.TraceClass

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) (n : ℕ) (x : Fin n → E)

include ha in
 
theorem future_comp_historyLaw_of_martingale (k : ℕ) :
    R.future n k ∘ₘ historyLaw R n x k = R.opinion n x := by
  have hs : 0 ≤ a + n := by positivity
  refine Measure.ext fun A hA => ?_
  have hf : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hB : ∀ y, |A.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := fun y => by
    by_cases hy : y ∈ A <;> simp [hy]
  have h2 : ∀ k y, pathMean (R.future n) (A.indicator fun _ => (1 : ℝ)) x k y =
      (R.future n k (withStart x k y)).real A := fun k y => by
    rw [pathMean, integral_indicator_const _ hA, smul_eq_mul, mul_one]
  have hint : ∀ k, Integrable (pathMean (R.future n) (A.indicator fun _ => (1 : ℝ)) x k)
      (continuation (R.future n) x) := fun k =>
    integrable_of_abs_le ((HarmonicSteps.stronglyMeasurable_pathMean hf x k).mono
      ((futureFiltration E x).le k)).measurable fun y => abs_integral_le_of_abs_le hB
  have h3 : ∫ y, pathMean (R.future n) (A.indicator fun _ => (1 : ℝ)) x k y
      ∂continuation (R.future n) x = (R.opinion n x).real A := by
    induction k with
    | zero =>
      have h0 : ∀ y : ℕ → E, withStart x 0 y = start x := fun y =>
        Prod.ext rfl (Subsingleton.elim _ _)
      simp only [h2, h0]
      rw [integral_const, probReal_univ, one_smul, R.future_zero]
    | succ k ih =>
      have h4 := integral_condExp ((futureFiltration E x).le k)
        (f := fun y => pathMean (R.future n) (A.indicator fun _ => (1 : ℝ)) x (k + 1) y -
          pathMean (R.future n) (A.indicator fun _ => (1 : ℝ)) x k y)
        (μ := continuation (R.future n) x)
      rw [integral_congr_ae ((R.harmonicSteps n).condExp_pathMean_step hs hf hB x k),
        integral_sub (hint (k + 1)) (hint k), ih] at h4
      simp only [Pi.zero_apply, integral_zero] at h4
      linarith
  have hm : Measurable fun z => R.future n k z A := (R.future n k).measurable_coe hA
  rw [Measure.bind_apply hA (R.future n k).aemeasurable, historyLaw,
    lintegral_map hm (measurable_withStart x k)]
  simp only [h2] at h3
  have h5 : ∀ y, R.future n k (withStart x k y) A =
      ENNReal.ofReal ((R.future n k (withStart x k y)).real A) := fun y =>
    (ofReal_measureReal (measure_ne_top _ _)).symm
  simp only [h5]
  rw [← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun y => measureReal_nonneg), h3,
    ofReal_measureReal (measure_ne_top _ _)]
  exact (hint k).congr (ae_of_all _ (h2 k))

end CovarianceLoss.ReverseRoute
