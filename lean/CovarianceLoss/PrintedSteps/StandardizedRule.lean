import CovarianceLoss.GaussianInterval.PairedQuantile
import CovarianceLoss.GaussianInterval.UrnLimit
import CovarianceLoss.GaussianInterval.VarianceShortfall
import CovarianceLoss.ObservedFourth
import CovarianceLoss.ZeroLossLaw

















namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {f : E → ℝ} {B : ℝ} {P : Measure E}

 
private theorem integral_sq_centredErrorLaw (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (n : ℕ) (x : Fin n → E) :
    ∫ z, z ^ 2 ∂(centredErrorLaw (R.terminalLaw f) n x) =
      n / (a + n + 1) * Var[f; R.opinion n x] - R.futureLoss f n x := by
  rw [centredErrorLaw, integral_map (by fun_prop) (by fun_prop), R.integral_terminalLaw ha hf hB]
  exact R.covariance_loss_identity ha hf hB n x



theorem integral_sq_centredErrorLaw_score [IsProbabilityMeasure P] (ha : 0 < a)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) (n : ℕ) (x : Fin n → E) :
    ∫ z, z ^ 2 ∂(centredErrorLaw (R.terminalLaw (score P f)) n x) =
      n / (a + n + 1) * Var[score P f; R.opinion n x] - R.futureLoss (score P f) n x :=
  R.integral_sq_centredErrorLaw ha (isBoundedScore_score hf hB hv).measurable
    (isBoundedScore_score hf hB hv).bound n x

 
theorem futureLoss_score [IsProbabilityMeasure P] (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) (n : ℕ) (x : Fin n → E) :
    R.futureLoss (score P f) n x = R.futureLoss f n x / Var[f; P] := by
  have hs : √Var[f; P] ^ 2 = Var[f; P] := Real.sq_sqrt hv.le
  have hi : Integrable f (R.opinion n x) := Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun y => by simpa using hB y)
  have h1 := R.covariance_loss_identity ha (isBoundedScore_score hf hB hv).measurable
    (isBoundedScore_score hf hB hv).bound n x
  have h2 := R.covariance_loss_identity ha hf hB n x
  have h3 : score P f = fun y => -((√Var[f; P])⁻¹ * ∫ y, f y ∂P) + (√Var[f; P])⁻¹ * f y := by
    funext y
    rw [score]
    ring
  have h4 : Var[score P f; R.opinion n x] = Var[f; R.opinion n x] / Var[f; P] := by
    rw [h3, variance_const_add (hf.const_mul _).aestronglyMeasurable, variance_const_mul, inv_pow,
      hs]
    ring
  have h5 : ∫ z, (√n * (z - ∫ y, score P f y ∂(R.opinion n x))) ^ 2
      ∂(R.terminalLaw (score P f) n x) =
      (∫ z, (√n * (z - ∫ y, f y ∂(R.opinion n x))) ^ 2 ∂(R.terminalLaw f n x)) / Var[f; P] := by
    have h6 : ∫ y, score P f y ∂(R.opinion n x) =
        -((√Var[f; P])⁻¹ * ∫ y, f y ∂P) + (√Var[f; P])⁻¹ * ∫ y, f y ∂(R.opinion n x) := by
      rw [h3, integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
      simp
    rw [h6, h3, R.terminalLaw_affine ha hf hB, integral_map (by fun_prop) (by fun_prop),
      ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [show √n * (-((√Var[f; P])⁻¹ * ∫ y, f y ∂P) + (√Var[f; P])⁻¹ * z -
      (-((√Var[f; P])⁻¹ * ∫ y, f y ∂P) + (√Var[f; P])⁻¹ * ∫ y, f y ∂(R.opinion n x))) =
      (√Var[f; P])⁻¹ * (√n * (z - ∫ y, f y ∂(R.opinion n x))) by ring, mul_pow, inv_pow, hs]
    ring
  rw [h5, h2, h4] at h1
  have h7 : R.futureLoss (score P f) n x =
      n / (a + n + 1) * (Var[f; R.opinion n x] / Var[f; P]) -
        (n / (a + n + 1) * Var[f; R.opinion n x] - R.futureLoss f n x) / Var[f; P] := by linarith
  rw [h7]
  ring



theorem integral_fourth_centredErrorLaw_le (ha : 0 < a) {g : E → ℝ} (hg : Measurable g) {G : ℝ}
    (hG : ∀ x, |g x| ≤ G) (n : ℕ) (x : Fin n → E) :
    ∫ z, z ^ 4 ∂(centredErrorLaw (R.terminalLaw g) n x) ≤ 3 * G ^ 4 := by
  obtain ⟨-, h1, h2, -⟩ := R.observed_fourth ha n x hg.stronglyMeasurable (B := G)
    (fun z => by simpa using hG z)
  have hT := R.stronglyMeasurable_terminalFeature hg.stronglyMeasurable n x
  rw [integral_map (by fun_prop) (by fun_prop)] at h1
  rw [centredErrorLaw, integral_map (by fun_prop) (by fun_prop), R.integral_terminalLaw ha hg hG,
    R.terminalLaw_eq_terminalFeature ha hg hG,
    integral_map hT.measurable.aemeasurable (by fun_prop)]
  refine le_trans (le_of_eq ?_) ((le_add_of_nonneg_right (sq_nonneg _)).trans (h1.trans h2))
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Function.comp_apply, smul_eq_mul, Real.norm_eq_abs]
  rw [← abs_pow, abs_of_nonneg (by positivity)]






theorem continuation_variance_split (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    n / Var[f; P] * Var[fun z => z; R.terminalLaw f n x] =
      reportedWidth (R.terminalLaw f n x) Var[f; P] n +
        n / Var[f; P] * ∫ u in Ioo (0 : ℝ) 1,
          (lawMidpoint (R.terminalLaw f n x) u - ∫ y, f y ∂(R.opinion n x)) ^ 2 := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have h := variance_eq_halfWidthSq_add (R.memLp_terminalLaw ha hf hB hv hn x)
  rw [R.integral_terminalLaw ha hf hB, toReal_halfWidthSq] at h
  rw [h, mul_add]
  congr 1
  rw [reportedWidth, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have h2 : ∫ u in Ioo (0 : ℝ) 1, (lawQuantile (R.terminalLaw f n x) ((1 + u) / 2) -
      lawQuantile (R.terminalLaw f n x) ((1 - u) / 2)) ^ 2 =
      4 * ∫ u in Ioo (0 : ℝ) 1, lawHalfWidth (R.terminalLaw f n x) u ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [lawHalfWidth]
    ring
  rw [h2]
  field_simp

end CovarianceLoss.GaussianInterval.HarmonicRule
