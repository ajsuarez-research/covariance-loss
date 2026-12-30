import CovarianceLoss.GaussianInterval.HarmonicRule










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u

theorem variance_le_sq_of_abs_le {E : Type*} [MeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {f : E → ℝ} {B : ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    Var[f; P] ≤ B ^ 2 := by
  have h1 : ∫ x, f x ^ 2 ∂P ≤ B ^ 2 := by
    refine (le_abs_self _).trans (abs_integral_le_of_abs_le fun x => ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  rw [variance_eq_sub (memLp_two_of_abs_le hf hB)]
  simp only [Pi.pow_apply]
  linarith [sq_nonneg (∫ x, f x ∂P)]

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {f : E → ℝ} {B : ℝ}




theorem covariance_loss_identity (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ)
    (x : Fin n → E) :
    ∫ z, (√n * (z - ∫ y, f y ∂(R.opinion n x))) ^ 2 ∂(R.terminalLaw f n x) =
      n / (a + n + 1) * Var[f; R.opinion n x] - R.futureLoss f n x := by
  have h := (R.terminalBounds ha hf hB n x).variance_identity
  rwa [R.integral_terminalLaw ha hf hB] at h



theorem fourth_moment_le (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ)
    (x : Fin n → E) :
    ∫⁻ z, ENNReal.ofReal ((√n * (z - ∫ y, f y ∂(R.opinion n x))) ^ 4) ∂(R.terminalLaw f n x) ≤
      ENNReal.ofReal (64 * B ^ 4) := by
  have h := (R.terminalBounds ha hf hB n x).fourth_moment
  rwa [R.integral_terminalLaw ha hf hB] at h

variable {P : Measure E} [IsProbabilityMeasure P]





theorem futureLoss_vanishes_iff (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hV : ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P]) :
    ConvergesInProbability P (R.futureLoss f) 0 ↔ VanishesInProbability P fun n x =>
      wassersteinTwo (centredErrorLaw (R.terminalLaw f) n x)
        (gaussianReal 0 Var[f; P].toNNReal) := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have h1 : ((Var[f; P].toNNReal : ℝ≥0) : ℝ) = Var[f; P] :=
    Real.coe_toNNReal _ (variance_nonneg f P)
  refine converges_loss_iff_vanishes_centred ha.le (R.terminalBounds ha hf hB) ?_ ?_
  · rw [h1]
    exact variance_le_sq_of_abs_le hf hB
  · rwa [h1]






theorem local_coverage_converse (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {D : Set ℝ} (hD : D ⊆ Ioo 0 1) (hdense : Ioo 0 1 ⊆ closure D) :
    List.TFAE [
      LocalCoverage P f (R.terminalLaw f) D ∧ VanishesInProbability P fun n x =>
        ENNReal.ofReal (reportedWidth (R.terminalLaw f n x) Var[f; P] n - 1),
      VanishesInProbability P fun n x => wassersteinTwo
        (empiricalErrorLaw (R.terminalLaw f) f n x) (gaussianReal 0 Var[f; P].toNNReal),
      VanishesInProbability P fun n x => wassersteinTwo
        (empiricalErrorLaw (R.terminalLaw f) f n x)
        (empiricalErrorLaw (bootstrapKernel hf) f n x)] := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  exact local_coverage_converse_tfae
    (fourth_moment_le_of_terminalBounds (R.terminalBounds ha hf hB)) hf hB hv hD hdense





theorem local_coverage_converse_ceiling (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {D : Set ℝ} (hD : D ⊆ Ioo 0 1) (hdense : Ioo 0 1 ⊆ closure D)
    (hceil : VanishesInProbability P fun n x =>
      ENNReal.ofReal (Var[f; R.opinion n x] - Var[f; P])) :
    (VanishesInProbability P fun n x =>
      ENNReal.ofReal (reportedWidth (R.terminalLaw f n x) Var[f; P] n - 1)) ∧
    List.TFAE [
      LocalCoverage P f (R.terminalLaw f) D,
      VanishesInProbability P fun n x => wassersteinTwo
        (empiricalErrorLaw (R.terminalLaw f) f n x) (gaussianReal 0 Var[f; P].toNNReal),
      VanishesInProbability P fun n x => wassersteinTwo
        (empiricalErrorLaw (R.terminalLaw f) f n x)
        (empiricalErrorLaw (bootstrapKernel hf) f n x),
      ConvergesInProbability P
          (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0 ∧
        ConvergesInProbability P (R.futureLoss f) 0 ∧
        ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P]] := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have hT := R.terminalBounds ha hf hB
  have h := local_coverage_ceiling_tfae (fourth_moment_le_of_terminalBounds hT) hf hB hv hD hdense
    (hasCovarianceLoss_of_terminalBounds ha.le hT) hceil
    fun hV => (R.futureLoss_vanishes_iff ha hf hB hV).1
  simpa only [R.integral_terminalLaw ha hf hB] using h




theorem uniform_local_coverage (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P])
    (hlim : VanishesInProbability P fun n x => wassersteinTwo
      (empiricalErrorLaw (R.terminalLaw f) f n x) (gaussianReal 0 Var[f; P].toNNReal))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (M : ℝ) :
    Tendsto (fun n => ⨆ h ∈ Icc (-M) M,
      ENNReal.ofReal |(coverageProb P f (R.terminalLaw f) n h α).toReal - (1 - α)|) atTop
      (𝓝 0) := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  exact tendsto_iSup_abs_coverageProb_sub hf hB hv hlim hα M

end HarmonicRule

end CovarianceLoss.GaussianInterval
