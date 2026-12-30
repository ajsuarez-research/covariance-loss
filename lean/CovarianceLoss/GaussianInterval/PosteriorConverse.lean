import CovarianceLoss.GaussianInterval.BaselineBootstrap
import CovarianceLoss.GaussianInterval.EmpiricalCoverage
import CovarianceLoss.GaussianInterval.HarmonicCoverage
import Mathlib.Topology.EMetricSpace.Weak










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology

universe u



noncomputable def dirichletErrorLaw {E : Type*} (f : E → ℝ) (n : ℕ) (x : Fin n → E) : Measure ℝ :=
  (gammaNormalizedLaw fun _ : Fin n => 1).map fun w => √n * (∑ j, w j * f (x j) - empMean f n x)

theorem dirichletErrorLaw_eq {E : Type*} [MeasurableSpace E] {f : E → ℝ} (hf : Measurable f)
    (n : ℕ) (x : Fin n → E) :
    dirichletErrorLaw f n x = empiricalErrorLaw (bootstrapKernel hf) f n x := by
  have hg : Measurable (gammaNormalized : (Fin n → ℝ) → Fin n → ℝ) := measurable_gammaNormalized
  have hw : Measurable fun w : Fin n → ℝ => √n * (∑ j, w j * f (x j) - empMean f n x) :=
    ((Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).mul_const _).sub_const
      _).const_mul _
  have hb : Measurable (bootstrapMean f x) :=
    (measurable_bootstrapMean hf n).comp measurable_prodMk_left
  have hs : Measurable fun y : ℝ => √n * (y - empMean f n x) := by fun_prop
  rw [dirichletErrorLaw, ← map_gammaNormalized_unitExponentials, Measure.map_map hw hg,
    empiricalErrorLaw, bootstrapKernel_apply, Measure.map_map hs hb]
  congr 1
  funext e
  simp only [Function.comp_apply, bootstrapMean, gammaNormalized, gammaTotal]
  rw [Finset.sum_div]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by ring

 
theorem vanishesInProbability_ofReal_sub_iff {E : Type*} [MeasurableSpace E] {P : Measure E}
    {X : ∀ n, (Fin n → E) → ℝ} {c : ℝ} :
    (VanishesInProbability P fun n x => ENNReal.ofReal (X n x - c)) ↔
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun n ω => max (X n (samplePrefix n ω) - c) 0) atTop 0 := by
  simp only [VanishesInProbability, TendstoInMeasure, Pi.zero_apply, edist_zero_right,
    Real.eNorm_eq_ofReal (le_max_right _ (0 : ℝ)), ENNReal.ofReal_max, ENNReal.ofReal_zero,
    max_eq_left zero_le]

theorem vanishesInProbability_iff_tendstoInMeasure {E : Type*} [MeasurableSpace E] {P : Measure E}
    {X : ∀ n, (Fin n → E) → ℝ≥0∞} :
    VanishesInProbability P X ↔ TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun n ω => X n (samplePrefix n ω)) atTop 0 := by
  simp only [VanishesInProbability, TendstoInMeasure, Pi.zero_apply, ENNReal.edist_zero_right]

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  [TopologicalSpace E] [PolishSpace E] [BorelSpace E] {a : ℝ} (R : HarmonicRule E a)



noncomputable def posteriorLaw (f : E → ℝ) (n : ℕ) (x : Fin n → E) : Measure ℝ :=
  (R.occupationPosterior n x).map fun m : ProbabilityMeasure E => ∫ y, f y ∂(m : Measure E)

 
noncomputable def posteriorErrorLaw (f : E → ℝ) (n : ℕ) (x : Fin n → E) : Measure ℝ :=
  (R.occupationPosterior n x).map fun m : ProbabilityMeasure E =>
    √n * (∫ y, f y ∂(m : Measure E) - empMean f n x)



noncomputable def credibleInterval (f : E → ℝ) (n : ℕ) (x : Fin n → E) (α : ℝ) : Set ℝ :=
  Icc (lawQuantile (R.posteriorLaw f n x) (α / 2)) (lawQuantile (R.posteriorLaw f n x) (1 - α / 2))



noncomputable def squaredHalfWidth (P : Measure E) (f : E → ℝ) (n : ℕ) (x : Fin n → E) : ℝ :=
  n / (4 * Var[f; P]) * ∫ u in (0 : ℝ)..1, (lawQuantile (R.posteriorLaw f n x) ((1 + u) / 2) -
    lawQuantile (R.posteriorLaw f n x) ((1 - u) / 2)) ^ 2

variable {f : E → ℝ} {B : ℝ}

theorem posteriorLaw_eq (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ)
    (x : Fin n → E) : R.posteriorLaw f n x = R.terminalLaw f n x :=
  (R.terminalLaw_eq_map ha hf hB n x).symm

theorem posteriorErrorLaw_eq (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ)
    (x : Fin n → E) :
    R.posteriorErrorLaw f n x = empiricalErrorLaw (R.terminalLaw f) f n x := by
  have hF : Measurable fun m : ProbabilityMeasure E => ∫ y, f y ∂(m : Measure E) :=
    (hf.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable
  have hs : Measurable fun y : ℝ => √n * (y - empMean f n x) := by fun_prop
  rw [empiricalErrorLaw, R.terminalLaw_eq_map ha hf hB, Measure.map_map hs hF]
  rfl

theorem credibleInterval_eq (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ)
    (x : Fin n → E) (α : ℝ) :
    R.credibleInterval f n x α = equalTailed (R.terminalLaw f n x) α := by
  rw [credibleInterval, R.posteriorLaw_eq ha hf hB, equalTailed]

theorem squaredHalfWidth_eq (P : Measure E) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (n : ℕ) (x : Fin n → E) :
    R.squaredHalfWidth P f n x = reportedWidth (R.terminalLaw f n x) Var[f; P] n := by
  rw [squaredHalfWidth, R.posteriorLaw_eq ha hf hB, reportedWidth]




theorem squaredHalfWidth_le {P : Measure E} (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    R.squaredHalfWidth P f n x ≤ (∫ m : ProbabilityMeasure E, (√n * (∫ y, f y ∂(m : Measure E) -
        ∫ y, f y ∂(R.opinion n x))) ^ 2 ∂(R.occupationPosterior n x)) / Var[f; P] ∧
      ∫ m : ProbabilityMeasure E, (√n * (∫ y, f y ∂(m : Measure E) -
          ∫ y, f y ∂(R.opinion n x))) ^ 2 ∂(R.occupationPosterior n x) =
        n / (a + n + 1) * Var[f; R.opinion n x] - R.futureLoss f n x := by
  have hF : Measurable fun m : ProbabilityMeasure E => ∫ y, f y ∂(m : Measure E) :=
    (hf.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable
  have h1 : ∫ m : ProbabilityMeasure E, (√n * (∫ y, f y ∂(m : Measure E) -
      ∫ y, f y ∂(R.opinion n x))) ^ 2 ∂(R.occupationPosterior n x) =
        n / (a + n + 1) * Var[f; R.opinion n x] - R.futureLoss f n x := by
    rw [← R.covariance_loss_identity ha hf hB n x, R.terminalLaw_eq_map ha hf hB,
      integral_map hF.aemeasurable]
    exact (by fun_prop : Measurable fun z : ℝ =>
      (√n * (z - ∫ y, f y ∂(R.opinion n x))) ^ 2).aestronglyMeasurable
  refine ⟨?_, h1⟩
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have hT := R.terminalBounds ha hf hB
  rw [h1, R.squaredHalfWidth_eq P ha hf hB, sub_div, mul_div_assoc]
  exact (hasCovarianceLoss_of_terminalBounds ha.le hT).reportedWidth_le
    (fourth_moment_le_of_terminalBounds hT) hv hn x

variable {P : Measure E} [IsProbabilityMeasure P]










theorem posterior_coverage_converse (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {D : Set ℝ} (hD : D ⊆ Ioo 0 1) (hdense : Ioo 0 1 ⊆ closure D) :
    List.TFAE [
      (∀ h : ℝ, ∀ α ∈ D, ENNReal.ofReal (1 - α) ≤ liminf (fun n =>
        (Measure.pi fun _ : Fin n => localTilt P (score P f) n h)
          {x | ∫ y, f y ∂(localTilt P (score P f) n h) ∈ R.credibleInterval f n x α}) atTop) ∧
        TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
          (fun n ω => max (R.squaredHalfWidth P f n (samplePrefix n ω) - 1) 0) atTop 0,
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun n ω => wassersteinTwo
        (R.posteriorErrorLaw f n (samplePrefix n ω)) (gaussianReal 0 Var[f; P].toNNReal)) atTop 0,
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun n ω => wassersteinTwo
        (R.posteriorErrorLaw f n (samplePrefix n ω))
        (dirichletErrorLaw f n (samplePrefix n ω))) atTop 0] := by
  have h := R.local_coverage_converse ha hf hB hv hD hdense (P := P)
  rw [vanishesInProbability_ofReal_sub_iff, vanishesInProbability_iff_tendstoInMeasure,
    vanishesInProbability_iff_tendstoInMeasure] at h
  simp only [R.credibleInterval_eq ha hf hB, R.squaredHalfWidth_eq P ha hf hB,
    R.posteriorErrorLaw_eq ha hf hB, dirichletErrorLaw_eq hf]
  exact h






theorem posterior_coverage_converse_ceiling (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) {D : Set ℝ} (hD : D ⊆ Ioo 0 1)
    (hdense : Ioo 0 1 ⊆ closure D)
    (hceil : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun n ω => max (Var[f; R.opinion n (samplePrefix n ω)] - Var[f; P]) 0) atTop 0) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun n ω => max (R.squaredHalfWidth P f n (samplePrefix n ω) - 1) 0) atTop 0 ∧
    List.TFAE [
      ∀ h : ℝ, ∀ α ∈ D, ENNReal.ofReal (1 - α) ≤ liminf (fun n =>
        (Measure.pi fun _ : Fin n => localTilt P (score P f) n h)
          {x | ∫ y, f y ∂(localTilt P (score P f) n h) ∈ R.credibleInterval f n x α}) atTop,
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun n ω => wassersteinTwo
        (R.posteriorErrorLaw f n (samplePrefix n ω)) (gaussianReal 0 Var[f; P].toNNReal)) atTop 0,
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun n ω => wassersteinTwo
        (R.posteriorErrorLaw f n (samplePrefix n ω))
        (dirichletErrorLaw f n (samplePrefix n ω))) atTop 0,
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω =>
          √n * (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) -
            empMean f n (samplePrefix n ω))) atTop (fun _ => 0) ∧
        TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
          (fun n ω => R.futureLoss f n (samplePrefix n ω)) atTop (fun _ => 0) ∧
        TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
          (fun n ω => Var[f; R.opinion n (samplePrefix n ω)]) atTop fun _ => Var[f; P]] := by
  have h := R.local_coverage_converse_ceiling ha hf hB hv hD hdense
    (vanishesInProbability_ofReal_sub_iff.2 hceil)
  rw [vanishesInProbability_ofReal_sub_iff, vanishesInProbability_iff_tendstoInMeasure,
    vanishesInProbability_iff_tendstoInMeasure, convergesInProbability_iff,
    convergesInProbability_iff, convergesInProbability_iff] at h
  simp only [R.credibleInterval_eq ha hf hB, R.squaredHalfWidth_eq P ha hf hB,
    R.posteriorErrorLaw_eq ha hf hB, dirichletErrorLaw_eq hf]
  exact h



theorem posterior_uniform_coverage (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P])
    (hlim : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun n ω => wassersteinTwo
      (R.posteriorErrorLaw f n (samplePrefix n ω)) (gaussianReal 0 Var[f; P].toNNReal)) atTop 0)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (M : ℝ) :
    Tendsto (fun n => ⨆ h ∈ Icc (-M) M, ENNReal.ofReal
      |(Measure.pi fun _ : Fin n => localTilt P (score P f) n h).real
        {x | ∫ y, f y ∂(localTilt P (score P f) n h) ∈ R.credibleInterval f n x α} - (1 - α)|)
      atTop (𝓝 0) := by
  simp only [R.posteriorErrorLaw_eq ha hf hB] at hlim
  simp only [R.credibleInterval_eq ha hf hB]
  exact R.uniform_local_coverage hf hB hv
    (vanishesInProbability_iff_tendstoInMeasure.2 hlim) hα M

end HarmonicRule

end CovarianceLoss.GaussianInterval
