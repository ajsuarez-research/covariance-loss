import CovarianceLoss.ModelClass.LongHorizon
import CovarianceLoss.PersistentCoverage.RefreshFamily
import CovarianceLoss.PersistentCoverage.TangentContrast
















namespace CovarianceLoss.ModelClass

open MeasureTheory ProbabilityTheory Filter Matrix ContinuousLinearMap
open CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open CovarianceLoss.SpectralCollapse CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit
open CovarianceLoss.PersistentCoverage CovarianceLoss.GaussianInterval.PersistentSmoother
open scoped ENNReal NNReal Topology InnerProduct RealInnerProductSpace

universe u

section Gaussian

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {f : E → ℝ} {B : ℝ} {P : Measure E}






theorem tendsto_horizon_coverage_of_gaussian_limits (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop atTop) {g v θ : ℝ} (hg : 0 < g)
    (hv : 0 < v)
    (hW : VanishesInProbability P fun n x => wassersteinTwo
      (centredErrorLaw (R.terminalLaw f) n x) (gaussianReal 0 g.toNNReal))
    (hsamp : ∀ s t : ℝ, Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | √n * (∫ y, f y ∂(R.opinion n (samplePrefix n ω)) - θ) ∈ Set.Icc s t}) atTop
        (𝓝 (gaussianReal 0 v.toNNReal (Set.Icc s t)))) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
      {ω | θ ∈ equalTailed (horizonLaw R f n (k n) (samplePrefix n ω)) α}) atTop
      (𝓝 (limitCoverage α (g / v))) := by
  have hκ : ∀ n, IsMarkovKernel (horizonLaw R f n (k n)) := fun n =>
    isMarkovKernel_horizonLaw R hf n _
  have hp (n : ℕ) (ω : ℕ → E) :
      IsProbabilityMeasure (horizonLaw R f n (k n) (samplePrefix n ω)) :=
    (hκ n).isProbabilityMeasure _
  have h0 : VanishesInProbability P fun n x => wassersteinTwo
      ((R.terminalLaw f n x).map fun y => √n * (y - ∫ y, f y ∂(R.opinion n x)))
      (gaussianReal 0 g.toNNReal) := by
    intro ε hε
    refine (hW ε hε).congr fun n => ?_
    simp only [centredErrorLaw, R.integral_terminalLaw ha hf hB]
  have h1 := vanishes_horizonLaw R ha hf hB hk h0
  have h2 := tendsto_equalTailed_of_gaussian_limits
    (μ := fun _ : ℕ => Measure.infinitePi fun _ : ℕ => P)
    (ν := fun n ω => horizonLaw R f n (k n) (samplePrefix n ω))
    (c := fun n ω => ∫ y, f y ∂(R.opinion n (samplePrefix n ω))) (θ := fun _ _ => θ) hg hv
    h1 hsamp hα
  have h3 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h2
  rwa [ENNReal.toReal_ofReal (limitCoverage_pos hα (div_pos hg hv)).le] at h3

end Gaussian

section Persistent

variable {E : Type u} [Fintype E] [DecidableEq E]

 
theorem contrastVec_ne_zero {f : E → ℝ} (hf : ∃ i j, f i ≠ f j) : contrastVec f ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hf
  intro h0
  have hv : EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) ∈ tangentSpace E := by
    rw [mem_tangentSpace]
    simp
  have h1 := inner_contrastVec f ⟨_, hv⟩
  rw [h0, inner_zero_left] at h1
  apply hij
  simp only [PiLp.sub_apply, PiLp.single_apply, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  linarith

variable [Nontrivial E] (S : PersistentSmoother E) {p : openSimplex E} [MeasurableSpace E]
  [MeasurableSingletonClass E] {a : ℝ} (ha : 0 < a) (q₀ : openSimplex E)
  (hcont : ContinuousAt S.kernel p)
  (hA : ∀ z : ℂ, IsTangentEigenvalue (S.kernel p) z → 1 / 2 < z.re)
  (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
    Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
  {V : tangentSpace E →L[ℝ] tangentSpace E}
  (hV : (gainOp S p - (2 : ℝ)⁻¹ • 1) * V + V * ((gainOp S p)† - (2 : ℝ)⁻¹ • 1) =
    continuationOp S p)

include hcont hA hq hV






theorem persistent_horizon_coverage {f : E → ℝ} (hf : ∃ i j, f i ≠ f j) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop atTop) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | ∑ x, f x * (p : EuclideanSpace ℝ E) x ∈ equalTailed
        (horizonLaw (S.rule ha q₀) f n (k n) (samplePrefix n ω)) α}) atTop
      (𝓝 (limitCoverage α (contrastVariance (continuationOp S p) f / contrastVariance V f))) ∧
    limitCoverage α (contrastVariance (continuationOp S p) f / contrastVariance V f) ≤ 1 - α ∧
    (limitCoverage α (contrastVariance (continuationOp S p) f / contrastVariance V f) = 1 - α ↔
      S.kernel p *ᵥ f = f) := by
  obtain ⟨B, hB⟩ := exists_abs_le f
  have hfm : Measurable f := measurable_of_countable f
  have hne := contrastVec_ne_zero hf
  have hG : 0 < contrastVariance (continuationOp S p) f := inner_continuationOp_pos S p hA hne
  have hV0 : 0 < contrastVariance V f := inner_solution_pos S p hA hV hne
  have h1 : contrastVar S p f = contrastVariance (continuationOp S p) f := by
    obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
    rw [contrastVar_eq_tangent S hP, ← contrastVariance_coordOp hU hP,
      coordOp_continuation S p hU hP]
  have hpost : VanishesInProbability (vecLaw (p : EuclideanSpace ℝ E)) fun n x =>
      wassersteinTwo (centredErrorLaw ((S.rule ha q₀).terminalLaw f) n x)
        (gaussianReal 0 (contrastVariance (continuationOp S p) f).toNNReal) := by
    refine vanishesInProbability_of_ae_prefix (fun n => measurable_of_countable _) ?_
    filter_upwards [hq] with ω hω
    rw [← h1]
    exact tendsto_wassersteinTwo_contrast S ha q₀ hcont f hω
  have hsamp (s t : ℝ) : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ =>
      vecLaw (p : EuclideanSpace ℝ E)) {ω | √n * (∫ y, f y ∂((S.rule ha q₀).opinion n
        (samplePrefix n ω)) - ∑ x, f x * (p : EuclideanSpace ℝ E) x) ∈ Set.Icc s t}) atTop
      (𝓝 (gaussianReal 0 (contrastVariance V f).toNNReal (Set.Icc s t))) := by
    refine (tendsto_measure_Icc_of_gaussian hV0
      (contrast_limits_tangent S ha q₀ hcont hA hq hV f).1 s t).congr fun n => ?_
    congr 1
    ext ω
    have h2 : ∫ y, f y ∂((S.rule ha q₀).opinion n (samplePrefix n ω)) =
        ∑ x, f x * (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) x :=
      integral_vecLaw _ f
    simp only [Set.mem_ofPred_eq, h2, mul_sub, Finset.sum_sub_distrib]
  have h3 := scalar_coverage_tangent S ha q₀ hcont hA hq hV hf hα
  exact ⟨tendsto_horizon_coverage_of_gaussian_limits (S.rule ha q₀) ha hfm hB hk hG hV0 hpost hsamp
    hα, h3.2.2.1, h3.2.2.2.1⟩

end Persistent

section Refresh

variable {E : Type u} [Fintype E] [DecidableEq E]

 
theorem eq_of_isTangentEigenvalue_refreshMatrix {c : ℝ} {p : EuclideanSpace ℝ E} {z : ℂ}
    (h : IsTangentEigenvalue (refreshMatrix c p) z) : z = c := by
  obtain ⟨v, hv0, hv, hz⟩ := h
  rw [transpose_refreshMatrix_mulVec c p hv] at hz
  by_contra hne
  refine hv0 (funext fun i => ?_)
  have h1 := congrFun hz i
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have h2 : (z - c) * v i = 0 := by rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)

variable [Nontrivial E] [MeasurableSpace E] [MeasurableSingletonClass E] {a c : ℝ}




theorem refresh_horizon_coverage (h0 : 0 ≤ c) (h1 : c ≤ 1) (ha : 0 < a) (hc : 1 / 2 < c)
    (q₀ p : openSimplex E) {f : E → ℝ} (hf : ∃ i j, f i ≠ f j) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ => ((n : ℝ) + k n) / n) atTop atTop) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | ∑ x, f x * (p : EuclideanSpace ℝ E) x ∈ equalTailed
        (horizonLaw ((refresh c h0 h1).rule ha q₀) f n (k n) (samplePrefix n ω)) α}) atTop
      (𝓝 (limitCoverage α (2 * c - 1))) ∧
    (limitCoverage α (2 * c - 1) < 1 - α ↔ c < 1) := by
  refine ⟨?_, (refresh_coverage_lt_iff h1 hc hα).2⟩
  have hc2 : 0 < 2 * c - 1 := by linarith
  obtain ⟨-, h2, h3⟩ := refresh_covariances_tangent h0 h1 hc p
    ((c ^ 2 / (2 * c - 1)) • multinomialOp p)
  have hM : 0 < contrastVariance (multinomialOp p) f :=
    inner_multinomialOp_pos p (contrastVec_ne_zero hf)
  have hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => ((refresh c h0 h1).state ha q₀ n (samplePrefix n ω) :
        EuclideanSpace ℝ E)) atTop (𝓝 p) := by
    filter_upwards [ae_tendsto_refresh h0 h1 ha (by linarith) q₀ p] with ω hω
    exact (continuous_subtypeVal.tendsto _).comp hω
  have h4 := (persistent_horizon_coverage (refresh c h0 h1) ha q₀
    (continuous_refreshMatrix c).continuousAt
    (fun z hz => by
      rw [eq_of_isTangentEigenvalue_refreshMatrix hz, Complex.ofReal_re]
      exact hc) hq (h3.2 rfl) hf hk hα).1
  have h5 : contrastVariance (continuationOp (refresh c h0 h1) p) f /
      contrastVariance ((c ^ 2 / (2 * c - 1)) • multinomialOp p) f = 2 * c - 1 := by
    rw [h2]
    have h6 (r : ℝ) : contrastVariance (r • multinomialOp p) f =
        r * contrastVariance (multinomialOp p) f := by
      rw [contrastVariance, contrastVariance, _root_.smul_apply, real_inner_smul_right]
    have hc0 : c ≠ 0 := by linarith
    rw [h6, h6]
    field_simp
  rwa [h5] at h4

end Refresh

end CovarianceLoss.ModelClass
