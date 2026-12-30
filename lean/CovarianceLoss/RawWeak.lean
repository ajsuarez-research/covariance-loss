import CovarianceLoss.RawMoments
import CovarianceLoss.ConditionalSecond

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

include ha in
theorem memLp_scaledHorizonLaw (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    MemLp id 2 (R.scaledHorizonLaw Φ n x k : Measure H) := by
  let μ := R.jointLaw ha n x
  let X := fun ω ↦ ∫ y, Φ y ∂forecasts n (R.future n) (n + k) ω
  let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
  have hZ : MemLp (F ∘ X) 2 μ :=
    ((R.jointLaw_horizon_moments ha n x hΦ hi k).1.sub (memLp_const _)).const_smul _
  rw [R.scaledHorizonLaw_map ha n x hΦ k]
  exact (memLp_map_measure_iff stronglyMeasurable_id.aestronglyMeasurable
    hZ.aestronglyMeasurable.aemeasurable).2 hZ

include ha in
theorem horizon_weak_imp_loss (hΦ : StronglyMeasurable Φ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    (hi : ∀ i, MemLp Φ 2 (R.opinion (n i) (x i)))
    {k : ℕ → ℕ} {r v : ℝ} (hr : 0 < r)
    (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    (hv : Tendsto (fun i ↦ featureVariance (R.opinion (n i) (x i)) Φ) atTop (𝓝 v))
    {G : ProbabilityMeasure H} (hg : MemLp id 2 (G : Measure H))
    (hs : (∫ z, ‖z‖ ^ 2 ∂(G : Measure H)) = (1 - r⁻¹) * v)
    (hw : Tendsto (fun i ↦ R.scaledHorizonLaw Φ (n i) (x i) (k i)) atTop (𝓝 G)) :
    Tendsto (fun i ↦ R.prefixLoss Φ (n i) (x i) (k i)) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ wassersteinTwo (R.scaledHorizonLaw Φ (n i) (x i) (k i) : Measure H)
      (G : Measure H)) atTop (𝓝 0) := by
  have hz (i : ℕ) := R.memLp_scaledHorizonLaw ha (n i) (x i) hΦ (hi i) (k i)
  obtain ⟨hc, ht⟩ := horizon_moment_factors ha hn hr hk
  have hb := ((((tendsto_nat_div_add ha).comp hn).sub ht).mul hv).div hc one_ne_zero
  rw [div_one, ← hs] at hb
  have he := tendsto_second_of_weak_upper hw hg hz hb (by
    intro i
    rw [Pi.div_apply, Function.comp_apply, le_div_iff₀ (by positivity), mul_comm,
      R.scaledHorizon_second ha (n i) (x i) hΦ (hi i) (k i)]
    exact sub_le_self _ ((R.prefixLoss_split ha (n i) (x i) hΦ (hi i)).2 (k i)).1)
  refine ⟨(R.horizon_second_limit_iff ha hΦ hn x hi hr hk hv).mp ?_,
    (tendsto_wassersteinTwo_iff_weak_second hg hz).mpr ⟨hw, he⟩⟩
  rw [← hs]
  exact he

end CovarianceLoss.GaussianInterval.HarmonicRule
