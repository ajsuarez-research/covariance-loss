import CovarianceLoss.SecondTransport
import CovarianceLoss.FeatureLawLimit
import CovarianceLoss.TraceVariance
import CovarianceLoss.GaussianInterval.CellLimits

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

theorem memLp_scaledFeatureLaw (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    MemLp id 2 (R.scaledFeatureLaw Φ n x : Measure H) := by
  let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
  let μ := R.jointLaw ha n x
  let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
  let M := initialMeasure (Fin n → E) E
  let V := fun ω ↦ ∫ y, Φ y ∂M ω
  have hF : Measurable F := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have hZ : Measurable (F ∘ μ[V | ⨆ k, ℱ k]) :=
    hF.comp (stronglyMeasurable_condExp.mono (iSup_le ℱ.le)).measurable
  have h₁ : (R.scaledFeatureLaw Φ n x : Measure H) = μ.map (F ∘ μ[V | ⨆ k, ℱ k]) :=
    R.terminalFeature_map ha n x hΦ hi hF
  have hβ := R.jointLaw_initial_beta ha n x
  have hm := mixture_of_rectangles (by positivity) (rectangles_of_beta (by positivity) hβ)
  have hiM : MemLp Φ 2 (M ∘ₘ μ) := by rw [hm]; exact hi
  have hv : MemLp V 2 μ := memLp_feature_mean hiM
  have hu : MemLp (μ[V | ⨆ k, ℱ k]) 2 μ := hv.condExp (by norm_num)
  rw [h₁, memLp_map_measure_iff stronglyMeasurable_id.aestronglyMeasurable hZ.aemeasurable]
  exact (hu.sub (memLp_const (∫ z, Φ z ∂R.opinion n x))).const_smul (Real.sqrt n)

theorem second_and_loss_of_weak (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    (hi : ∀ i, MemLp Φ 2 (R.opinion (n i) (x i))) {G : ProbabilityMeasure H}
    (hg : MemLp id 2 (G : Measure H))
    (hv : Tendsto (fun i ↦ featureVariance (R.opinion (n i) (x i)) Φ)
      atTop (𝓝 (∫ z, ‖z‖ ^ 2 ∂(G : Measure H))))
    (hw : Tendsto (fun i ↦ R.scaledFeatureLaw Φ (n i) (x i)) atTop (𝓝 G)) :
    let Z := fun i ↦ R.scaledFeatureLaw Φ (n i) (x i)
    Tendsto (fun i ↦ ∫ z, ‖z‖ ^ 2 ∂(Z i : Measure H)) atTop
      (𝓝 (∫ z, ‖z‖ ^ 2 ∂(G : Measure H))) ∧
    Tendsto (fun i ↦ R.featureLoss Φ (n i) (x i)) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ wassersteinTwo (Z i : Measure H) (G : Measure H)) atTop (𝓝 0) := by
  intro Z
  have hz (i : ℕ) : MemLp id 2 (Z i : Measure H) :=
    R.memLp_scaledFeatureLaw ha _ _ hΦ (hi i)
  have hs := ((tendsto_nat_div_add ha).comp hn).mul hv
  rw [one_mul] at hs
  have hu (i : ℕ) : (∫ z, ‖z‖ ^ 2 ∂(Z i : Measure H)) ≤
      (n i : ℝ) / (a + n i + 1) * featureVariance (R.opinion (n i) (x i)) Φ := by
    rw [(R.scaledFeature_second ha _ _ hΦ (hi i)).1]
    exact sub_le_self _ (le_trans (sq_nonneg _) (R.observed_transport ha _ _ hΦ (hi i)).2.1)
  have ht := tendsto_second_of_weak_upper hw hg hz hs hu
  refine ⟨ht, ?_, (tendsto_wassersteinTwo_iff_weak_second hg hz).2 ⟨hw, ht⟩⟩
  have h := hs.sub ht
  rw [sub_self] at h
  refine h.congr fun i ↦ ?_
  rw [(R.scaledFeature_second ha _ _ hΦ (hi i)).1, Function.comp_apply, sub_sub_cancel]

theorem second_and_loss_of_trace (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    (hi : ∀ i, MemLp Φ 2 (R.opinion (n i) (x i)))
    {p : Measure E} [IsProbabilityMeasure p] (hp : MemLp Φ 2 p)
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0))
    {G : ProbabilityMeasure H} (hg : MemLp id 2 (G : Measure H))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ)
    (hw : Tendsto (fun i ↦ R.scaledFeatureLaw Φ (n i) (x i)) atTop (𝓝 G)) :
    let Z := fun i ↦ R.scaledFeatureLaw Φ (n i) (x i)
    Tendsto (fun i ↦ ∫ z, ‖z‖ ^ 2 ∂(Z i : Measure H)) atTop (𝓝 (featureVariance p Φ)) ∧
    Tendsto (fun i ↦ R.featureLoss Φ (n i) (x i)) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ wassersteinTwo (Z i : Measure H) (G : Measure H)) atTop (𝓝 0) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  let : Countable w := countable_orthonormal b.orthonormal
  have h := featureCovariance_trace b hg
  rw [hG] at h
  have he := (featureCovariance_trace b hp).unique h
  rw [show featureVariance (G : Measure H) id = ∫ z, ‖z‖ ^ 2 ∂(G : Measure H) by
    simp [featureVariance, hc]] at he
  rw [he]
  exact R.second_and_loss_of_weak ha hΦ hn x hi hg
    (he ▸ (tendsto_featureVariance_of_trace hi hp ht).1) hw

end CovarianceLoss.GaussianInterval.HarmonicRule
