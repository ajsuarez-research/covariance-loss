import CovarianceLoss.HarmonicCost
import CovarianceLoss.HarmonicFeatureLoss
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : E → H}

noncomputable def terminalFeature (Φ : E → H) (n : ℕ) (x : Fin n → E) (y : ℕ → E) :=
  limUnder atTop (fun k ↦ ∫ z, Φ z ∂R.future n k (withStart x k y))

theorem stronglyMeasurable_terminalFeature (hΦ : StronglyMeasurable Φ) (n : ℕ) (x : Fin n → E) :
    StronglyMeasurable (R.terminalFeature Φ n x) := by
  apply StronglyMeasurable.limUnder
  intro k
  exact (hΦ.integral_kernel (κ := R.future n k)).comp_measurable (measurable_withStart x k)

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

variable [StandardBorelSpace E] [Nonempty E] (ha : 0 < a)

omit [CompleteSpace H] in
theorem featureLoss_eq_joint (hΦ : StronglyMeasurable Φ) (n : ℕ) (x : Fin n → E) :
    let μ := R.jointLaw ha n x
    let Q := forecasts n (R.future n)
    let D := fun j ω ↦ kernelLoss (Q j ω) (R.pathSmoothing n j ω) Φ
    R.featureLoss Φ n x = n * ∑' k : ℕ, (∫ ω, D (n + k) ω ∂μ) /
      ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2)) := by
  intro μ Q D
  unfold featureLoss pathLoss
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp only [Nat.cast_add, ← add_assoc]
  congr 1
  have hm := R.stronglyMeasurable_stepDeficit hΦ n k
  have hz : μ.map (history k) = (continuation (R.future n) x).map (withStart x k) :=
    history_marginal (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
  rw [← integral_map (measurable_withStart x k).aemeasurable hm.aestronglyMeasurable, ← hz,
    integral_map (measurable_history k).aemeasurable hm.aestronglyMeasurable]
  simp only [D, Q, forecasts_apply, pathSmoothing_apply, stepDeficit]

theorem history_eq_withStart (n : ℕ) (x : Fin n → E) :
    ∀ᵐ ω ∂R.jointLaw ha n x, ∀ k, history k ω = withStart x k (observations ω) := by
  filter_upwards [fixed_start (R.coupledStep ha n) (R.latentKernel ha n 0) x] with ω hω k
  have h : (ω 0).1 = x := congrArg Prod.fst hω
  exact Prod.ext h rfl

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem terminalFeature_eq_joint (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let M := initialMeasure (Fin n → E) E
    let V := fun ω ↦ ∫ y, Φ y ∂M ω
    (R.terminalFeature Φ n x ∘ observations) =ᵐ[μ] μ[V | ⨆ k, ℱ k] := by
  intro μ ℱ M V
  have ht := (R.jointLaw_hilbert ha n x hΦ hi).2.1
  filter_upwards [R.history_eq_withStart ha n x, ht] with ω hω h
  simp only [forecasts_apply, hω] at h
  exact h.limUnder_eq

theorem terminalFeature_map (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
    {F : H → H} (hF : Measurable F) :
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let M := initialMeasure (Fin n → E) E
    let V := fun ω ↦ ∫ y, Φ y ∂M ω
    (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x) =
      μ.map (F ∘ μ[V | ⨆ k, ℱ k]) := by
  intro μ ℱ M V
  rw [← R.jointLaw_observations ha n x, Measure.map_map
    (hF.comp (R.stronglyMeasurable_terminalFeature hΦ n x).measurable) measurable_observations]
  exact Measure.map_congr ((R.terminalFeature_eq_joint ha n x hΦ hi).fun_comp F)

omit [CompleteSpace H] [SecondCountableTopology H] in
theorem initialFeature_map (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) {F : H → H} (hF : Measurable F) :
    let μ := R.jointLaw ha n x
    let M := initialMeasure (Fin n → E) E
    let V := fun ω ↦ ∫ y, Φ y ∂M ω
    (stickLaw (a + n) (by positivity) (R.opinion n x)).map
      (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E)) =
      μ.map (F ∘ V) := by
  intro μ M V
  have he : μ.map (latent 0) = stickLaw (a + n) (by positivity) (R.opinion n x) := by
    refine (path_initial_latent (R.coupledStep ha n) (R.latentKernel ha n 0) x).trans ?_
    simp only [latentKernel, stickKernel_apply, Nat.cast_zero, add_zero, R.future_zero]
  have hm : Measurable (fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E)) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  rw [← he, Measure.map_map (hF.comp hm) (measurable_latent 0)]
  rfl

theorem observed_transport (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
    let σ := Real.sqrt (n / (a + n + 1) * featureVariance q Φ)
    let W := Real.sqrt (quadraticTransportSq L L').toReal
    quadraticTransportSq L L' ≠ ∞ ∧ W ^ 2 ≤ R.featureLoss Φ n x ∧
      R.featureLoss Φ n x ≤ 2 * σ * W - W ^ 2 := by
  intro q F L L' σ W
  have hF : Measurable F := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  obtain ⟨_, _, _, _, _, _, _, hfin, hlo, hhi, _⟩ := R.jointLaw_hilbert ha n x hΦ hi
  unfold W L L' q
  rw [R.terminalFeature_map ha n x hΦ hi hF, R.initialFeature_map ha n x hΦ hF,
    R.featureLoss_eq_joint ha hΦ n x]
  exact ⟨hfin, hlo, hhi⟩

end CovarianceLoss.GaussianInterval.HarmonicRule
