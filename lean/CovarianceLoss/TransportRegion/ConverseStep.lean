import CovarianceLoss.TransportRegion.BoundaryMonotone
import CovarianceLoss.TransportRegion.DirichletSupport
import CovarianceLoss.TransportRegion.FeatureCovarianceForm
import CovarianceLoss.TransportRegion.SupportCovariance
import CovarianceLoss.TransportRegion.WeakLimitPairs
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen



















open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in


theorem ae_norm_centeredTerminal_le (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ B) :
    ∀ᵐ ω ∂R.jointLaw ha n x, ‖centeredTerminal R ha Φ n x ω‖ ≤ 2 * B := by
  have hi : MemLp Φ 2 (R.opinion n x) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hle : (⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k) ≤
      (inferInstance : MeasurableSpace (CoupledPath (Fin n → E) E)) :=
    iSup_le fun k ↦ (observed (Fin n → E) E (ProbabilityMeasure E)).le k
  have hV (ω : CoupledPath (Fin n → E) E) :
      ‖∫ y, Φ y ∂initialMeasure (Fin n → E) E ω‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const
      (μ := initialMeasure (Fin n → E) E ω) (ae_of_all _ hb)
    simpa using h
  have hm : ‖∫ y, Φ y ∂R.opinion n x‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := R.opinion n x) (ae_of_all _ hb)
    simpa using h
  have hint := ((initial_mean R ha n x hi).1.integrable (by norm_num)).norm
  have h1 := norm_condExp_le (μ := R.jointLaw ha n x)
    (m := ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k)
    (fun ω ↦ ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω)
  have h2 := condExp_mono (μ := R.jointLaw ha n x)
    (m := ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k) hint (integrable_const B)
    (ae_of_all _ hV)
  rw [condExp_const hle] at h2
  filter_upwards [h1, h2] with ω hω1 hω2
  unfold centeredTerminal
  calc ‖(R.jointLaw ha n x)[fun ω ↦ ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω |
        ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k] ω - ∫ y, Φ y ∂R.opinion n x‖
      ≤ ‖(R.jointLaw ha n x)[fun ω ↦ ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω |
        ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k] ω‖ +
        ‖∫ y, Φ y ∂R.opinion n x‖ := norm_sub_le _ _
    _ ≤ B + B := add_le_add (hω1.trans hω2) hm
    _ = 2 * B := by ring

omit [StandardBorelSpace E] [Nonempty E] in


theorem centeredInitial_eq_integral_map (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ B) (ω : CoupledPath (Fin n → E) E) :
    centeredInitial R Φ n x ω = ∫ y, y ∂((initialMeasure (Fin n → E) E ω).map
      fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x) := by
  have hint : Integrable Φ (initialMeasure (Fin n → E) E ω) :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hΦ₀ : Measurable fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x :=
    (hΦ.sub stronglyMeasurable_const).measurable
  have h1 : ∫ y, y ∂((initialMeasure (Fin n → E) E ω).map
      fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x) =
      ∫ y, (Φ y - ∫ z, Φ z ∂R.opinion n x) ∂initialMeasure (Fin n → E) E ω :=
    integral_map hΦ₀.aemeasurable (f := fun y : H ↦ y) aestronglyMeasurable_id
  rw [h1, integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  rfl






theorem comp_featureCovariance_eq_zero_of_realizations (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) {Γ₀ : Set (H × H)}
    (hΓ₀ : MonotonePairs Γ₀)
    (hsupp : ((R.jointLaw ha n x).map fun ω ↦
      (centeredInitial R Φ n x ω, centeredTerminal R ha Φ n x ω)).support ⊆ Γ₀)
    {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : (ν.map fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x).support ⊆
      ((R.opinion n x).map fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x).support)
    (hreal : ∀ w : ℝ, 0 < w → w < 1 → ∀ c ∈ closure (convexHull ℝ
        ((R.opinion n x).map fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x).support),
      ∃ (ws : ℕ → ℝ) (cs us : ℕ → H), Tendsto ws atTop (𝓝 w) ∧ Tendsto cs atTop (𝓝 c) ∧
        (∀ k, ‖us k‖ ≤ 2 * B) ∧ ∀ k,
          ∀ y ∈ (ν.map fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x).support,
            (ws k • cs k + (1 - ws k) • y, us k) ∈ Γ₀) :
    featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
      featureCovariance ν Φ = 0 := by
  have hi : MemLp Φ 2 (R.opinion n x) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hΦ₀ : StronglyMeasurable fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x :=
    hΦ.sub stronglyMeasurable_const
  have hm : ‖∫ y, Φ y ∂R.opinion n x‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := R.opinion n x) (ae_of_all _ hb)
    simpa using h
  have hb₀ : ∀ y, ‖Φ y - ∫ z, Φ z ∂R.opinion n x‖ ≤ 2 * B := fun y ↦
    (norm_sub_le _ _).trans (by linarith [hb y])
  have hU := ae_norm_centeredTerminal_le R ha n x hΦ hb
  have hS := ae_support_initial R ha n x hΦ₀.measurable
  have hVU : ∀ᵐ ω ∂R.jointLaw ha n x,
      (centeredInitial R Φ n x ω, centeredTerminal R ha Φ n x ω) ∈ Γ₀ := by
    have hmeas : AEMeasurable (fun ω ↦
        (centeredInitial R Φ n x ω, centeredTerminal R ha Φ n x ω)) (R.jointLaw ha n x) :=
      (memLp_centeredInitial R ha n x hi).aestronglyMeasurable.aemeasurable.prodMk
        (memLp_centeredTerminal R ha n x hi).aestronglyMeasurable.aemeasurable
    filter_upwards [ae_of_ae_map hmeas Measure.support_mem_ae] with ω hω
    exact hsupp hω
  have hAd : ∀ y₀ ∈ (ν.map fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x).support,
      ∀ y₁ ∈ (ν.map fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x).support,
      featureCovariance (R.jointLaw ha n x) (centeredTerminal R ha Φ n x) (y₁ - y₀) = 0 := by
    intro y₀ hy₀ y₁ hy₁
    obtain ⟨p, hp⟩ := hΓ₀.exists_inner_eq_of_realizations
      (convex_convexHull ℝ _).closure isClosed_closure
      (fun y hy ↦ subset_closure (subset_convexHull ℝ _ (hν hy))) hy₀ hy₁ hreal
    refine featureCovariance_apply_eq_zero_of_ae_const
      (memLp_centeredTerminal R ha n x hi) (p := p) ?_
    filter_upwards [hU, hS, hVU] with ω hω1 hω2 hω3
    have hprob : IsProbabilityMeasure ((initialMeasure (Fin n → E) E ω).map
        fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x) :=
      (Measure.isProbabilityMeasure_map_iff hΦ₀.measurable.aemeasurable).2 inferInstance
    have hint : Integrable id ((initialMeasure (Fin n → E) E ω).map
        fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x) :=
      (integrable_map_measure aestronglyMeasurable_id hΦ₀.measurable.aemeasurable).2
        (Integrable.of_bound hΦ₀.aestronglyMeasurable (2 * B) (ae_of_all _ hb₀))
    have hconc : ∀ᵐ y ∂(initialMeasure (Fin n → E) E ω).map
        (fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x),
        y ∈ closure (convexHull ℝ
          ((R.opinion n x).map fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x).support) := by
      filter_upwards [Measure.support_mem_ae] with y hy
      rw [hω2] at hy
      exact subset_closure (subset_convexHull ℝ _ hy)
    have hV : (∫ y, y ∂((initialMeasure (Fin n → E) E ω).map
        fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x), centeredTerminal R ha Φ n x ω) ∈ Γ₀ := by
      rwa [← centeredInitial_eq_integral_map R n x hΦ hb ω]
    exact hp _ hint hconc (by rw [hω2]; exact hν hy₀) (by rw [hω2]; exact hν hy₁) _ hV hω1
  have hA : featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) =
      featureCovariance (R.jointLaw ha n x) (centeredTerminal R ha Φ n x) := by
    rw [← terminal_covariance R ha n x hΦ hi,
      covarianceOperator_map_eq_featureCovariance (memLp_centeredTerminal R ha n x hi)
        (integral_centeredTerminal R ha n x hi)]
  have hcov : featureCovariance ν (fun y ↦ Φ y - ∫ z, Φ z ∂R.opinion n x) =
      featureCovariance ν Φ := featureCovariance_sub_const hΦ.aestronglyMeasurable.aemeasurable _
  rw [hA, ← hcov]
  exact comp_featureCovariance_eq_zero_of_support
    (MemLp.of_bound hΦ₀.aestronglyMeasurable (2 * B) (ae_of_all _ hb₀)) _ hAd

end CovarianceLoss.TransportRegion
