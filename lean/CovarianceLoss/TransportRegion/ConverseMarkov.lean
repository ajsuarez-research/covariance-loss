import CovarianceLoss.TransportRegion.ConverseStep
import CovarianceLoss.TransportRegion.PathSupport
import CovarianceLoss.TransportRegion.Reconstruction
import CovarianceLoss.TransportRegion.StepSum

































open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

universe u

section NextState

variable {G E : Type u} [MeasurableSpace G] [MeasurableSpace E]

 
def nextState (k : ℕ)
    (p : History G E k × ProbabilityMeasure E × E × ProbabilityMeasure E) :
    History G E (k + 1) × ProbabilityMeasure E :=
  (append (p.1, p.2.2.1), p.2.2.2)

theorem measurable_nextState (k : ℕ) : Measurable
    (nextState k : History G E k × ProbabilityMeasure E × E × ProbabilityMeasure E → _) :=
  (measurable_append.comp (measurable_fst.prodMk measurable_snd.snd.fst)).prodMk
    measurable_snd.snd.snd

end NextState

section Support

 
theorem ae_mem_support_map {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure Ω}
    {f : Ω → X} (hf : AEMeasurable f μ) : ∀ᵐ ω ∂μ, f ω ∈ (μ.map f).support :=
  ae_of_ae_map hf (p := fun y ↦ y ∈ (μ.map f).support)
    (mem_ae_iff.2 Measure.measure_compl_support)

end Support

section Step

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

omit [CompleteSpace H] [SecondCountableTopology H] in
 
theorem measurable_centeredTerminal (n : ℕ) (x : Fin n → E) :
    Measurable (centeredTerminal R ha Φ n x) := by
  have hle : (⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k) ≤
      (inferInstance : MeasurableSpace (CoupledPath (Fin n → E) E)) :=
    iSup_le fun k ↦ (observed (Fin n → E) E (ProbabilityMeasure E)).le k
  exact (stronglyMeasurable_condExp.mono hle).measurable.sub_const _






theorem ae_ae_comp_featureCovariance_eq_zero (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) {Γ₀ : Set (H × H)}
    (hΓ₀ : MonotonePairs Γ₀)
    (hsupp : ((R.jointLaw ha n x).map fun ω ↦
      (centeredInitial R Φ n x ω, centeredTerminal R ha Φ n x ω)).support ⊆ Γ₀)
    (k : ℕ)
    (hsuppk : ((R.jointLaw ha n x).map fun ω : CoupledPath (Fin n → E) E ↦
      ((∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E)) - ∫ v, Φ v ∂R.opinion n x,
        centeredTerminal R ha Φ n x ω)).support ⊆ Γ₀)
    (η : Kernel (History (Fin n → E) E (k + 1) × ProbabilityMeasure E) H) [IsMarkovKernel η]
    (hη : HasCondDistrib (centeredTerminal R ha Φ n x)
      (fun ω ↦ (history k ω, latent k ω, draw k ω, latent (k + 1) ω))
      (η.comap (nextState k) (measurable_nextState k)) (R.jointLaw ha n x)) :
    ∀ᵐ z ∂(R.jointLaw ha n x).map (history k), ∀ᵐ X ∂R.future n k z,
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
        featureCovariance (R.futureSmoothing n k (z, X)) Φ = 0 := by
  have hs : 0 < a + n + k := by positivity
  have hΦ₀ : StronglyMeasurable fun y ↦ Φ y - ∫ v, Φ v ∂R.opinion n x :=
    hΦ.sub stronglyMeasurable_const
  have hm : ‖∫ y, Φ y ∂R.opinion n x‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := R.opinion n x) (ae_of_all _ hb)
    simpa using h
  have hb₀ : ∀ y, ‖Φ y - ∫ v, Φ v ∂R.opinion n x‖ ≤ 2 * B := fun y ↦
    (norm_sub_le _ _).trans (by linarith [hb y])
  have hΨint (p : ProbabilityMeasure E) :
      ∫ y, (Φ y - ∫ v, Φ v ∂R.opinion n x) ∂(p : Measure E) =
        (∫ y, Φ y ∂(p : Measure E)) - ∫ v, Φ v ∂R.opinion n x := by
    have hint : Integrable Φ (p : Measure E) :=
      (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb) :
        MemLp Φ 2 (p : Measure E)).integrable (by norm_num)
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  have hU := measurable_centeredTerminal R ha (Φ := Φ) n x
  have hV : Measurable fun ω : CoupledPath (Fin n → E) E ↦
      (∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E)) - ∫ v, Φ v ∂R.opinion n x :=
    ((measurable_featureMean hΦ).comp (measurable_latent k)).sub_const _
  obtain ⟨F, hF⟩ : ∃ F : Set (H × H), F = ((R.jointLaw ha n x).map
      fun ω : CoupledPath (Fin n → E) E ↦
        ((∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E)) - ∫ v, Φ v ∂R.opinion n x,
          centeredTerminal R ha Φ n x ω)).support ∩ {p | ‖p.2‖ ≤ 2 * B} := ⟨_, rfl⟩
  have hFc : IsClosed F := by
    rw [hF]
    exact Measure.isClosed_support.inter (isClosed_le continuous_snd.norm continuous_const)
  have hFΓ : F ⊆ Γ₀ := fun p hp ↦ hsuppk (hF ▸ hp).1
  have hFb : ∀ p ∈ F, ‖p.2‖ ≤ 2 * B := fun p hp ↦ (hF ▸ hp).2
  have h1 : ∀ᵐ (ω : CoupledPath (Fin n → E) E) ∂R.jointLaw ha n x,
      ((∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E)) - ∫ v, Φ v ∂R.opinion n x,
        centeredTerminal R ha Φ n x ω) ∈ F := by
    filter_upwards [ae_mem_support_map (hV.prodMk hU).aemeasurable,
      ae_norm_centeredTerminal_le R ha n x hΦ hb] with ω h1 h2
    rw [hF]
    exact ⟨h1, h2⟩
  have hT : Measurable fun ω : CoupledPath (Fin n → E) E ↦
      (history k ω, latent k ω, draw k ω, latent (k + 1) ω) :=
    (measurable_history k).prodMk ((measurable_latent k).prodMk
      ((measurable_draw k).prodMk (measurable_latent (k + 1))))
  have hN : MeasurableSet {p : (History (Fin n → E) E k × ProbabilityMeasure E × E ×
      ProbabilityMeasure E) × H |
      ((∫ y, Φ y ∂(p.1.2.1 : Measure E)) - ∫ v, Φ v ∂R.opinion n x, p.2) ∈ F} :=
    ((((measurable_featureMean hΦ).comp measurable_fst.snd.fst).sub_const _).prodMk
      measurable_snd) hFc.measurableSet
  have h2 : ∀ᵐ p ∂((R.jointLaw ha n x).map
      (fun ω ↦ (history k ω, latent k ω, draw k ω, latent (k + 1) ω)) ⊗ₘ
        η.comap (nextState k) (measurable_nextState k)),
      ((∫ y, Φ y ∂(p.1.2.1 : Measure E)) - ∫ v, Φ v ∂R.opinion n x, p.2) ∈ F := by
    rw [← hη.map_eq]
    exact (ae_map_iff (hT.prodMk hU).aemeasurable hN).2 h1
  have htri : HasCondDistrib (fun ω ↦ (latent k ω, draw k ω, latent (k + 1) ω)) (history k)
      (R.coupledStep ha n k) (R.jointLaw ha n x) :=
    path_triple (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
  have h3 := Measure.ae_ae_of_ae_compProd h2
  rw [htri.map_eq] at h3
  have h4 := Measure.ae_ae_of_ae_compProd h3
  have hSc : MeasurableSet
      ((R.opinion n x).map fun y ↦ Φ y - ∫ v, Φ v ∂R.opinion n x).supportᶜ :=
    Measure.isClosed_support.measurableSet.compl
  have h0 : R.opinion n x ((fun y ↦ Φ y - ∫ v, Φ v ∂R.opinion n x) ⁻¹'
      ((R.opinion n x).map fun y ↦ Φ y - ∫ v, Φ v ∂R.opinion n x).supportᶜ) = 0 := by
    rw [← Measure.map_apply hΦ₀.measurable hSc]
    exact Measure.measure_compl_support
  have hst : ∀ᵐ ω ∂R.jointLaw ha n x, history 0 ω = start x :=
    fixed_start (R.coupledStep ha n) (R.latentKernel ha n 0) x
  have hm1 : MeasurableSet {z : History (Fin n → E) E k | z.1 = x} :=
    measurable_fst (measurableSet_singleton x)
  have hz1 : ∀ᵐ z ∂(R.jointLaw ha n x).map (history k), z.1 = x := by
    refine (ae_map_iff (measurable_history k).aemeasurable hm1).2 ?_
    filter_upwards [hst] with ω hω
    have h : (ω 0).1 = x := congrArg Prod.fst hω
    exact h
  have hz2 : ∀ᵐ z ∂(R.jointLaw ha n x).map (history k),
      R.future n k z ((fun y ↦ Φ y - ∫ v, Φ v ∂R.opinion n x) ⁻¹'
        ((R.opinion n x).map fun y ↦ Φ y - ∫ v, Φ v ∂R.opinion n x).supportᶜ) = 0 :=
    (ae_map_iff (measurable_history k).aemeasurable
      ((R.future n k).measurable_coe (hΦ₀.measurable hSc) (measurableSet_singleton 0))).2
      (ae_future_null R ha n x k (hΦ₀.measurable hSc) h0)
  filter_upwards [h4, hz1, hz2] with z hz hzx hznull
  have hSz : ((R.future n k z).map fun y ↦ Φ y - ∫ v, Φ v ∂R.opinion n x).support =
      ((R.opinion n x).map fun y ↦ Φ y - ∫ v, Φ v ∂R.opinion n x).support := by
    have hmin := smul_opinion_le_future R ha n k z
    rw [hzx] at hmin
    have hpos : ENNReal.ofReal ((a + n) / (a + n + k)) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      positivity
    refine support_eq_of_smul_le hpos ?_ ?_
    · rw [← Measure.map_smul _ hΦ₀.measurable.aemeasurable]
      exact Measure.map_mono hmin hΦ₀.measurable
    · rw [Measure.map_apply hΦ₀.measurable hSc]
      exact hznull
  have hstep : R.coupledStep ha n k z =
      (draws (R.future n k) (R.futureSmoothing n k) (a + n + k) hs z).map drawTriple :=
    Kernel.map_apply _ measurable_drawTriple z
  rw [hstep] at hz
  have h5 := ae_of_ae_map measurable_drawTriple.aemeasurable hz
  have hmz : Measurable fun p : E × ProbabilityMeasure E ↦
      ((append (z, p.1), p.2) : History (Fin n → E) E (k + 1) × ProbabilityMeasure E) :=
    (measurable_append.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
  have hN₀ : MeasurableSet {p : ProbabilityMeasure E × H |
      ((∫ y, Φ y ∂(p.1 : Measure E)) - ∫ v, Φ v ∂R.opinion n x, p.2) ∈ F} :=
    ((((measurable_featureMean hΦ).comp measurable_fst).sub_const _).prodMk measurable_snd)
      hFc.measurableSet
  have h6 := ae_draws_section (R.future n k) (R.futureSmoothing n k) hs z (η.comap _ hmz)
    hN₀ h5
  have hsub := ae_support_map_kernel_subset ((R.harmonicSteps n).invariant k z)
    hΦ₀.measurable Measure.isClosed_support hznull
  filter_upwards [h6, hsub] with X hX hXsub
  have hXsub' : ((R.futureSmoothing n k (z, X)).map
      fun y ↦ Φ y - ∫ v, Φ v ∂R.opinion n x).support ⊆
      ((R.opinion n x).map fun y ↦ Φ y - ∫ v, Φ v ∂R.opinion n x).support := hXsub
  refine comp_featureCovariance_eq_zero_of_realizations R ha n x hΦ hb hΓ₀ hsupp hXsub' ?_
  have hae : ∀ᵐ (Rr : ProbabilityMeasure E) ∂stickLaw 1 zero_lt_one
      (R.futureSmoothing n k (z, X)),
      ∀ᵐ wm ∂(betaMeasure (a + n + k) 1).prod (stickLaw (a + n + k) hs (R.future n k z)),
        ∃ u : H, ∀ᵐ Y ∂(Rr : Measure E),
          (∫ y, (Φ y - ∫ v, Φ v ∂R.opinion n x) ∂(combine wm.1 wm.2 (atom Y) : Measure E),
            u) ∈ F := by
    filter_upwards [hX] with Rr hR
    filter_upwards [hR] with wm hwm
    obtain ⟨u, hu⟩ := hwm.exists
    refine ⟨u, ?_⟩
    filter_upwards [hu] with Y hY
    rw [hΨint]
    exact hY
  have hreal := exists_realizations_of_ae hs hΦ₀ hb₀ hFc hae
  obtain ⟨y₀, hy₀⟩ : ((R.futureSmoothing n k (z, X)).map
      fun y ↦ Φ y - ∫ v, Φ v ∂R.opinion n x).support.Nonempty :=
    Measure.nonempty_support fun h0 ↦ NeZero.ne (R.futureSmoothing n k (z, X))
      ((Measure.map_eq_zero_iff hΦ₀.measurable.aemeasurable).1 h0)
  intro w hw0 hw1 c hc
  rw [← hSz] at hc
  obtain ⟨ws, cs, us, hws, hcs, hmem⟩ := hreal w hw0 hw1 c hc
  exact ⟨ws, cs, us, hws, hcs, fun j ↦ hFb _ (hmem j y₀ hy₀),
    fun j y hy ↦ hFΓ (hmem j y hy)⟩






theorem comp_residual_eq_zero_of_markov (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) {Γ₀ : Set (H × H)}
    (hΓ₀ : MonotonePairs Γ₀)
    (hsupp : ∀ k, ((R.jointLaw ha n x).map fun ω : CoupledPath (Fin n → E) E ↦
      ((∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E)) - ∫ v, Φ v ∂R.opinion n x,
        centeredTerminal R ha Φ n x ω)).support ⊆ Γ₀)
    (hmarkov : ∀ k, ∃ η : Kernel (History (Fin n → E) E (k + 1) × ProbabilityMeasure E) H,
      IsMarkovKernel η ∧ HasCondDistrib (centeredTerminal R ha Φ n x)
        (fun ω ↦ (history k ω, latent k ω, draw k ω, latent (k + 1) ω))
        (η.comap (nextState k) (measurable_nextState k)) (R.jointLaw ha n x)) :
    featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
      ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) = 0 := by
  have hsupp0 : ((R.jointLaw ha n x).map fun ω ↦
      (centeredInitial R Φ n x ω, centeredTerminal R ha Φ n x ω)).support ⊆ Γ₀ := hsupp 0
  refine comp_residual_eq_zero_of_forms R ha n hn x hΦ hb fun k h ↦ ?_
  obtain ⟨η, hη, hcd⟩ := hmarkov k
  have hzX := ae_ae_comp_featureCovariance_eq_zero R ha n x hΦ hb hΓ₀ hsupp0 k (hsupp k) η hcd
  have hobs : HasCondDistrib (draw k) (history k) (R.future n k) (R.jointLaw ha n x) :=
    path_observation (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
  have hjoint : ∀ᵐ p ∂((R.jointLaw ha n x).map (history k) ⊗ₘ R.future n k),
      ⟪featureCovariance (R.futureSmoothing n k p) Φ
        (featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) h),
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) h⟫ = 0 := by
    refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun
      (measurable_inner_featureCovariance (R.futureSmoothing n k) hΦ hb _) measurable_const) ?_
    filter_upwards [hzX] with z hz
    filter_upwards [hz] with X hX
    exact inner_apply_eq_zero_of_comp_eq_zero (featureCovariance_positive _ _) hX h
  rw [← hobs.map_eq] at hjoint
  exact ae_of_ae_map ((measurable_history k).prodMk (measurable_draw k)).aemeasurable hjoint




theorem exists_projection_of_markov (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) {Γ₀ : Set (H × H)}
    (hΓ₀ : MonotonePairs Γ₀)
    (hsupp : ∀ k, ((R.jointLaw ha n x).map fun ω : CoupledPath (Fin n → E) E ↦
      ((∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E)) - ∫ v, Φ v ∂R.opinion n x,
        centeredTerminal R ha Φ n x ω)).support ⊆ Γ₀)
    (hmarkov : ∀ k, ∃ η : Kernel (History (Fin n → E) E (k + 1) × ProbabilityMeasure E) H,
      IsMarkovKernel η ∧ HasCondDistrib (centeredTerminal R ha Φ n x)
        (fun ω ↦ (history k ω, latent k ω, draw k ω, latent (k + 1) ω))
        (η.comap (nextState k) (measurable_nextState k)) (R.jointLaw ha n x)) :
    ∃ (K : Submodule ℝ H) (_ : K.HasOrthogonalProjection), ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω) :=
  (featureCovariance_criterion R ha n x hΦ
    (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb))).1
    (comp_residual_eq_zero_of_markov R ha n hn x hΦ hb hΓ₀ hsupp hmarkov)

end Step

end CovarianceLoss.TransportRegion
