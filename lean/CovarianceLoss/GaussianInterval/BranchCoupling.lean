import CovarianceLoss.PrintedSteps.MidpointPooled
import CovarianceLoss.RestartLaw
import CovarianceLoss.TransportRegion.EqualityCriterion
























namespace CovarianceLoss.GaussianInterval

section Support

open MeasureTheory

 
theorem mem_support_map {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X}
    {g : X → Y} (hg : Continuous g) {x : X} (hx : x ∈ μ.support) : g x ∈ (μ.map g).support := by
  rw [Measure.mem_support_iff_forall] at hx ⊢
  intro N hN
  exact (hx _ (hg.continuousAt.preimage_mem_nhds hN)).trans_le
    (Measure.le_map_apply hg.measurable.aemeasurable N)

 
theorem support_map_of_leftInverse {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X}
    {g : X → Y} {g' : Y → X} (hg : Continuous g) (hg' : Continuous g') (h : ∀ x, g' (g x) = x)
    (h' : ∀ y, g (g' y) = y) : (μ.map g).support = g '' μ.support := by
  refine Set.Subset.antisymm (fun y hy => ⟨g' y, ?_, h' y⟩) ?_
  · have h1 := mem_support_map hg' hy
    rwa [Measure.map_map hg'.measurable hg.measurable, show g' ∘ g = id from funext h,
      Measure.map_id] at h1
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_support_map hg hx

end Support

namespace HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.TransportRegion CovarianceLoss.PrintedSteps
open CovarianceLoss.TraceClass (tailField)
open scoped ENNReal RealInnerProductSpace

universe u v

section Restart

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H}

 
noncomputable def pathFeature (Φ : E → H) (y : ℕ → E) : H :=
  limUnder atTop fun m => ∫ z, Φ z ∂(R.opinion m (samplePrefix m y))

theorem stronglyMeasurable_pathFeature [CompleteSpace H] (hΦ : StronglyMeasurable Φ) :
    StronglyMeasurable (R.pathFeature Φ) :=
  StronglyMeasurable.limUnder fun m =>
    (hΦ.integral_kernel (κ := R.opinion m)).comp_measurable (measurable_samplePrefix m)

 
theorem terminalFeature_eq_pathFeature (n : ℕ) (x : Fin n → E) (y : ℕ → E) :
    R.terminalFeature Φ n x y = R.pathFeature Φ (joinedPath x y) := by
  let g (m : ℕ) : H := ∫ z, Φ z ∂(R.opinion m (samplePrefix m (joinedPath x y)))
  have h1 (k : ℕ) : ∫ z, Φ z ∂(R.future n k (withStart x k y)) = g (k + n) := by
    have h2 : g (n + k) = ∫ z, Φ z ∂(R.opinion (n + k) (Fin.append x (samplePrefix k y))) := by
      simp only [g, prefix_joinedPath]
    rw [Nat.add_comm k n, h2]
    rfl
  have h3 : map (fun k => g (k + n)) atTop = map g atTop := by
    conv_rhs => rw [← map_add_atTop_eq_nat n]
    rw [map_map]
    rfl
  simp only [terminalFeature, pathFeature, h1]
  exact congrArg lim h3

variable [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]

theorem map_terminalFeature_eq_map_pathFeature (hΦ : StronglyMeasurable Φ) (n : ℕ) (x : Fin n → E) :
    (continuation (R.future n) x).map (R.terminalFeature Φ n x) =
      (R.specifiedContinuation n).map (R.pathFeature Φ) x := by
  have hT := (R.stronglyMeasurable_pathFeature hΦ).measurable
  have hm : Measurable (joinedPath x) :=
    (measurable_joinedPath n).comp measurable_prodMk_left
  rw [Kernel.map_apply _ hT, R.specifiedContinuation_apply, Measure.map_map hT hm]
  exact congrArg (Measure.map · _) (funext fun y => R.terminalFeature_eq_pathFeature n x y)



theorem terminalFeature_restart (hΦ : StronglyMeasurable Φ) (n k : ℕ) (x : Fin n → E) :
    (R.specifiedContinuation (n + k)).map (R.pathFeature Φ) ∘ₘ historyLaw R n k x =
      (continuation (R.future n) x).map (R.terminalFeature Φ n x) := by
  have hT := (R.stronglyMeasurable_pathFeature hΦ).measurable
  have hm : Measurable (joinedPath x) :=
    (measurable_joinedPath n).comp measurable_prodMk_left
  have h1 : historyLaw R n k x = (R.specifiedContinuation n x).map (samplePrefix (n + k)) := by
    rw [R.specifiedContinuation_apply, Measure.map_map (measurable_samplePrefix _) hm, historyLaw]
    exact congrArg (Measure.map · _) (funext fun y => (prefix_joinedPath n k x y).symm)
  rw [R.map_terminalFeature_eq_map_pathFeature hΦ, Kernel.map_apply _ hT, h1,
    ← Measure.map_comp _ _ hT, R.restart_mixture (Nat.le_add_right n k) x]

end Restart

section Branch

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty



noncomputable def branchCoupling (Φ : E → H) (n : ℕ) (x : Fin n → E) : Measure (H × H) :=
  (R.jointLaw ha n x).map fun ω =>
    (∫ y, Φ y ∂(R.opinion n x) + (1 / 2 : ℝ) • centeredInitial R Φ n x ω,
      ∫ y, Φ y ∂(R.opinion n x) + centeredTerminal R ha Φ n x ω)

variable (n : ℕ) (x : Fin n → E)

omit [SecondCountableTopology H] in
theorem aemeasurable_centeredPair (hi : MemLp Φ 2 (R.opinion n x)) :
    AEMeasurable (fun ω => (centeredInitial R Φ n x ω, centeredTerminal R ha Φ n x ω))
      (R.jointLaw ha n x) :=
  (memLp_centeredInitial R ha n x hi).aestronglyMeasurable.aemeasurable.prodMk
    (memLp_centeredTerminal R ha n x hi).aestronglyMeasurable.aemeasurable

omit [CompleteSpace H] [InnerProductSpace ℝ H] [SecondCountableTopology H] [MeasurableSpace H]
  [BorelSpace H] [StandardBorelSpace E] [Nonempty E] [MeasurableSpace E] in
 
theorem continuous_recenter [InnerProductSpace ℝ H] (m : H) :
    Continuous fun z : H × H => (m + (1 / 2 : ℝ) • z.1, m + z.2) := by
  fun_prop

 
theorem aemeasurable_branchPair (hi : MemLp Φ 2 (R.opinion n x)) :
    AEMeasurable (fun ω => (∫ y, Φ y ∂(R.opinion n x) + (1 / 2 : ℝ) • centeredInitial R Φ n x ω,
      ∫ y, Φ y ∂(R.opinion n x) + centeredTerminal R ha Φ n x ω)) (R.jointLaw ha n x) :=
  (continuous_recenter _).measurable.aemeasurable.comp_aemeasurable
    (R.aemeasurable_centeredPair ha n x hi)

theorem branchCoupling_eq_map (hi : MemLp Φ 2 (R.opinion n x)) :
    R.branchCoupling ha Φ n x =
      ((R.jointLaw ha n x).map fun ω =>
        (centeredInitial R Φ n x ω, centeredTerminal R ha Φ n x ω)).map fun z : H × H =>
          (∫ y, Φ y ∂(R.opinion n x) + (1 / 2 : ℝ) • z.1, ∫ y, Φ y ∂(R.opinion n x) + z.2) :=
  (AEMeasurable.map_map_of_aemeasurable (continuous_recenter _).measurable.aemeasurable
    (R.aemeasurable_centeredPair ha n x hi)).symm

theorem isProbabilityMeasure_branchCoupling (hi : MemLp Φ 2 (R.opinion n x)) :
    IsProbabilityMeasure (R.branchCoupling ha Φ n x) := by
  have h1 : IsProbabilityMeasure ((R.jointLaw ha n x).map fun ω =>
      (centeredInitial R Φ n x ω, centeredTerminal R ha Φ n x ω)) :=
    (Measure.isProbabilityMeasure_map_iff (R.aemeasurable_centeredPair ha n x hi)).2 inferInstance
  rw [R.branchCoupling_eq_map ha n x hi]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_recenter _).measurable.aemeasurable).2 inferInstance

 
theorem map_fst_branchCoupling (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    (R.branchCoupling ha Φ n x).map Prod.fst =
      midpointLaw (a + n) (by positivity) (R.opinion n x) Φ := by
  have hF : Measurable fun u : H => (1 / 2 : ℝ) • (∫ y, Φ y ∂(R.opinion n x) + u) := by fun_prop
  have hp := R.aemeasurable_branchPair ha n x hi
  have h1 := R.initialFeature_map ha n x hΦ hF
  have h2 : (R.branchCoupling ha Φ n x).map Prod.fst =
      (R.jointLaw ha n x).map (Prod.fst ∘ fun ω =>
        (∫ y, Φ y ∂(R.opinion n x) + (1 / 2 : ℝ) • centeredInitial R Φ n x ω,
          ∫ y, Φ y ∂(R.opinion n x) + centeredTerminal R ha Φ n x ω)) :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hp
  rw [h2]
  refine Eq.trans ?_ h1.symm
  refine congrArg (Measure.map · _) (funext fun ω => ?_)
  simp only [Function.comp_apply, centeredInitial]
  module

 
theorem map_snd_branchCoupling (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    (R.branchCoupling ha Φ n x).map Prod.snd =
      (continuation (R.future n) x).map (R.terminalFeature Φ n x) := by
  have hp := R.aemeasurable_branchPair ha n x hi
  have h1 := R.terminalFeature_map ha n x hΦ hi (F := id) measurable_id
  have h2 : (R.branchCoupling ha Φ n x).map Prod.snd =
      (R.jointLaw ha n x).map (Prod.snd ∘ fun ω =>
        (∫ y, Φ y ∂(R.opinion n x) + (1 / 2 : ℝ) • centeredInitial R Φ n x ω,
          ∫ y, Φ y ∂(R.opinion n x) + centeredTerminal R ha Φ n x ω)) :=
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hp
  rw [h2]
  refine Eq.trans ?_ h1.symm
  refine congrArg (Measure.map · _) (funext fun ω => ?_)
  simp only [Function.comp_apply, centeredTerminal, id_eq]
  exact add_sub_cancel _ _

 
theorem lintegral_branchCoupling (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    ∫⁻ z, edist z.1 z.2 ^ 2 ∂(R.branchCoupling ha Φ n x) =
      ENNReal.ofReal (featureVariance (R.opinion n x) Φ / (4 * (a + n + 1))) := by
  have hV := (initial_mean R ha n x hi).1
  have hV₀ := memLp_centeredInitial R ha n x hi
  have hU₀ := memLp_centeredTerminal R ha n x hi
  have hc : Measurable fun z : H × H => edist z.1 z.2 ^ 2 :=
    (measurable_fst.edist measurable_snd).pow_const 2
  have hJ : MemLp (fun ω =>
      ∫ y, Φ y ∂(R.opinion n x) + (1 / 2 : ℝ) • centeredInitial R Φ n x ω) 2 (R.jointLaw ha n x) :=
    (memLp_const _).add (hV₀.const_smul _)
  have hT : MemLp (fun ω => ∫ y, Φ y ∂(R.opinion n x) + centeredTerminal R ha Φ n x ω) 2
      (R.jointLaw ha n x) := (memLp_const _).add hU₀
  have hp := R.aemeasurable_branchPair ha n x hi
  have hle : (⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k) ≤
      (inferInstance : MeasurableSpace (CoupledPath (Fin n → E) E)) :=
    iSup_le (observed (Fin n → E) E (ProbabilityMeasure E)).le
  have h1 := midpoint_cost hle hV (U := (R.jointLaw ha n x)[fun ω =>
      ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω |
        ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k])
    EventuallyEq.rfl (memLp_const (∫ y, Φ y ∂(R.opinion n x))) aestronglyMeasurable_const
  have h2 := variance_of_beta (by positivity) (R.jointLaw_initial_beta ha n x) hΦ hi
  have h3 : ∫⁻ z, edist z.1 z.2 ^ 2 ∂(R.branchCoupling ha Φ n x) =
      ∫⁻ ω, edist (∫ y, Φ y ∂(R.opinion n x) + (1 / 2 : ℝ) • centeredInitial R Φ n x ω)
        (∫ y, Φ y ∂(R.opinion n x) + centeredTerminal R ha Φ n x ω) ^ 2 ∂(R.jointLaw ha n x) :=
    lintegral_map' hc.aemeasurable hp
  rw [h3, squared_cost_integral hJ hT]
  congr 1
  have h4 : ∫ ω, ‖∫ y, Φ y ∂(R.opinion n x) + (1 / 2 : ℝ) • centeredInitial R Φ n x ω -
      (∫ y, Φ y ∂(R.opinion n x) + centeredTerminal R ha Φ n x ω)‖ ^ 2 ∂(R.jointLaw ha n x) =
        1 / 4 * (featureVariance (R.opinion n x) Φ / (a + n + 1)) := by
    rw [← h2, ← h1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have h5 : ∫ y, Φ y ∂(R.opinion n x) + (1 / 2 : ℝ) • centeredInitial R Φ n x ω -
        (∫ y, Φ y ∂(R.opinion n x) + centeredTerminal R ha Φ n x ω) =
        (1 / 2 : ℝ) • (∫ y, Φ y ∂(R.opinion n x) + ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω) -
          (R.jointLaw ha n x)[fun ω => ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω |
            ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k] ω := by
      simp only [centeredInitial, centeredTerminal]
      module
    simp only [h5]
  rw [h4]
  have hq : (0 : ℝ) < a + n + 1 := by positivity
  field_simp



theorem monotonePairs_centeredPair (hi : MemLp Φ 2 (R.opinion n x))
    (h : MonotonePairs (R.branchCoupling ha Φ n x).support) :
    MonotonePairs ((R.jointLaw ha n x).map fun ω =>
      (centeredInitial R Φ n x ω, centeredTerminal R ha Φ n x ω)).support := by
  rw [R.branchCoupling_eq_map ha n x hi] at h
  intro z hz z' hz'
  have h1 := h _ (mem_support_map (continuous_recenter (∫ y, Φ y ∂(R.opinion n x))) hz) _
    (mem_support_map (continuous_recenter (∫ y, Φ y ∂(R.opinion n x))) hz')
  simp only [add_sub_add_left_eq_sub] at h1
  rw [← smul_sub, real_inner_smul_left] at h1
  linarith




theorem exists_projection_of_monotonePairs (hn : 1 ≤ n) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ B) (h : MonotonePairs (R.branchCoupling ha Φ n x).support) :
    ∃ (K : Submodule ℝ H) (_ : K.HasOrthogonalProjection), ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω) := by
  have hi : MemLp Φ 2 (R.opinion n x) := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hG := reverseChain_tailField R ha n x hΦ hi
  have hΓ := monotonePairs_iUnion_support (tailField (Fin n → E) E (ProbabilityMeasure E)) hG.le
    (memLp_centeredInitial R ha n x hi) (memLp_centeredTerminal R ha n x hi)
    (fun k => (hG.centeredTerminal_measurable k).stronglyMeasurable.aestronglyMeasurable)
    (hG.ae_eq_condExp_centeredInitial hΦ hi) (R.monotonePairs_centeredPair ha n x hi h)
  exact exists_projection_of_markov R ha n hn x hΦ hb hΓ
    (fun k => Set.subset_iUnion (fun i => ((R.jointLaw ha n x).map
      fun ω : CoupledPath (Fin n → E) E =>
        ((∫ y, Φ y ∂((latent i ω : ProbabilityMeasure E) : Measure E)) -
          ∫ v, Φ v ∂R.opinion n x, centeredTerminal R ha Φ n x ω)).support) k)
    fun k => exists_kernel_of_condIndepFun R ha n x k (hG.condIndepFun_step k)



theorem frozen_or_dirichlet_of_monotonePairs {f : E → ℝ} (hn : 1 ≤ n) (hf : StronglyMeasurable f)
    (hb : ∀ y, ‖f y‖ ≤ B) (h : MonotonePairs (R.branchCoupling ha f n x).support) :
    (∀ᵐ ω ∂R.jointLaw ha n x, centeredTerminal R ha f n x ω = 0) ∨
      ∀ᵐ ω ∂R.jointLaw ha n x, centeredTerminal R ha f n x ω = centeredInitial R f n x ω := by
  obtain ⟨K, hK, h1⟩ := R.exists_projection_of_monotonePairs ha n x hn hf hb h
  rcases Ideal.eq_bot_or_top K with h2 | h2
  · refine Or.inl (h1.mono fun ω hω => ?_)
    have h3 := K.starProjection_apply_mem (centeredInitial R f n x ω)
    rw [← hω, h2] at h3
    exact h3
  · refine Or.inr (h1.mono fun ω hω => ?_)
    rw [hω]
    exact Submodule.starProjection_eq_self_iff.2 (h2 ▸ Submodule.mem_top)

 
theorem support_map_centeredInitial (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) {u : H}
    (hu : u ∈ closure (convexHull ℝ ((R.opinion n x).map Φ).support)) :
    u - ∫ y, Φ y ∂(R.opinion n x) ∈
      ((R.jointLaw ha n x).map (centeredInitial R Φ n x)).support := by
  have hF : Continuous fun u : H => u - ∫ y, Φ y ∂(R.opinion n x) := by fun_prop
  have hm : Measurable fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  have h1 : (R.jointLaw ha n x).map (centeredInitial R Φ n x) =
      ((stickLaw (a + n) (by positivity) (R.opinion n x)).map
        fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E)).map
          fun u => u - ∫ y, Φ y ∂(R.opinion n x) := by
    rw [Measure.map_map hF.measurable hm]
    exact (R.initialFeature_map ha n x hΦ hF.measurable).symm
  rw [h1]
  refine mem_support_map hF ?_
  rwa [support_featureMean_stickLaw (by positivity) hΦ hb]

omit [StandardBorelSpace E] [Nonempty E] in


theorem support_midpointLaw {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) : (midpointLaw s hs q Φ).support =
      (fun u => (1 / 2 : ℝ) • (∫ y, Φ y ∂q + u)) '' closure (convexHull ℝ (q.map Φ).support) := by
  rw [midpointLaw_eq_map hs q hΦ, ← support_featureMean_stickLaw hs hΦ hb]
  exact support_map_of_leftInverse (g' := fun w => (2 : ℝ) • w - ∫ y, Φ y ∂q) (by fun_prop)
    (by fun_prop) (fun u => by module) fun w => by module




theorem mem_support_branchCoupling (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (h : ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω)) {u : H}
    (hu : u ∈ closure (convexHull ℝ ((R.opinion n x).map Φ).support)) :
    ((1 / 2 : ℝ) • (∫ y, Φ y ∂(R.opinion n x) + u),
      ∫ y, Φ y ∂(R.opinion n x) + K.starProjection (u - ∫ y, Φ y ∂(R.opinion n x))) ∈
        (R.branchCoupling ha Φ n x).support := by
  have hi : MemLp Φ 2 (R.opinion n x) := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hg : Continuous fun v : H => (∫ y, Φ y ∂(R.opinion n x) + (1 / 2 : ℝ) • v,
    ∫ y, Φ y ∂(R.opinion n x) + K.starProjection v) := by fun_prop
  have h1 : R.branchCoupling ha Φ n x =
      ((R.jointLaw ha n x).map (centeredInitial R Φ n x)).map fun v : H =>
        (∫ y, Φ y ∂(R.opinion n x) + (1 / 2 : ℝ) • v,
          ∫ y, Φ y ∂(R.opinion n x) + K.starProjection v) := by
    rw [AEMeasurable.map_map_of_aemeasurable hg.measurable.aemeasurable
      (memLp_centeredInitial R ha n x hi).aestronglyMeasurable.aemeasurable]
    refine Measure.map_congr (h.mono fun ω hω => ?_)
    simp only [Function.comp_apply, hω]
  rw [h1]
  have h2 := mem_support_map hg (R.support_map_centeredInitial ha n x hΦ hb hu)
  have h3 : ∫ y, Φ y ∂(R.opinion n x) + (1 / 2 : ℝ) • (u - ∫ y, Φ y ∂(R.opinion n x)) =
      (1 / 2 : ℝ) • (∫ y, Φ y ∂(R.opinion n x) + u) := by module
  rwa [h3] at h2

 
theorem mem_support_branchCoupling_of_frozen (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (h : ∀ᵐ ω ∂R.jointLaw ha n x, centeredTerminal R ha Φ n x ω = 0) {u : H}
    (hu : u ∈ closure (convexHull ℝ ((R.opinion n x).map Φ).support)) :
    ((1 / 2 : ℝ) • (∫ y, Φ y ∂(R.opinion n x) + u), ∫ y, Φ y ∂(R.opinion n x)) ∈
      (R.branchCoupling ha Φ n x).support := by
  have h1 := R.mem_support_branchCoupling ha n x hΦ hb ⊥
    (h.mono fun ω hω => by rw [hω, Submodule.starProjection_bot, zero_apply]) hu
  rwa [Submodule.starProjection_bot, zero_apply, add_zero] at h1

 
theorem mem_support_branchCoupling_of_dirichlet (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (h : ∀ᵐ ω ∂R.jointLaw ha n x, centeredTerminal R ha Φ n x ω = centeredInitial R Φ n x ω) {u : H}
    (hu : u ∈ closure (convexHull ℝ ((R.opinion n x).map Φ).support)) :
    ((1 / 2 : ℝ) • (∫ y, Φ y ∂(R.opinion n x) + u), u) ∈ (R.branchCoupling ha Φ n x).support := by
  have h1 := R.mem_support_branchCoupling ha n x hΦ hb ⊤
    (h.mono fun ω hω => by rw [hω, Submodule.starProjection_top, ContinuousLinearMap.id_apply]) hu
  rwa [Submodule.starProjection_top, ContinuousLinearMap.id_apply, add_sub_cancel] at h1

end Branch

end HarmonicRule

end CovarianceLoss.GaussianInterval
