import CovarianceLoss.GaussianInterval.BranchCoupling
import CovarianceLoss.GaussianInterval.ConvexMean



























namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.TransportRegion CovarianceLoss.PrintedSteps
open scoped ENNReal RealInnerProductSpace

universe u v

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

section Hull

variable (n : ℕ) (x : Fin n → E)

 
theorem ae_terminal_mem_closure_convexHull (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) :
    ∀ᵐ ω ∂R.jointLaw ha n x, ∫ y, Φ y ∂(R.opinion n x) + centeredTerminal R ha Φ n x ω ∈
      closure (convexHull ℝ ((R.opinion n x).map Φ).support) := by
  have hi : MemLp Φ 2 (R.opinion n x) := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hV := (initial_mean R ha n x hi).1
  have hs : 0 < a + n := by positivity
  have h1 : (R.jointLaw ha n x).map (fun ω => ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω) =
      (stickLaw (a + n) hs (R.opinion n x)).map
        fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E) :=
    (R.initialFeature_map ha n x hΦ (F := id) measurable_id).symm
  have h2 : ∀ᵐ ω ∂R.jointLaw ha n x, ∫ y, Φ y ∂initialMeasure (Fin n → E) E ω ∈
      closure (convexHull ℝ ((R.opinion n x).map Φ).support) := by
    rw [← support_featureMean_stickLaw hs hΦ hb, ← h1]
    exact ae_of_ae_map hV.aestronglyMeasurable.aemeasurable Measure.support_mem_ae
  have hle : (⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k) ≤
      (inferInstance : MeasurableSpace (CoupledPath (Fin n → E) E)) :=
    iSup_le (observed (Fin n → E) E (ProbabilityMeasure E)).le
  refine ((convex_convexHull ℝ _).closure.condExp_mem hle (hV.integrable (by norm_num))
    isClosed_closure h2).mono fun ω hω => ?_
  rwa [centeredTerminal, add_sub_cancel]



theorem projection_mem_closure_convexHull (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (h : ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω)) {u : H}
    (hu : u ∈ closure (convexHull ℝ ((R.opinion n x).map Φ).support)) :
    ∫ y, Φ y ∂(R.opinion n x) + K.starProjection (u - ∫ y, Φ y ∂(R.opinion n x)) ∈
      closure (convexHull ℝ ((R.opinion n x).map Φ).support) := by
  have hi : MemLp Φ 2 (R.opinion n x) := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hp := R.aemeasurable_branchPair ha n x hi
  have h1 := mem_support_map continuous_snd (R.mem_support_branchCoupling ha n x hΦ hb K h hu)
  refine Measure.support_subset_of_isClosed isClosed_closure ?_ h1
  have h2 : (R.branchCoupling ha Φ n x).map Prod.snd = (R.jointLaw ha n x).map
      (Prod.snd ∘ fun ω => (∫ y, Φ y ∂(R.opinion n x) + (1 / 2 : ℝ) • centeredInitial R Φ n x ω,
        ∫ y, Φ y ∂(R.opinion n x) + centeredTerminal R ha Φ n x ω)) :=
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hp
  rw [h2]
  exact (ae_map_iff (measurable_snd.aemeasurable.comp_aemeasurable hp)
    isClosed_closure.measurableSet).2 (R.ae_terminal_mem_closure_convexHull ha n x hΦ hb)

end Hull

section Persistence

variable {n : ℕ} (k : ℕ) (x : Fin n → E)

omit [StandardBorelSpace E] in
include ha in


theorem smul_opinion_le (y : ℕ → E) :
    ENNReal.ofReal ((a + n) / (a + n + k)) • R.opinion n x ≤
      R.opinion (n + k) (joinedHistory x k y) := by
  have _ := (inferInstance : Nonempty E)
  simpa only [HarmonicRule.future, Kernel.comap_apply, withStart, joinedHistory] using
    smul_opinion_le_future R ha n k (withStart x k y)

 
theorem ae_exists_joinedHistory :
    ∀ᵐ z ∂historyLaw R n k x, ∃ y, joinedHistory x k y = z := by
  have hm : Measurable fun (z : Fin (n + k) → E) (i : Fin n) => z (Fin.castAdd k i) := by fun_prop
  have h1 : ∀ᵐ z ∂historyLaw R n k x, (fun i : Fin n => z (Fin.castAdd k i)) = x :=
    (ae_map_iff (measurable_joinedHistory x k).aemeasurable (hm (measurableSet_singleton x))).2
      (ae_of_all _ fun y => funext fun i => Fin.append_left _ _ _)
  refine h1.mono fun z hz => ⟨fun i => if h : i < k then z (Fin.natAdd n ⟨i, h⟩) else
    Classical.arbitrary E, funext fun i => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [joinedHistory, Fin.append_left, ← hz]
  · rw [joinedHistory, Fin.append_right]
    simp

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
include ha in


theorem ae_support_opinion (hΦ : Measurable Φ) :
    ∀ᵐ z ∂historyLaw R n k x,
      ((R.opinion (n + k) z).map Φ).support = ((R.opinion n x).map Φ).support := by
  have hS : MeasurableSet ((R.opinion n x).map Φ).supportᶜ :=
    Measure.isClosed_support.measurableSet.compl
  have h0 : ∀ᵐ y ∂(R.opinion (n + k) ∘ₘ historyLaw R n k x),
      Φ y ∈ ((R.opinion n x).map Φ).support := by
    rw [opinion_comp_historyLaw R x ha]
    exact ae_of_ae_map hΦ.aemeasurable Measure.support_mem_ae
  filter_upwards [Measure.ae_ae_of_ae_comp h0, R.ae_exists_joinedHistory k x] with z h1 ⟨y, hy⟩
  have h2 : 0 < (a + n) / (a + n + k) := by positivity
  refine support_eq_of_smul_le (t := ENNReal.ofReal ((a + n) / (a + n + k)))
    (ENNReal.ofReal_pos.2 h2).ne' ?_ ?_
  · rw [← hy, ← Measure.map_smul _ hΦ.aemeasurable]
    exact Measure.map_mono (R.smul_opinion_le ha k x y) hΦ
  · rw [Measure.map_apply hΦ hS]
    exact h1

end Persistence

section Splice

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem splice_mem_continuationRules (N : ℕ) {u : ℝ} (ha' : 0 ≤ a) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    splice R N ha' h0 h1 ∈ continuationRules R N :=
  ⟨fun _ h => splice_opinion_of_le R N ha' h0 h1 h,
    fun _ h => splice_smoothing_of_lt R N ha' h0 h1 h⟩

end Splice

section Pooled

 
noncomputable def branchPathKernel (Φ : E → H) (N : ℕ) : Kernel (Fin N → E) (H × H) :=
  (R.jointLaw ha N).map fun ω =>
    ((1 / 2 : ℝ) • (∫ y, Φ y ∂(R.opinion N (ω 0).1) + ∫ y, Φ y ∂initialMeasure (Fin N → E) E ω),
      R.pathFeature Φ (joinedPath (ω 0).1 (observations ω)))

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_branchPath (hΦ : StronglyMeasurable Φ) (N : ℕ) :
    Measurable fun ω : CoupledPath (Fin N → E) E =>
      ((1 / 2 : ℝ) • (∫ y, Φ y ∂(R.opinion N (ω 0).1) + ∫ y, Φ y ∂initialMeasure (Fin N → E) E ω),
        R.pathFeature Φ (joinedPath (ω 0).1 (observations ω))) := by
  have h0 : Measurable fun ω : CoupledPath (Fin N → E) E => (ω 0).1 := (measurable_pi_apply 0).fst
  have h1 : Measurable fun ω : CoupledPath (Fin N → E) E => ∫ y, Φ y ∂(R.opinion N (ω 0).1) :=
    (hΦ.integral_kernel (κ := R.opinion N)).measurable.comp h0
  have h2 : Measurable fun ω : CoupledPath (Fin N → E) E =>
      ∫ y, Φ y ∂initialMeasure (Fin N → E) E ω := (hΦ.integral_kernel).measurable
  exact ((h1.add h2).const_smul _).prodMk ((R.stronglyMeasurable_pathFeature hΦ).measurable.comp
    ((measurable_joinedPath N).comp (h0.prodMk measurable_observations)))

theorem isMarkovKernel_branchPathKernel (hΦ : StronglyMeasurable Φ) (N : ℕ) :
    IsMarkovKernel (R.branchPathKernel ha Φ N) :=
  Kernel.IsMarkovKernel.map _ (R.measurable_branchPath hΦ N)

 
theorem branchPathKernel_apply (hΦ : StronglyMeasurable Φ) {N : ℕ} {z : Fin N → E}
    (hi : MemLp Φ 2 (R.opinion N z)) :
    R.branchPathKernel ha Φ N z = R.branchCoupling ha Φ N z := by
  rw [branchPathKernel, Kernel.map_apply _ (R.measurable_branchPath hΦ N), branchCoupling]
  refine Measure.map_congr ?_
  filter_upwards [fixed_start (R.coupledStep ha N) (R.latentKernel ha N 0) z,
    R.terminalFeature_eq_joint ha N z hΦ hi] with ω h1 h2
  have h3 : (ω 0).1 = z := congrArg Prod.fst h1
  have h4 : R.pathFeature Φ (joinedPath z (observations ω)) =
      ((R.jointLaw ha N z)[fun ω => ∫ y, Φ y ∂initialMeasure (Fin N → E) E ω |
        ⨆ k, observed (Fin N → E) E (ProbabilityMeasure E) k]) ω := by
    rw [← R.terminalFeature_eq_pathFeature]
    exact h2
  rw [h3, h4]
  refine Prod.ext ?_ ?_
  · simp only [centeredInitial]
    module
  · simp only [centeredTerminal]
    exact (add_sub_cancel _ _).symm

variable {n k : ℕ} (x : Fin n → E)




theorem ae_mean_eq_of_le_pooled_transport (hN : 1 ≤ n + k) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ B)
    (h : ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) ≤
      quadraticTransportSq (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x)
        ((continuation (R.future n) x).map (R.terminalFeature Φ n x))) :
    ∀ᵐ z ∂(historyLaw R n k x),
      ∫ y, Φ y ∂(R.opinion (n + k) z) = ∫ y, Φ y ∂(R.opinion n x) := by
  have hi : MemLp Φ 2 (R.opinion n x) := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hiz (z : Fin (n + k) → E) : MemLp Φ 2 (R.opinion (n + k) z) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hk := R.isMarkovKernel_branchPathKernel ha hΦ (n + k)
  set π := R.branchPathKernel ha Φ (n + k) ∘ₘ historyLaw R n k x with hπ
  have h1 : π.map Prod.fst = midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x := by
    rw [hπ, Measure.map_comp _ _ measurable_fst]
    refine Measure.comp_congr (ae_of_all _ fun z => ?_)
    rw [Kernel.map_apply _ measurable_fst, R.branchPathKernel_apply ha hΦ (hiz z),
      R.map_fst_branchCoupling ha (n + k) z hΦ (hiz z), midpointKernel_apply R ha (n + k) hΦ]
  have h2 : π.map Prod.snd = (continuation (R.future n) x).map (R.terminalFeature Φ n x) := by
    rw [hπ, Measure.map_comp _ _ measurable_snd, ← R.terminalFeature_restart hΦ n k x]
    refine Measure.comp_congr (ae_of_all _ fun z => ?_)
    rw [Kernel.map_apply _ measurable_snd, R.branchPathKernel_apply ha hΦ (hiz z),
      R.map_snd_branchCoupling ha (n + k) z hΦ (hiz z), R.map_terminalFeature_eq_map_pathFeature hΦ]
  have h3 : ∫⁻ z, edist z.1 z.2 ^ 2 ∂π =
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) := by
    have hc : Measurable fun z : H × H => edist z.1 z.2 ^ 2 :=
      (measurable_fst.edist measurable_snd).pow_const 2
    rw [hπ, Measure.lintegral_bind (Kernel.aemeasurable _) hc.aemeasurable,
      ← lintegral_value R x ha hΦ hi]
    refine lintegral_congr fun z => ?_
    rw [R.branchPathKernel_apply ha hΦ (hiz z)]
    exact R.lintegral_branchCoupling ha (n + k) z hΦ (hiz z)
  have hmono : MonotonePairs π.support := by
    refine monotonePairs_support_of_optimal ?_ ?_
    · rw [h3]
      exact ENNReal.ofReal_ne_top
    · rwa [h3, h1, h2]
  have hsub : ∀ᵐ z ∂(historyLaw R n k x),
      (R.branchCoupling ha Φ (n + k) z).support ⊆ π.support := by
    have h4 : ∀ᵐ w ∂π, w ∈ π.support := Measure.support_mem_ae
    refine (Measure.ae_ae_of_ae_comp h4).mono fun z hz => ?_
    rw [R.branchPathKernel_apply ha hΦ (hiz z)] at hz
    exact Measure.support_subset_of_isClosed Measure.isClosed_support hz
  have hgood := hsub.and (R.ae_support_opinion ha k x hΦ.measurable)
  have key (z z' : Fin (n + k) → E)
      (hz : (R.branchCoupling ha Φ (n + k) z).support ⊆ π.support ∧
        ((R.opinion (n + k) z).map Φ).support = ((R.opinion n x).map Φ).support)
      (hz' : (R.branchCoupling ha Φ (n + k) z').support ⊆ π.support ∧
        ((R.opinion (n + k) z').map Φ).support = ((R.opinion n x).map Φ).support) :
      ∫ y, Φ y ∂(R.opinion (n + k) z) = ∫ y, Φ y ∂(R.opinion (n + k) z') := by
    obtain ⟨K, hK, h5⟩ := R.exists_projection_of_monotonePairs ha (n + k) z hN hΦ hb
      fun p hp p' hp' => hmono p (hz.1 hp) p' (hz.1 hp')
    obtain ⟨K', hK', h5'⟩ := R.exists_projection_of_monotonePairs ha (n + k) z' hN hΦ hb
      fun p hp p' hp' => hmono p (hz'.1 hp) p' (hz'.1 hp')
    have q := quasiInterior_integral ((hiz z).integrable (by norm_num))
    have q' := quasiInterior_integral ((hiz z').integrable (by norm_num))
    have m := integral_mem_closure_convexHull ((hiz z).integrable (by norm_num))
    have m' := integral_mem_closure_convexHull ((hiz z').integrable (by norm_num))
    have p {u : H} := R.projection_mem_closure_convexHull ha (n + k) z hΦ hb K h5 (u := u)
    have p' {u : H} := R.projection_mem_closure_convexHull ha (n + k) z' hΦ hb K' h5' (u := u)
    have s {u : H} := R.mem_support_branchCoupling ha (n + k) z hΦ hb K h5 (u := u)
    have s' {u : H} := R.mem_support_branchCoupling ha (n + k) z' hΦ hb K' h5' (u := u)
    rw [hz.2] at q m p s
    rw [hz'.2] at q' m' p' s'
    refine eq_of_monotone_projections (convex_convexHull ℝ _).closure m m' q q' K K' (p m') (p' m)
      fun u hu w hw => ?_
    have h6 := hmono _ (hz.1 (s hu)) _ (hz'.1 (s' hw))
    simp only at h6
    rw [← smul_sub, real_inner_smul_left] at h6
    linarith
  obtain ⟨z₀, hz₀⟩ := hgood.exists
  have h7 := hgood.mono fun z hz => key z z₀ hz hz₀
  have h8 : ∫ y, Φ y ∂(R.opinion (n + k) z₀) = ∫ y, Φ y ∂(R.opinion n x) := by
    rw [← (mixture_featureVariance (opinion_comp_historyLaw R x ha) hi).2.2.1,
      integral_congr_ae h7, integral_const, probReal_univ, one_smul]
  exact h7.mono fun z hz => hz.trans h8

omit [CompleteSpace H] in
 
theorem midpointKernel_congr (hΦ : StronglyMeasurable Φ) {N : ℕ} {R' : HarmonicRule E a}
    (h : R' ∈ continuationRules R N) : midpointKernel R' ha N Φ = midpointKernel R ha N Φ := by
  ext z : 1
  rw [midpointKernel_apply R' ha _ hΦ, midpointKernel_apply R ha _ hΦ]
  simp only [h.1 N le_rfl]

 
theorem pooled_transport_le (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
    {R' : HarmonicRule E a} (h : R' ∈ continuationRules R (n + k)) :
    quadraticTransportSq (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x)
        ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) ≤
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) := by
  have h1 := quadraticTransportSq_pooled_midpoint_le R' (k := k) x ha hΦ
    (by rwa [h.1 n (Nat.le_add_right n k)])
  rwa [h.1 (n + k) le_rfl, historyLaw_congr R x h, R.midpointKernel_congr ha hΦ h] at h1




theorem transport_frozen_add_transport_copied (hN : 0 < n + k) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x))
    (hm : ∀ᵐ z ∂(historyLaw R n k x),
      ∫ y, Φ y ∂(R.opinion (n + k) z) = ∫ y, Φ y ∂(R.opinion n x))
    (ν : Measure H) [IsProbabilityMeasure ν] :
    quadraticTransportSq ν
        ((continuation ((splice R (n + k) ha.le zero_le_one le_rfl).future n) x).map
          ((splice R (n + k) ha.le zero_le_one le_rfl).terminalFeature Φ n x)) +
      quadraticTransportSq ν
        ((continuation ((splice R (n + k) ha.le le_rfl zero_le_one).future n) x).map
          ((splice R (n + k) ha.le le_rfl zero_le_one).terminalFeature Φ n x)) =
    2 * quadraticTransportSq ν (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x) +
      2 * ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) := by
  set m := ∫ y, Φ y ∂(R.opinion n x) with hmm
  have hs : (0 : ℝ) < a + (n + k : ℕ) := by positivity
  have hae : ∀ᵐ z ∂(historyLaw R n k x), MemLp Φ 2 (R.opinion (n + k) z) :=
    ae_memLp_opinion R x ha hΦ hi
  have hf : Measurable fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  have hh : Measurable fun y : H => (1 / 2 : ℝ) • (m + y) := by fun_prop
  have hB : Measurable fun y : H => ENNReal.ofReal (1 / 2 * ‖y - m‖ ^ 2) := by fun_prop
  have law (T : HarmonicRule E a) (hT : T ∈ continuationRules R (n + k))
      (κ : Kernel (Fin (n + k) → E) H)
      (hκ : ∀ᵐ z ∂(historyLaw R n k x), (continuation (T.future (n + k)) z).map
        (T.terminalFeature Φ (n + k) z) = κ z) :
      (continuation (T.future n) x).map (T.terminalFeature Φ n x) = κ ∘ₘ historyLaw R n k x := by
    rw [← T.terminalFeature_restart hΦ n k x, historyLaw_congr R x hT]
    refine Measure.comp_congr (hκ.mono fun z hz => ?_)
    rw [← T.map_terminalFeature_eq_map_pathFeature hΦ]
    exact hz
  have h1 := law _ (splice_mem_continuationRules R (n + k) ha.le zero_le_one le_rfl)
    (Kernel.const _ (Measure.dirac m)) (hm.mono fun z hz => by
      rw [splice_one_terminal, hz, Kernel.const_apply])
  rw [Measure.const_comp, measure_univ, one_smul] at h1
  let κ : Kernel (Fin (n + k) → E) H := (stickKernel (a + (n + k : ℕ)) hs (R.opinion (n + k))).map
    fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E)
  have hκ (z : Fin (n + k) → E) : κ z = (stickLaw (a + (n + k : ℕ)) hs (R.opinion (n + k) z)).map
      fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E) := by
    rw [Kernel.map_apply _ hf, stickKernel_apply]
  have hκm : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hf
  have h2 := law _ (splice_mem_continuationRules R (n + k) ha.le le_rfl zero_le_one) κ
    (hae.mono fun z hz => by rw [splice_zero_terminal R (n + k) ha hN z hΦ hz, hκ])
  have h3 : (κ ∘ₘ historyLaw R n k x).map (fun y : H => (1 / 2 : ℝ) • (m + y)) =
      midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x := by
    rw [Measure.map_comp _ _ hh]
    refine Measure.comp_congr (hm.mono fun z hz => ?_)
    rw [Kernel.map_apply _ hh, hκ, Measure.map_map hh hf, midpointKernel_apply R ha _ hΦ,
      midpointLaw, hz]
    rfl
  have h4 : ∫⁻ y, ENNReal.ofReal (1 / 2 * ‖y - m‖ ^ 2) ∂(κ ∘ₘ historyLaw R n k x) =
      2 * ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) := by
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) hB.aemeasurable,
      ← lintegral_value R x ha hΦ hi, ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
    refine lintegral_congr_ae ((hm.and hae).mono fun z hz => ?_)
    have h5 := lintegral_stick_half_sq R z ha hΦ hz.2
    rw [hz.1] at h5
    simp only [hκ]
    exact h5
  rw [h1, h2, ← h3, ← h4]
  exact quadraticTransportSq_dirac_add ν (κ ∘ₘ historyLaw R n k x) m



theorem value_add_transport_le_iSup (hN : 0 < n + k) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x))
    (hm : ∀ᵐ z ∂(historyLaw R n k x),
      ∫ y, Φ y ∂(R.opinion (n + k) z) = ∫ y, Φ y ∂(R.opinion n x))
    (ν : Measure H) [IsProbabilityMeasure ν] :
    ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) +
      quadraticTransportSq ν (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x) ≤
    ⨆ R' ∈ continuationRules R (n + k),
      quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) := by
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [mul_add, add_comm, ← R.transport_frozen_add_transport_copied ha x hN hΦ hi hm ν, two_mul]
  exact add_le_add
    (le_iSup₂_of_le _ (splice_mem_continuationRules R (n + k) ha.le zero_le_one le_rfl) le_rfl)
    (le_iSup₂_of_le _ (splice_mem_continuationRules R (n + k) ha.le le_rfl zero_le_one) le_rfl)




theorem pooled_minimax_of_mean_eq (hN : 0 < n + k) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x))
    (hm : ∀ᵐ z ∂(historyLaw R n k x),
      ∫ y, Φ y ∂(R.opinion (n + k) z) = ∫ y, Φ y ∂(R.opinion n x)) :
    ⨆ R' ∈ continuationRules R (n + k),
        quadraticTransportSq (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x)
          ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) =
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) ∧
    ⨅ (ν : Measure H) (_ : IsProbabilityMeasure ν), ⨆ R' ∈ continuationRules R (n + k),
        quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) =
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) ∧
    ∀ ν : Measure H, IsProbabilityMeasure ν →
      ⨆ R' ∈ continuationRules R (n + k),
          quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) ≤
        ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
          (4 * (a + (n + k : ℕ) + 1))) →
      ν = midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x := by
  have hk := isMarkovKernel_midpointKernel R ha (n + k) hΦ
  have hp : IsProbabilityMeasure (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x) :=
    inferInstance
  have h1 : ⨆ R' ∈ continuationRules R (n + k),
      quadraticTransportSq (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x)
        ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) =
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) :=
    le_antisymm (iSup₂_le fun R' hR' => R.pooled_transport_le ha x hΦ hi hR')
      (le_self_add.trans (R.value_add_transport_le_iSup ha x hN hΦ hi hm
        (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x)))
  refine ⟨h1, le_antisymm ((iInf₂_le _ hp).trans h1.le) (le_iInf fun ν => le_iInf fun hν =>
    le_self_add.trans (R.value_add_transport_le_iSup ha x hN hΦ hi hm ν)), fun ν hν h2 => ?_⟩
  refine eq_of_quadraticTransportSq_eq_zero (nonpos_iff_eq_zero.1 ?_)
  refine ENNReal.le_of_add_le_add_left (ENNReal.ofReal_ne_top (r := (∫ z, featureVariance
    (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) / (4 * (a + (n + k : ℕ) + 1)))) ?_
  rw [add_zero]
  exact (R.value_add_transport_le_iSup ha x hN hΦ hi hm ν).trans h2





theorem exists_pooled_transport_eq_iff (hN : 1 ≤ n + k) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ B) :
    (∃ R' ∈ continuationRules R (n + k),
      quadraticTransportSq (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x)
          ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) =
        ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
          (4 * (a + (n + k : ℕ) + 1)))) ↔
    ∀ᵐ z ∂(historyLaw R n k x),
      ∫ y, Φ y ∂(R.opinion (n + k) z) = ∫ y, Φ y ∂(R.opinion n x) := by
  have hi : MemLp Φ 2 (R.opinion n x) := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  constructor
  · rintro ⟨R', hR', h⟩
    have h1 := R'.ae_mean_eq_of_le_pooled_transport ha (n := n) (k := k) x hN hΦ hb
    rw [hR'.1 (n + k) le_rfl, hR'.1 n (Nat.le_add_right n k), historyLaw_congr R x hR',
      R.midpointKernel_congr ha hΦ hR'] at h1
    exact h1 h.ge
  · intro hm
    have hk := isMarkovKernel_midpointKernel R ha (n + k) hΦ
    have hF := splice_mem_continuationRules R (n + k) ha.le zero_le_one le_rfl
    have hI := splice_mem_continuationRules R (n + k) ha.le le_rfl zero_le_one
    refine ⟨_, hF, le_antisymm (R.pooled_transport_le ha x hΦ hi hF) ?_⟩
    have h1 := R.transport_frozen_add_transport_copied ha x (by omega) hΦ hi hm
      (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x)
    rw [quadraticTransportSq_self, mul_zero, zero_add, two_mul] at h1
    have h2 := R.pooled_transport_le ha x hΦ hi hI
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
      (h1.symm.le.trans (add_le_add le_rfl h2))

end Pooled

end CovarianceLoss.GaussianInterval.HarmonicRule
