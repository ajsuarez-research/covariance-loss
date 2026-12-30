import CovarianceLoss.TransportRegion.SquareIntegrableLatent
import CovarianceLoss.TransportRegion.SupportObservation




























open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {Y : Type*} [TopologicalSpace Y]
  [SecondCountableTopology Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {n : ℕ}
  {U : CoupledPath (Fin n → E) E → Y}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

omit [TopologicalSpace Y] [SecondCountableTopology Y] [T2Space Y] [OpensMeasurableSpace Y] in



theorem map_apply_eq_lintegral_latentKernel (x : Fin n → E) (k : ℕ)
    {g : History (Fin n → E) E k × ProbabilityMeasure E → Y} (hg : Measurable g)
    (hU : ∀ᵐ ω ∂R.jointLaw ha n x, U ω = g (history k ω, latent k ω)) {G : Set Y}
    (hG : MeasurableSet G) :
    (R.jointLaw ha n x).map U G =
      ∫⁻ z, R.latentKernel ha n k z {m | g (z, m) ∈ G} ∂(R.jointLaw ha n x).map (history k) := by
  have hlat : HasCondDistrib (latent k) (history k) (R.latentKernel ha n k)
      (R.jointLaw ha n x) :=
    (path_induction (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k).1
  have hX : Measurable fun ω : CoupledPath (Fin n → E) E ↦ (history k ω, latent k ω) :=
    (measurable_history k).prodMk (measurable_latent k)
  have h1 : (R.jointLaw ha n x).map U =
      ((R.jointLaw ha n x).map (fun ω ↦ (history k ω, latent k ω))).map g := by
    rw [Measure.map_map hg hX]
    exact Measure.map_congr hU
  rw [h1, Measure.map_apply hg hG, hlat.map_eq, Measure.compProd_apply (hg hG)]
  rfl

omit [TopologicalSpace Y] [SecondCountableTopology Y] [T2Space Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] in


theorem map_history_succ (x : Fin n → E) (k : ℕ) :
    (R.jointLaw ha n x).map (history (k + 1)) =
      ((R.jointLaw ha n x).map (history k) ⊗ₘ R.future n k).map append := by
  have hobs : HasCondDistrib (draw k) (history k) (R.future n k) (R.jointLaw ha n x) :=
    path_observation (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
  rw [← hobs.map_eq, Measure.map_map measurable_append
    ((measurable_history k).prodMk (measurable_draw k))]
  exact congrArg (fun f ↦ Measure.map f (R.jointLaw ha n x)) (funext (history_succ k))




theorem ae_latentKernel_eq_zero_imp (x : Fin n → E)
    {g : (k : ℕ) → History (Fin n → E) E k × ProbabilityMeasure E → Y}
    (hg : ∀ k, Measurable (g k))
    (hU : ∀ k, ∀ᵐ ω ∂R.jointLaw ha n x, U ω = g k (history k ω, latent k ω)) (k : ℕ) :
    ∀ᵐ z ∂(R.jointLaw ha n x).map (history k), ∀ G ∈ countableBasis Y,
      R.latentKernel ha n k z {m | g k (z, m) ∈ G} = 0 → (R.jointLaw ha n x).map U G = 0 := by
  induction k with
  | zero =>
    have hst : ∀ᵐ ω ∂R.jointLaw ha n x, history 0 ω = start x :=
      fixed_start (R.coupledStep ha n) (R.latentKernel ha n 0) x
    have hmap : (R.jointLaw ha n x).map (history 0) = Measure.dirac (start x) := by
      rw [Measure.map_congr hst, Measure.map_const, measure_univ, one_smul]
    rw [hmap, ae_dirac_eq]
    refine Filter.eventually_pure.2 fun G hG h0 ↦ ?_
    rw [map_apply_eq_lintegral_latentKernel R ha x 0 (hg 0) (hU 0)
      (isOpen_of_mem_countableBasis hG).measurableSet, hmap, lintegral_dirac]
    exact h0
  | succ k ih =>
    have hs : 0 < a + n + k := by positivity
    have htri : HasCondDistrib (fun ω ↦ (latent k ω, draw k ω, latent (k + 1) ω)) (history k)
        (R.coupledStep ha n k) (R.jointLaw ha n x) :=
      path_triple (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
    have hpm : MeasurableSet {p : History (Fin n → E) E k ×
        ProbabilityMeasure E × E × ProbabilityMeasure E |
        g k (p.1, p.2.1) = g (k + 1) (append (p.1, p.2.2.1), p.2.2.2)} :=
      measurableSet_eq_fun ((hg k).comp (measurable_fst.prodMk measurable_snd.fst))
        ((hg (k + 1)).comp ((measurable_append.comp
          (measurable_fst.prodMk measurable_snd.snd.fst)).prodMk measurable_snd.snd.snd))
    have hii : ∀ᵐ z ∂(R.jointLaw ha n x).map (history k), ∀ᵐ t ∂R.coupledStep ha n k z,
        g k (z, t.1) = g (k + 1) (append (z, t.2.1), t.2.2) := by
      refine ae_ae_of_hasCondDistrib htri hpm ?_
      filter_upwards [hU k, hU (k + 1)] with ω h1 h2
      rw [← h1, ← history_succ k ω, ← h2]
    refine (ae_ball_iff (countable_countableBasis Y)).2 fun G hG ↦ ?_
    have hGo : IsOpen G := isOpen_of_mem_countableBasis hG
    by_cases hUG : (R.jointLaw ha n x).map U G = 0
    · exact ae_of_all _ fun z _ ↦ hUG
    have hfm : Measurable fun z : History (Fin n → E) E (k + 1) ↦
        R.latentKernel ha n (k + 1) z {m | g (k + 1) (z, m) ∈ G} :=
      (R.latentKernel ha n (k + 1)).measurable_kernel_prodMk_left (hg (k + 1) hGo.measurableSet)
    have hne : ∀ᵐ z ∂(R.jointLaw ha n x).map (history (k + 1)),
        R.latentKernel ha n (k + 1) z {m | g (k + 1) (z, m) ∈ G} ≠ 0 := by
      rw [map_history_succ R ha x k]
      refine (ae_map_iff measurable_append.aemeasurable
        (hfm (measurableSet_singleton 0)).compl).2 ?_
      refine Measure.ae_compProd_of_ae_ae
        (measurable_append (hfm (measurableSet_singleton 0)).compl) ?_
      filter_upwards [ih, hii] with z hz hzt
      obtain ⟨N', hN'def⟩ : ∃ N' : Set E, N' = {X | R.latentKernel ha n (k + 1) (append (z, X))
          {m | g (k + 1) (append (z, X), m) ∈ G} = 0} := ⟨_, rfl⟩
      have hN'm : MeasurableSet N' := by
        rw [hN'def]
        exact (hfm.comp (measurable_append.comp measurable_prodMk_left))
          (measurableSet_singleton 0)
      have hFm : MeasurableSet {m : ProbabilityMeasure E | g k (z, m) ∈ G} :=
        ((hg k).comp measurable_prodMk_left) hGo.measurableSet
      have hnull : R.future n k z N' = 0 := by
        by_contra hqN
        have hstep : R.coupledStep ha n k z =
            (draws (R.future n k) (R.futureSmoothing n k) (a + n + k) hs z).map drawTriple :=
          Kernel.map_apply _ measurable_drawTriple z
        have h1 : ∀ᵐ t ∂draws (R.future n k) (R.futureSmoothing n k) (a + n + k) hs z,
            g k (z, (drawTriple t).1) =
              g (k + 1) (append (z, (drawTriple t).2.1), (drawTriple t).2.2) := by
          rw [hstep] at hzt
          exact ae_of_ae_map measurable_drawTriple.aemeasurable hzt
        have hmz : Measurable fun p : E × ProbabilityMeasure E ↦
            g (k + 1) (append (z, p.1), p.2) :=
          (hg (k + 1)).comp ((measurable_append.comp
            (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
        have hsnd : ∀ᵐ p ∂(R.coupledStep ha n k).snd z,
            p.1 ∈ N' → g (k + 1) (append (z, p.1), p.2) ∉ G := by
          rw [R.coupledStep_snd ha n k]
          refine Kernel.ae_compProd_of_ae_ae ?_ (ae_of_all _ fun X ↦ ?_)
          · have he : {p : E × ProbabilityMeasure E |
                p.1 ∈ N' → g (k + 1) (append (z, p.1), p.2) ∉ G} =
                (Prod.fst ⁻¹' N')ᶜ ∪ ((fun p : E × ProbabilityMeasure E ↦
                  g (k + 1) (append (z, p.1), p.2)) ⁻¹' G)ᶜ := by
              ext p
              simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
              tauto
            rw [he]
            exact (measurable_fst hN'm).compl.union (hmz hGo.measurableSet).compl
          · by_cases hX : X ∈ N'
            · have h0 : R.latentKernel ha n (k + 1) (append (z, X))
                  {m | g (k + 1) (append (z, X), m) ∈ G} = 0 := by
                rw [hN'def] at hX
                exact hX
              filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with m hm _
              exact hm
            · exact ae_of_all _ fun m hXN ↦ absurd hXN hX
        have h2 : ∀ᵐ t ∂draws (R.future n k) (R.futureSmoothing n k) (a + n + k) hs z,
            (drawTriple t).2.1 ∈ N' →
              g (k + 1) (append (z, (drawTriple t).2.1), (drawTriple t).2.2) ∉ G := by
          rw [Kernel.snd_apply, hstep] at hsnd
          exact ae_of_ae_map measurable_drawTriple.aemeasurable
            (ae_of_ae_map measurable_snd.aemeasurable hsnd)
        have hdraw : ∀ᵐ t ∂draws (R.future n k) (R.futureSmoothing n k) (a + n + k) hs z,
            (drawTriple t).2.1 ∈ N' →
              (drawTriple t).1 ∉ {m : ProbabilityMeasure E | g k (z, m) ∈ G} := by
          filter_upwards [h1, h2] with t ht1 ht2 htN hmem
          have hmem' : g k (z, (drawTriple t).1) ∈ G := hmem
          rw [ht1] at hmem'
          exact ht2 htN hmem'
        have hcon := ae_notMem_of_ae_draws (R.future n k) (R.futureSmoothing n k) hs z
          ((R.harmonicSteps n).invariant k z) hN'm hqN hFm hdraw
        have hlk : R.latentKernel ha n k z {m | g k (z, m) ∈ G} = 0 :=
          measure_eq_zero_iff_ae_notMem.2 hcon
        exact hUG (hz G hG hlk)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with X hX
      rw [hN'def] at hX
      exact hX
    filter_upwards [hne] with z hz h0
    exact absurd h0 hz




theorem ae_forall_isClosed_of_ae_latentKernel (x : Fin n → E)
    {g : (k : ℕ) → History (Fin n → E) E k × ProbabilityMeasure E → Y}
    (hg : ∀ k, Measurable (g k))
    (hU : ∀ k, ∀ᵐ ω ∂R.jointLaw ha n x, U ω = g k (history k ω, latent k ω)) (k : ℕ) :
    ∀ᵐ z ∂(R.jointLaw ha n x).map (history k), ∀ C : Set Y, IsClosed C →
      (∀ᵐ m ∂R.latentKernel ha n k z, g k (z, m) ∈ C) → ∀ᵐ ω ∂R.jointLaw ha n x, U ω ∈ C := by
  have hUae : AEMeasurable U (R.jointLaw ha n x) :=
    (((hg 0).comp ((measurable_history 0).prodMk (measurable_latent 0))).aemeasurable).congr
      (EventuallyEq.symm (hU 0))
  filter_upwards [ae_latentKernel_eq_zero_imp R ha x hg hU k] with z hz C hC hCz
  obtain ⟨S, hSsub, hSeq⟩ := (isBasis_countableBasis Y).open_eq_sUnion hC.isOpen_compl
  have hCnull : R.latentKernel ha n k z {m | g k (z, m) ∈ Cᶜ} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hCz.mono fun m hm hmC ↦ hmC hm)
  have hnull : (R.jointLaw ha n x).map U Cᶜ = 0 := by
    rw [hSeq]
    refine (measure_sUnion_null_iff ((countable_countableBasis Y).mono hSsub)).2 fun G hG ↦ ?_
    refine hz G (hSsub hG) (measure_mono_null (fun m hm ↦ ?_) hCnull)
    have hGC : G ⊆ Cᶜ := by
      rw [hSeq]
      exact subset_sUnion_of_mem hG
    exact hGC hm
  filter_upwards [ae_of_ae_map hUae (measure_eq_zero_iff_ae_notMem.1 hnull)] with ω hω
  exact not_not.1 hω

end CovarianceLoss.TransportRegion
