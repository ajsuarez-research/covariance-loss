import CovarianceLoss.TransportRegion.LatentSupportChain
import CovarianceLoss.TransportRegion.RowScore

























open MeasureTheory ProbabilityTheory Filter Topology Set
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

universe u

section Elementary



theorem ae_deterministic_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {f : X → Y} (hf : Measurable f) (x : X) {p : Y → Prop} :
    (∀ᵐ u ∂Kernel.deterministic f hf x, p u) ↔ p (f x) := by
  rw [Kernel.deterministic_apply, ae_dirac_eq]
  exact Filter.eventually_pure

end Elementary

section Row

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {s : ℝ}

omit [StandardBorelSpace E] [Nonempty E] in






theorem exists_ae_inner_eq_of_ae_draws (hs : 0 < s) (q ν : Measure E) [IsProbabilityMeasure q]
    [IsProbabilityMeasure ν] (hΦ : StronglyMeasurable Φ) (hq : MemLp Φ 2 q) {F : Set (H × H)}
    (hFc : IsClosed F) (hFm : MonotonePairs F) {c₀ : H} {G : ProbabilityMeasure E → H}
    (hG : Measurable G)
    (h : ∀ᵐ (R' : ProbabilityMeasure E) ∂stickLaw 1 zero_lt_one ν, ∀ᵐ Y ∂(R' : Measure E),
      ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q),
        ((∫ e, Φ e ∂(combine wm.1 wm.2 (atom Y) : Measure E)) - c₀,
          G (combine wm.1 wm.2 R')) ∈ F)
    {y₀ y₁ : H} (hy₀ : y₀ ∈ (ν.map Φ).support) (hy₁ : y₁ ∈ (ν.map Φ).support) :
    ∃ c : ℝ, ∀ᵐ m ∂updateLaw s hs q ν, ⟪y₁ - y₀, G m⟫ = c := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have haff := ae_featureMean_refresh hs q hΦ hq
  have hint : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q),
      (0 < wm.1 ∧ wm.1 < 1) ∧ Integrable Φ (wm.2 : Measure E) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (beta_open_interval s 1),
      Measure.quasiMeasurePreserving_snd.ae (ae_integrable_stickLaw hs q hΦ hq)] with wm hw hm
    exact ⟨hw, hm⟩
  have hker : ∀ R' : ProbabilityMeasure E, Measurable fun wm : ℝ × ProbabilityMeasure E ↦
      G (combine wm.1 wm.2 R') := fun R' ↦
    hG.comp (measurable_combine measurable_fst measurable_snd measurable_const)
  have hgood : ∀ᵐ (R' : ProbabilityMeasure E) ∂stickLaw 1 zero_lt_one ν,
      ∀ y ∈ (ν.map Φ).support, ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q),
        ∀ᵐ u ∂Kernel.deterministic _ (hker R') wm,
          (wm.1 • (∫ e, Φ e ∂(wm.2 : Measure E)) + (1 - wm.1) • y - c₀, u) ∈ F := by
    filter_upwards [h, ae_support_map_eq (stickLaw_beta zero_lt_one ν) hΦ.measurable]
      with R' hR' hsup y hy
    have hset : MeasurableSet {p : E × (ℝ × ProbabilityMeasure E) |
        ((∫ e, Φ e ∂(combine p.2.1 p.2.2 (atom p.1) : Measure E)) - c₀,
          G (combine p.2.1 p.2.2 R')) ∈ F} :=
      ((((measurable_featureMean hΦ).comp (measurable_combine measurable_snd.fst
        measurable_snd.snd (measurable_atom.comp measurable_fst))).sub_const c₀).prodMk
          (hG.comp (measurable_combine measurable_snd.fst measurable_snd.snd measurable_const)))
        hFc.measurableSet
    have hsw := (Measure.ae_ae_comm (p := fun (Y : E) (wm : ℝ × ProbabilityMeasure E) ↦
      ((∫ e, Φ e ∂(combine wm.1 wm.2 (atom Y) : Measure E)) - c₀,
        G (combine wm.1 wm.2 R')) ∈ F) hset).1 hR'
    filter_upwards [hsw, hint] with wm hwm hwint
    refine (ae_deterministic_iff (hker R') wm).2 ?_
    have hcl : IsClosed {v : H | (wm.1 • (∫ e, Φ e ∂(wm.2 : Measure E)) + (1 - wm.1) • v - c₀,
        G (combine wm.1 wm.2 R')) ∈ F} :=
      hFc.preimage (((continuous_const.add (continuous_id.const_smul (1 - wm.1))).sub
        continuous_const).prodMk continuous_const)
    have hYv : ∀ᵐ v ∂(R' : Measure E).map Φ,
        v ∈ {v : H | (wm.1 • (∫ e, Φ e ∂(wm.2 : Measure E)) + (1 - wm.1) • v - c₀,
          G (combine wm.1 wm.2 R')) ∈ F} := by
      refine (ae_map_iff hΦ.measurable.aemeasurable hcl.measurableSet).2 ?_
      filter_upwards [hwm] with Y hY
      rw [← integral_combine_atom hΦ hwint.1 hwint.2 Y]
      exact hY
    have hy' : y ∈ ((evaluation E R').map Φ).support := hsup.symm ▸ hy
    exact Measure.support_subset_of_isClosed hcl hYv hy'
  have hconst : ∀ᵐ (R' : ProbabilityMeasure E) ∂stickLaw 1 zero_lt_one ν, ∃ c : ℝ,
      ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q),
        ∀ᵐ u ∂Kernel.deterministic _ (hker R') wm, ⟪y₁ - y₀, u⟫ = c := by
    filter_upwards [hgood] with R' hR'
    exact exists_inner_eq_of_ae_realizations hs q
      (ψ := fun p : ProbabilityMeasure E ↦ ∫ e, Φ e ∂(p : Measure E)) (φ := Φ) haff
      (Kernel.deterministic _ (hker R')) hFm (hR' y₀ hy₀) (hR' y₁ hy₁)
  obtain ⟨R₀, hR₀, c, hc⟩ := (hgood.and hconst).exists
  refine ⟨c, ?_⟩
  have hall : ∀ᵐ (R' : ProbabilityMeasure E) ∂stickLaw 1 zero_lt_one ν,
      ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q),
        ⟪y₁ - y₀, G (combine wm.1 wm.2 R')⟫ = c := by
    filter_upwards [hgood, hconst] with R' hR' hcR'
    obtain ⟨c', hc'⟩ := hcR'
    have hcc : c' = c := inner_const_unique hs q
      (ψ := fun p : ProbabilityMeasure E ↦ ∫ e, Φ e ∂(p : Measure E))
      (Kernel.deterministic _ (hker R')) (Kernel.deterministic _ (hker R₀)) hFm
      (hR' y₀ hy₀) (hR' y₁ hy₁) (hR₀ y₀ hy₀) (hR₀ y₁ hy₁) hc' hc
    filter_upwards [hc'] with wm hwm
    rw [← hcc]
    exact (ae_deterministic_iff (hker R') wm).1 hwm
  have hC : MeasurableSet {m : ProbabilityMeasure E | ⟪y₁ - y₀, G m⟫ = c} :=
    measurableSet_eq_fun (measurable_const.inner hG) measurable_const
  rw [updateLaw]
  refine (ae_map_iff measurable_blend.aemeasurable hC).2 ?_
  exact (Measure.ae_prod_iff_ae_ae (measurable_blend hC)).2 hall

end Row

section Rule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty




theorem updateLaw_eq_latentKernel (n k : ℕ) (z : History (Fin n → E) E k) (X : E) :
    updateLaw (a + n + k) (by positivity) (R.future n k z) (R.futureSmoothing n k (z, X)) =
      R.latentKernel ha n (k + 1) (append (z, X)) := by
  have hs : 0 < a + n + k := by positivity
  have h := updateLaw_eq_stickLaw hs (R.future n k z) (R.futureSmoothing n k (z, X))
    (R.future n (k + 1) (append (z, X))) (R.future_scaled_update ha n k z X)
  rw [h]
  change _ = stickLaw (a + n + ((k + 1 : ℕ) : ℝ)) (by positivity)
    (R.future n (k + 1) (append (z, X)))
  exact stickLaw_congr (by push_cast; ring) rfl





theorem ae_comp_kernelDeficit_eq_zero (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) {Γ₀ : Set (H × H)} (hΓ₀ : MonotonePairs Γ₀)
    (hsupp : ∀ j, ((R.jointLaw ha n x).map fun ω : CoupledPath (Fin n → E) E ↦
      ((∫ y, Φ y ∂((latent j ω : ProbabilityMeasure E) : Measure E)) - ∫ v, Φ v ∂R.opinion n x,
        centeredTerminal R ha Φ n x ω)).support ⊆ Γ₀) (k : ℕ) :
    ∀ᵐ ω ∂R.jointLaw ha n x,
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
        kernelDeficit (R.future n k (history k ω))
          ((R.futureSmoothing n k).sectR (history k ω)) Φ = 0 := by
  have hs : 0 < a + n + k := by positivity
  choose g hg hgU using fun j ↦
    exists_measurable_centeredTerminal_eq R ha n x hΦ hi hΓ₀ j (hsupp j)
  have hU := measurable_centeredTerminal R ha (Φ := Φ) n x
  have hUL := memLp_centeredTerminal R ha n x hi
  have hV : Measurable fun ω : CoupledPath (Fin n → E) E ↦
      (∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E)) - ∫ v, Φ v ∂R.opinion n x :=
    ((measurable_featureMean hΦ).comp (measurable_latent k)).sub_const _
  have htri : HasCondDistrib (fun ω ↦ (latent k ω, draw k ω, latent (k + 1) ω)) (history k)
      (R.coupledStep ha n k) (R.jointLaw ha n x) :=
    path_triple (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
  obtain ⟨F, hF⟩ : ∃ F : Set (H × H), F = ((R.jointLaw ha n x).map
      fun ω : CoupledPath (Fin n → E) E ↦
        ((∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E)) - ∫ v, Φ v ∂R.opinion n x,
          centeredTerminal R ha Φ n x ω)).support := ⟨_, rfl⟩
  have hFc : IsClosed F := by
    rw [hF]
    exact Measure.isClosed_support
  have hFm : MonotonePairs F := fun p hp p' hp' ↦
    hΓ₀ p (hsupp k (hF ▸ hp)) p' (hsupp k (hF ▸ hp'))
  have hpm : MeasurableSet {p : History (Fin n → E) E k ×
      ProbabilityMeasure E × E × ProbabilityMeasure E |
      ((∫ y, Φ y ∂(p.2.1 : Measure E)) - ∫ v, Φ v ∂R.opinion n x,
        g (k + 1) (append (p.1, p.2.2.1), p.2.2.2)) ∈ F} :=
    ((((measurable_featureMean hΦ).comp measurable_snd.fst).sub_const _).prodMk
      ((hg (k + 1)).comp ((measurable_append.comp
        (measurable_fst.prodMk measurable_snd.snd.fst)).prodMk measurable_snd.snd.snd)))
      hFc.measurableSet
  have hrow : ∀ᵐ z ∂(R.jointLaw ha n x).map (history k), ∀ᵐ t ∂R.coupledStep ha n k z,
      ((∫ y, Φ y ∂(t.1 : Measure E)) - ∫ v, Φ v ∂R.opinion n x,
        g (k + 1) (append (z, t.2.1), t.2.2)) ∈ F := by
    refine ae_ae_of_hasCondDistrib htri hpm ?_
    filter_upwards [ae_mem_support_map (hV.prodMk hU).aemeasurable, hgU (k + 1)] with ω h1 h2
    rw [← history_succ k ω, ← h2, hF]
    exact h1
  have hrowω := ae_of_ae_map (measurable_history k).aemeasurable hrow
  have hch := ae_forall_isClosed_of_ae_latentKernel R ha x hg hgU (k + 1)
  rw [map_history_succ R ha x k] at hch
  have hchω := ae_of_ae_map (measurable_history k).aemeasurable
    (Measure.ae_ae_of_ae_compProd (ae_of_ae_map measurable_append.aemeasurable hch))
  filter_upwards [hrowω, hchω, TraceClass.ae_joint_memLp n R ha x hΦ hi k] with ω hrowz hchz hmem
  generalize history k ω = z at hrowz hchz hmem ⊢
  have hinv := (R.harmonicSteps n).invariant k z
  have hstep : R.coupledStep ha n k z =
      (draws (R.future n k) (R.futureSmoothing n k) (a + n + k) hs z).map drawTriple :=
    Kernel.map_apply _ measurable_drawTriple z
  rw [hstep] at hrowz
  have hord := ae_draws_order (R.future n k) (R.futureSmoothing n k) hs z
    (ae_of_ae_map measurable_drawTriple.aemeasurable hrowz)
  have hKmem : ∀ᵐ X ∂R.future n k z, MemLp Φ 2 ((R.futureSmoothing n k).sectR z X) := by
    have h1 : MemLp Φ 2 ((R.futureSmoothing n k).sectR z ∘ₘ R.future n k z) := by
      rw [hinv]
      exact hmem
    exact TraceClass.ae_memLp hΦ h1
  refine comp_kernelDeficit_eq_zero hinv hmem _ ?_
  filter_upwards [hord, hchz, hKmem] with X hX hCX hXmem
  refine comp_featureCovariance_eq_zero_of_support hXmem _ fun y₀ hy₀ y₁ hy₁ ↦ ?_
  obtain ⟨c, hc⟩ := exists_ae_inner_eq_of_ae_draws hs (R.future n k z)
    (R.futureSmoothing n k (z, X)) hΦ hmem hFc hFm
    (G := fun m ↦ g (k + 1) (append (z, X), m)) ((hg (k + 1)).comp measurable_prodMk_left)
    hX hy₀ hy₁
  rw [updateLaw_eq_latentKernel R ha n k z X] at hc
  have hclosed : IsClosed {u : H | ⟪y₁ - y₀, u⟫ = c} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hUc : ∀ᵐ ω' ∂R.jointLaw ha n x, ⟪y₁ - y₀, centeredTerminal R ha Φ n x ω'⟫ = c :=
    hCX _ hclosed hc
  have hc0 : c = 0 := by
    have h1 : ∫ ω', ⟪y₁ - y₀, centeredTerminal R ha Φ n x ω'⟫ ∂R.jointLaw ha n x = c := by
      rw [integral_congr_ae hUc, integral_const, probReal_univ, one_smul]
    rw [integral_inner (hUL.integrable (by norm_num)) (y₁ - y₀),
      integral_centeredTerminal R ha n x hi, inner_zero_right] at h1
    exact h1.symm
  rw [hc0] at hUc
  rw [← terminal_covariance R ha n x hΦ hi]
  exact (covarianceOperator_map_eq_zero_iff hUL _).2 hUc

end Rule

end CovarianceLoss.TransportRegion
