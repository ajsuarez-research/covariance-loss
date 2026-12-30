import CovarianceLoss.GaussianInterval.LoCoupling
import CovarianceLoss.TraceClass.DirichletGaussian
import CovarianceLoss.TraceClass.ReverseLoss
import CovarianceLoss.TransportRegion.ConverseMarkov
import CovarianceLoss.TransportRegion.FeatureCovarianceForm
import CovarianceLoss.TransportRegion.LatentFunction
import CovarianceLoss.TransportRegion.SupportCovariance
























open MeasureTheory ProbabilityTheory Filter Topology Set
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

universe u

section CondDistrib

variable {Ω 𝓧 𝓨 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
  {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨} {κ : Kernel 𝓧 𝓨}
  [IsSFiniteKernel κ]



theorem ae_ae_of_hasCondDistrib (h : HasCondDistrib Y X κ P) {p : 𝓧 × 𝓨 → Prop}
    (hp : MeasurableSet {x | p x}) (hP : ∀ᵐ ω ∂P, p (X ω, Y ω)) :
    ∀ᵐ x ∂P.map X, ∀ᵐ y ∂κ x, p (x, y) := by
  have h1 : ∀ᵐ x ∂(P.map X ⊗ₘ κ), p x := by
    rw [← h.map_eq]
    exact (ae_map_iff h.aemeasurable hp).2 hP
  exact Measure.ae_ae_of_ae_compProd h1

omit [IsFiniteMeasure P] [IsSFiniteKernel κ] in


theorem ae_of_ae_ae_hasCondDistrib (h : HasCondDistrib Y X κ P) {p : 𝓧 × 𝓨 → Prop}
    (hp : MeasurableSet {x | p x}) (hP : ∀ᵐ x ∂P.map X, ∀ᵐ y ∂κ x, p (x, y)) :
    ∀ᵐ ω ∂P, p (X ω, Y ω) := by
  have h1 : ∀ᵐ x ∂(P.map X ⊗ₘ κ), p x := Measure.ae_compProd_of_ae_ae hp hP
  rw [← h.map_eq] at h1
  exact ae_of_ae_map h.aemeasurable h1

end CondDistrib

section Affine

variable {E : Type*} [MeasurableSpace E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H} {s : ℝ}

 
theorem integral_combine_atom (hΦ : StronglyMeasurable Φ) {w : ℝ} (hw : 0 < w ∧ w < 1)
    {m : ProbabilityMeasure E} (hm : Integrable Φ (m : Measure E)) (y : E) :
    ∫ e, Φ e ∂(combine w m (atom y) : Measure E) =
      w • ∫ e, Φ e ∂(m : Measure E) + (1 - w) • Φ y := by
  have hr : Integrable Φ (atom y : Measure E) := integrable_dirac' hΦ eNorm_lt_top
  have hd : ∫ e, Φ e ∂(atom y : Measure E) = Φ y := integral_dirac' Φ y hΦ
  rw [integral_combine hw hm hr, hd]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in


theorem ae_integrable_stickLaw (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (hΦ : StronglyMeasurable Φ) (hq : MemLp Φ 2 q) :
    ∀ᵐ m : ProbabilityMeasure E ∂stickLaw s hs q, Integrable Φ (m : Measure E) := by
  have h1 : MemLp Φ 2 (evaluation E ∘ₘ stickLaw s hs q) := by
    rwa [TraceClass.evaluation_comp_stickLaw hs q]
  have h2 : ∀ᵐ m ∂stickLaw s hs q, MemLp Φ 2 (evaluation E m) := TraceClass.ae_memLp hΦ h1
  filter_upwards [h2] with m hm
  exact hm.integrable (by norm_num)




theorem ae_featureMean_refresh (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (hΦ : StronglyMeasurable Φ) (hq : MemLp Φ 2 q) :
    ∀ᵐ p ∂((betaMeasure s 1).prod q).prod (stickLaw s hs q),
      ∫ y, Φ y ∂(refresh p : Measure E) =
        (1 - p.1.1) • Φ p.1.2 + p.1.1 • ∫ y, Φ y ∂(p.2 : Measure E) := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have h3 : ∀ᵐ p ∂((betaMeasure s 1).prod q).prod (stickLaw s hs q),
      Integrable Φ (p.2 : Measure E) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_integrable_stickLaw hs q hΦ hq)
  have h4 : ∀ᵐ p ∂((betaMeasure s 1).prod q).prod (stickLaw s hs q),
      0 < p.1.1 ∧ p.1.1 < 1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (beta_open_interval s 1))
  filter_upwards [h3, h4] with p hp hw
  change ∫ y, Φ y ∂(combine p.1.1 p.2 (atom p.1.2) : Measure E) = _
  rw [integral_combine_atom hΦ hw hp, add_comm]

end Affine

section Rule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty




theorem ae_inner_centeredTerminal_eq_zero (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    ∀ᵐ ω ∂R.jointLaw ha n x, ∀ h : H,
      (∀ y ∈ ((R.opinion n x).map Φ).support, ∀ y' ∈ ((R.opinion n x).map Φ).support,
        ⟪y - y', h⟫ = 0) → ⟪h, centeredTerminal R ha Φ n x ω⟫ = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℝ H, N = (Submodule.span ℝ
      {d : H | ∃ y ∈ ((R.opinion n x).map Φ).support,
        ∃ y' ∈ ((R.opinion n x).map Φ).support, d = y - y'})ᗮ := ⟨_, rfl⟩
  have hNp : N.HasOrthogonalProjection := by
    rw [hN]
    infer_instance
  have hmemN : ∀ h : H, (∀ y ∈ ((R.opinion n x).map Φ).support,
      ∀ y' ∈ ((R.opinion n x).map Φ).support, ⟪y - y', h⟫ = 0) → h ∈ N := by
    intro h hh
    rw [hN, Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨y, hy, y', hy', rfl⟩ := hd
      exact hh y hy y' hy'
    | zero => exact inner_zero_left _
    | add v w _ _ hv hw => rw [inner_add_left, hv, hw, add_zero]
    | smul c v _ hv => rw [real_inner_smul_left, hv, mul_zero]
  have hU := memLp_centeredTerminal R ha n x hi
  have hV := memLp_centeredInitial R ha n x hi
  have hzero : ∀ h ∈ N, ∀ᵐ ω ∂R.jointLaw ha n x, ⟪h, centeredTerminal R ha Φ n x ω⟫ = 0 := by
    intro h hh
    have hh' : ∀ y ∈ ((R.opinion n x).map Φ).support,
        ∀ y' ∈ ((R.opinion n x).map Φ).support, ⟪y - y', h⟫ = 0 := by
      intro y hy y' hy'
      rw [hN, Submodule.mem_orthogonal] at hh
      exact hh _ (Submodule.subset_span ⟨y, hy, y', hy', rfl⟩)
    refine (covarianceOperator_map_eq_zero_iff hU h).1 ?_
    rw [terminal_covariance R ha n x hΦ hi]
    refine apply_eq_zero_of_inner_eq_zero (featureCovariance_positive _ _) ?_
    have hD : 0 ≤ ⟪((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) h, h⟫ := by
      have hW : MemLp (fun ω ↦ centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω) 2
          (R.jointLaw ha n x) := hV.sub hU
      rw [← residual_covariance R ha n x hΦ hi, covarianceOperator_map_inner hW]
      exact integral_nonneg fun ω ↦ mul_self_nonneg _
    have hC : ⟪featureCovariance (R.opinion n x) Φ h, h⟫ = 0 := by
      have hcomp := comp_featureCovariance_eq_zero_of_support hi ((innerSL ℝ h).smulRight h)
        (fun y₀ hy₀ y₁ hy₁ ↦ by
          rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm,
            hh' y₁ hy₁ y₀ hy₀, zero_smul])
      have h1 : ((innerSL ℝ h).smulRight h) (featureCovariance (R.opinion n x) Φ h) = 0 :=
        congrArg (fun T : H →L[ℝ] H ↦ T h) hcomp
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] at h1
      rcases smul_eq_zero.1 h1 with h0 | h0
      · rw [real_inner_comm]
        exact h0
      · rw [h0, inner_zero_right]
    have hA := (featureCovariance_positive (continuation (R.future n) x)
      (R.terminalFeature Φ n x)).inner_nonneg_left h
    have hD' : ⟪((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) h, h⟫ =
        (a + n + 1)⁻¹ * ⟪featureCovariance (R.opinion n x) Φ h, h⟫ -
          ⟪featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) h, h⟫ := by
      change ⟪(a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ h -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) h, h⟫ = _
      rw [inner_sub_left, real_inner_smul_left]
    rw [hD', hC, mul_zero] at hD
    linarith
  filter_upwards [ae_mem_orthogonal N hzero] with ω hω h hh
  exact Submodule.inner_right_of_mem_orthogonal (hmemN h hh) hω




theorem exists_measurable_centeredTerminal_eq (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) {Γ₀ : Set (H × H)}
    (hΓ₀ : MonotonePairs Γ₀) (k : ℕ)
    (hsupp : ((R.jointLaw ha n x).map fun ω : CoupledPath (Fin n → E) E ↦
      ((∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E)) - ∫ v, Φ v ∂R.opinion n x,
        centeredTerminal R ha Φ n x ω)).support ⊆ Γ₀) :
    ∃ g : History (Fin n → E) E k × ProbabilityMeasure E → H, Measurable g ∧
      ∀ᵐ ω ∂R.jointLaw ha n x,
        centeredTerminal R ha Φ n x ω = g (history k ω, latent k ω) := by
  have hs : 0 < a + n + k := by positivity
  have hU := measurable_centeredTerminal R ha (Φ := Φ) n x
  have hX : Measurable fun ω : CoupledPath (Fin n → E) E ↦ (history k ω, latent k ω) :=
    (measurable_history k).prodMk (measurable_latent k)
  have hV : Measurable fun ω : CoupledPath (Fin n → E) E ↦
      (∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E)) - ∫ v, Φ v ∂R.opinion n x :=
    ((measurable_featureMean hΦ).comp (measurable_latent k)).sub_const _
  obtain ⟨η, hηdef⟩ : ∃ η : Kernel (History (Fin n → E) E k × ProbabilityMeasure E) H,
      η = condDistrib (centeredTerminal R ha Φ n x) (fun ω ↦ (history k ω, latent k ω))
        (R.jointLaw ha n x) := ⟨_, rfl⟩
  have hηm : IsMarkovKernel η := by
    rw [hηdef]
    infer_instance
  have hη : HasCondDistrib (centeredTerminal R ha Φ n x)
      (fun ω ↦ (history k ω, latent k ω)) η (R.jointLaw ha n x) := by
    rw [hηdef]
    exact hasCondDistrib_condDistrib hX.aemeasurable hU.aemeasurable
  have hlat : HasCondDistrib (latent k) (history k) (R.latentKernel ha n k)
      (R.jointLaw ha n x) :=
    (path_induction (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k).1
  obtain ⟨F, hF⟩ : ∃ F : Set (H × H), F = ((R.jointLaw ha n x).map
      fun ω : CoupledPath (Fin n → E) E ↦
        ((∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E)) - ∫ v, Φ v ∂R.opinion n x,
          centeredTerminal R ha Φ n x ω)).support := ⟨_, rfl⟩
  have hFc : IsClosed F := by
    rw [hF]
    exact Measure.isClosed_support
  have hFm : MonotonePairs F := fun z hz z' hz' ↦
    hΓ₀ z (hsupp (hF ▸ hz)) z' (hsupp (hF ▸ hz'))
  have hN₁ : MeasurableSet {p : (History (Fin n → E) E k × ProbabilityMeasure E) × H |
      ((∫ y, Φ y ∂(p.1.2 : Measure E)) - ∫ v, Φ v ∂R.opinion n x, p.2) ∈ F} :=
    ((((measurable_featureMean hΦ).comp measurable_fst.snd).sub_const _).prodMk measurable_snd)
      hFc.measurableSet
  have h1 : ∀ᵐ ω ∂R.jointLaw ha n x,
      ((∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E)) - ∫ v, Φ v ∂R.opinion n x,
        centeredTerminal R ha Φ n x ω) ∈ F := by
    rw [hF]
    exact ae_mem_support_map (hV.prodMk hU).aemeasurable
  have h1' := ae_ae_of_hasCondDistrib hη hN₁ h1
  rw [hlat.map_eq] at h1'
  have h1ω := ae_of_ae_map (measurable_history k).aemeasurable
    (Measure.ae_ae_of_ae_compProd h1')
  obtain ⟨T, hT⟩ : ∃ T : Set H, T = {u | ∀ h : H,
      (∀ y ∈ ((R.opinion n x).map Φ).support, ∀ y' ∈ ((R.opinion n x).map Φ).support,
        ⟪y - y', h⟫ = 0) → ⟪h, u⟫ = 0} := ⟨_, rfl⟩
  have hTc : IsClosed T := by
    have he : T = ⋂ h : {h : H // ∀ y ∈ ((R.opinion n x).map Φ).support,
        ∀ y' ∈ ((R.opinion n x).map Φ).support, ⟪y - y', h⟫ = 0}, {u : H | ⟪(h : H), u⟫ = 0} := by
      rw [hT]
      ext u
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
    rw [he]
    exact isClosed_iInter fun h ↦
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have h2 : ∀ᵐ ω ∂R.jointLaw ha n x, centeredTerminal R ha Φ n x ω ∈ T := by
    filter_upwards [ae_inner_centeredTerminal_eq_zero R ha n x hΦ hi] with ω hω
    rw [hT]
    exact hω
  have h2' := ae_ae_of_hasCondDistrib hη (p := fun p ↦ p.2 ∈ T)
    (measurable_snd hTc.measurableSet) h2
  rw [hlat.map_eq] at h2'
  have h2ω := ae_of_ae_map (measurable_history k).aemeasurable
    (Measure.ae_ae_of_ae_compProd h2')
  obtain ⟨η₂, hη₂⟩ : ∃ η₂ : Kernel (History (Fin n → E) E k × ProbabilityMeasure E) (H × H),
      η₂ = η ×ₖ η := ⟨_, rfl⟩
  have hη₂m : IsMarkovKernel η₂ := by
    rw [hη₂]
    infer_instance
  obtain ⟨G, hG⟩ : ∃ G : Set (History (Fin n → E) E k × ProbabilityMeasure E),
      G = {zm | ∀ᵐ x ∂(η zm).prod (η zm), x.1 = x.2} := ⟨_, rfl⟩
  have hGm : MeasurableSet G := by
    have hdiag : MeasurableSet {x : H × H | ¬x.1 = x.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    have he : G = (fun zm ↦ η₂ zm {x : H × H | ¬x.1 = x.2}) ⁻¹' {0} := by
      rw [hG, hη₂]
      ext zm
      change (∀ᵐ x ∂(η zm).prod (η zm), x.1 = x.2) ↔
        (η ×ₖ η) zm {x : H × H | ¬x.1 = x.2} = 0
      rw [Kernel.prod_apply, ae_iff]
    rw [he]
    exact η₂.measurable_coe hdiag (measurableSet_singleton 0)
  have hGz : MeasurableSet {z : History (Fin n → E) E k |
      ∀ᵐ m ∂R.latentKernel ha n k z, (z, m) ∈ G} := by
    have hk := (R.latentKernel ha n k).measurable_kernel_prodMk_left hGm.compl
    have he : {z : History (Fin n → E) E k | ∀ᵐ m ∂R.latentKernel ha n k z, (z, m) ∈ G} =
        (fun z ↦ R.latentKernel ha n k z (Prod.mk z ⁻¹' Gᶜ)) ⁻¹' {0} := by
      ext z
      rw [mem_ofPred_eq, ae_iff]
      rfl
    rw [he]
    exact hk (measurableSet_singleton 0)
  have key : ∀ᵐ ω ∂R.jointLaw ha n x,
      ∀ᵐ m ∂R.latentKernel ha n k (history k ω), (history k ω, m) ∈ G := by
    filter_upwards [h1ω, h2ω, TraceClass.ae_joint_memLp n R ha x hΦ hi k,
      ae_support_future R ha n x hΦ.measurable k] with ω h1 h2 hmem hsup
    have hq := ae_prod_eq_of_line_pairs hs (R.future n k (history k ω))
      (measurable_featureMean hΦ) hΦ.measurable (ae_featureMean_refresh hs _ hΦ hmem)
      (η.comap (Prod.mk (history k ω)) measurable_prodMk_left) hFm
      (c₀ := ∫ v, Φ v ∂R.opinion n x) (S := ((R.opinion n x).map Φ).support) h1 ?_ ?_
    · rw [hG]
      exact hq
    · filter_upwards [h2] with m hm
      filter_upwards [hm] with u hu
      rw [hT] at hu
      exact hu
    · filter_upwards [ae_support_map_eq (stickLaw_beta hs (R.future n k (history k ω)))
        hΦ.measurable] with m hm
      rw [← hsup]
      exact hm.ge
  have hz : ∀ᵐ z ∂(R.jointLaw ha n x).map (history k),
      ∀ᵐ m ∂R.latentKernel ha n k z, (z, m) ∈ G :=
    (ae_map_iff (measurable_history k).aemeasurable hGz).2 key
  have hzm : ∀ᵐ zm ∂(R.jointLaw ha n x).map (fun ω ↦ (history k ω, latent k ω)),
      ∀ᵐ x ∂(η zm).prod (η zm), x.1 = x.2 := by
    rw [hlat.map_eq]
    have h := Measure.ae_compProd_of_ae_ae hGm hz
    rw [hG] at h
    exact h
  obtain ⟨g, hg, hgη⟩ := exists_measurable_ae_eq_of_ae_prod_eq η hzm
  exact ⟨g, hg, ae_of_ae_ae_hasCondDistrib hη (p := fun p ↦ p.2 = g p.1)
    (measurableSet_eq_fun measurable_snd (hg.comp measurable_fst)) hgη⟩

end Rule

end CovarianceLoss.TransportRegion
