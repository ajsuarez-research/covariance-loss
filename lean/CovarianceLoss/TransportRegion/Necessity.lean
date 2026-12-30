import CovarianceLoss.TransportRegion.BoundaryMonotone
import CovarianceLoss.TransportRegion.ConditionedMonotone
import CovarianceLoss.TransportRegion.ConverseMarkov
import CovarianceLoss.TransportRegion.KernelForm




































open MeasureTheory ProbabilityTheory Filter Topology Preorder
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

universe u v

section Reverse

variable {Ω F : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]




theorem ae_eq_condExp_of_reverse {𝒢 : ℕ → MeasurableSpace Ω} (hanti : Antitone 𝒢)
    (hle : ∀ k, 𝒢 k ≤ m₀) {W : ℕ → Ω → F} (h0 : W 0 =ᵐ[μ] μ[W 0 | 𝒢 0])
    (hstep : ∀ k, W (k + 1) =ᵐ[μ] μ[W k | 𝒢 (k + 1)]) (k : ℕ) :
    W k =ᵐ[μ] μ[W 0 | 𝒢 k] := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    exact (hstep k).trans ((condExp_congr_ae ih).trans
      (condExp_condExp_of_le (hanti (Nat.le_succ k)) (hle k)))

end Reverse

section Prefix

variable {G E : Type u} {S : Type v} [MeasurableSpace G] [MeasurableSpace E] [MeasurableSpace S]



def stepOfPrefix (k : ℕ) (z : Prefix G E S (k + 1)) : History G E k × S × E × S :=
  ((summary k (frestrictLe₂ (Nat.le_succ k) z)).1.1,
    (summary k (frestrictLe₂ (Nat.le_succ k) z)).1.2,
    (summary (k + 1) z).1.1.2 (Fin.last k), (summary (k + 1) z).1.2)

theorem measurable_stepOfPrefix (k : ℕ) :
    Measurable (stepOfPrefix k : Prefix G E S (k + 1) → _) := by
  have h1 : Measurable fun z : Prefix G E S (k + 1) ↦
      summary k (frestrictLe₂ (Nat.le_succ k) z) :=
    (measurable_summary k).comp (measurable_frestrictLe₂ _)
  have h2 := measurable_summary (H := G) (E := E) (S := S) (k + 1)
  exact h1.fst.fst.prodMk (h1.fst.snd.prodMk
    (((measurable_pi_apply (Fin.last k)).comp h2.fst.fst.snd).prodMk h2.fst.snd))

omit [MeasurableSpace G] [MeasurableSpace E] [MeasurableSpace S] in
theorem stepOfPrefix_frestrictLe (k : ℕ) (ω : Path G E S) :
    stepOfPrefix k (frestrictLe (k + 1) ω) =
      (history k ω, latent k ω, draw k ω, latent (k + 1) ω) := rfl

end Prefix

section Rule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty




theorem exists_kernel_of_condIndepFun (n : ℕ)
    [StandardBorelSpace (CoupledPath (Fin n → E) E)] (x : Fin n → E) (k : ℕ)
    (hci : (fun ω : CoupledPath (Fin n → E) E ↦
        (history k ω, latent k ω, draw k ω, latent (k + 1) ω)) ⟂ᵢ[
      fun ω ↦ (history (k + 1) ω, latent (k + 1) ω),
      (measurable_history (k + 1)).prodMk (measurable_latent (k + 1));
      R.jointLaw ha n x] centeredTerminal R ha Φ n x) :
    ∃ η : Kernel (History (Fin n → E) E (k + 1) × ProbabilityMeasure E) H,
      IsMarkovKernel η ∧ HasCondDistrib (centeredTerminal R ha Φ n x)
        (fun ω ↦ (history k ω, latent k ω, draw k ω, latent (k + 1) ω))
        (η.comap (nextState k) (measurable_nextState k)) (R.jointLaw ha n x) :=
  ⟨condDistrib (centeredTerminal R ha Φ n x)
      (fun ω ↦ (history (k + 1) ω, latent (k + 1) ω)) (R.jointLaw ha n x), inferInstance,
    hasCondDistrib_comap_of_condIndepFun
      ((measurable_history k).prodMk ((measurable_latent k).prodMk
        ((measurable_draw k).prodMk (measurable_latent (k + 1)))))
      ((measurable_history (k + 1)).prodMk (measurable_latent (k + 1)))
      (measurable_centeredTerminal R ha n x) (measurable_nextState k)
      (fun ω ↦ Prod.ext (history_succ k ω) rfl) hci⟩



structure ReverseChain (n : ℕ) [StandardBorelSpace (CoupledPath (Fin n → E) E)]
    (x : Fin n → E) (Φ : E → H) (𝒢 : ℕ → MeasurableSpace (CoupledPath (Fin n → E) E)) :
    Prop where
   
  antitone : Antitone 𝒢
   
  le : ∀ k, 𝒢 k ≤ (inferInstance : MeasurableSpace (CoupledPath (Fin n → E) E))
   
  observed_le : ∀ k, ⨆ N, observed (Fin n → E) E (ProbabilityMeasure E) N ≤ 𝒢 k
   
  latent_measurable :
    Measurable[𝒢 0] (latent 0 : CoupledPath (Fin n → E) E → ProbabilityMeasure E)
   
  reverse : ∀ k, (fun ω : CoupledPath (Fin n → E) E ↦
      ∫ y, Φ y ∂((latent (k + 1) ω : ProbabilityMeasure E) : Measure E)) =ᵐ[R.jointLaw ha n x]
    (R.jointLaw ha n x)[fun ω : CoupledPath (Fin n → E) E ↦
      ∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E) | 𝒢 (k + 1)]
  

  condIndep : ∀ k, CondIndep
    (MeasurableSpace.comap
      (fun ω : CoupledPath (Fin n → E) E ↦ (history k ω, latent k ω)) inferInstance)
    (MeasurableSpace.comap (frestrictLe k :
      CoupledPath (Fin n → E) E → Prefix (Fin n → E) E (ProbabilityMeasure E) k) inferInstance)
    (𝒢 k) ((measurable_history k).prodMk (measurable_latent k)).comap_le (R.jointLaw ha n x)

variable {R ha}

omit [CompleteSpace H] [SecondCountableTopology H] in
 
theorem ReverseChain.centeredTerminal_measurable {n : ℕ}
    [StandardBorelSpace (CoupledPath (Fin n → E) E)] {x : Fin n → E}
    {𝒢 : ℕ → MeasurableSpace (CoupledPath (Fin n → E) E)}
    (h : ReverseChain R ha n x Φ 𝒢) (k : ℕ) :
    Measurable[𝒢 k] (centeredTerminal R ha Φ n x) :=
  (stronglyMeasurable_condExp.mono (h.observed_le k)).measurable.sub_const _

omit [CompleteSpace H] [SecondCountableTopology H] in



theorem ReverseChain.condIndepFun_step {n : ℕ}
    [StandardBorelSpace (CoupledPath (Fin n → E) E)] {x : Fin n → E}
    {𝒢 : ℕ → MeasurableSpace (CoupledPath (Fin n → E) E)}
    (h : ReverseChain R ha n x Φ 𝒢) (k : ℕ) :
    (fun ω : CoupledPath (Fin n → E) E ↦
        (history k ω, latent k ω, draw k ω, latent (k + 1) ω)) ⟂ᵢ[
      fun ω ↦ (history (k + 1) ω, latent (k + 1) ω),
      (measurable_history (k + 1)).prodMk (measurable_latent (k + 1));
      R.jointLaw ha n x] centeredTerminal R ha Φ n x := by
  have h1 : Measurable[MeasurableSpace.comap (frestrictLe (k + 1)) inferInstance]
      (frestrictLe (k + 1) : CoupledPath (Fin n → E) E →
        Prefix (Fin n → E) E (ProbabilityMeasure E) (k + 1)) :=
    Measurable.of_comap_le le_rfl
  have hT : Measurable[MeasurableSpace.comap (frestrictLe (k + 1)) inferInstance]
      (fun ω : CoupledPath (Fin n → E) E ↦
        (history k ω, latent k ω, draw k ω, latent (k + 1) ω)) :=
    (measurable_stepOfPrefix k).comp h1
  rw [condIndepFun_iff_condIndep]
  exact condIndep_of_condIndep_of_le_right
    (condIndep_of_condIndep_of_le_left (h.condIndep (k + 1)) hT.comap_le)
    (h.centeredTerminal_measurable (k + 1)).comap_le



theorem ReverseChain.ae_eq_condExp_centeredInitial {n : ℕ}
    [StandardBorelSpace (CoupledPath (Fin n → E) E)] {x : Fin n → E}
    {𝒢 : ℕ → MeasurableSpace (CoupledPath (Fin n → E) E)}
    (h : ReverseChain R ha n x Φ 𝒢) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    (fun ω : CoupledPath (Fin n → E) E ↦
        (∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E)) -
          ∫ v, Φ v ∂R.opinion n x) =ᵐ[R.jointLaw ha n x]
      (R.jointLaw ha n x)[centeredInitial R Φ n x | 𝒢 k] := by
  have hint : Integrable (fun ω : CoupledPath (Fin n → E) E ↦
      ∫ y, Φ y ∂((latent 0 ω : ProbabilityMeasure E) : Measure E)) (R.jointLaw ha n x) :=
    (initial_mean R ha n x hi).1.integrable (by norm_num)
  have hsm : StronglyMeasurable[𝒢 0] (fun ω : CoupledPath (Fin n → E) E ↦
      ∫ y, Φ y ∂((latent 0 ω : ProbabilityMeasure E) : Measure E)) :=
    ((measurable_featureMean hΦ).comp h.latent_measurable).stronglyMeasurable
  have h0 : (fun ω : CoupledPath (Fin n → E) E ↦
      ∫ y, Φ y ∂((latent 0 ω : ProbabilityMeasure E) : Measure E)) =ᵐ[R.jointLaw ha n x]
      (R.jointLaw ha n x)[fun ω : CoupledPath (Fin n → E) E ↦
        ∫ y, Φ y ∂((latent 0 ω : ProbabilityMeasure E) : Measure E) | 𝒢 0] :=
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (h.le 0) hsm hint).symm
  have h1 := ae_eq_condExp_of_reverse (W := fun k (ω : CoupledPath (Fin n → E) E) ↦
    ∫ y, Φ y ∂((latent k ω : ProbabilityMeasure E) : Measure E)) h.antitone h.le h0 h.reverse k
  have he : centeredInitial R Φ n x = (fun ω : CoupledPath (Fin n → E) E ↦
      ∫ y, Φ y ∂((latent 0 ω : ProbabilityMeasure E) : Measure E)) -
      fun _ ↦ ∫ v, Φ v ∂R.opinion n x := rfl
  have h2 := condExp_sub hint (integrable_const (∫ v, Φ v ∂R.opinion n x)) (𝒢 k)
  rw [condExp_const (h.le k)] at h2
  rw [he]
  filter_upwards [h1, h2] with ω h1 h2
  rw [h2, Pi.sub_apply, ← h1]

variable (R ha)




theorem comp_residual_eq_zero_of_lower_boundary (n : ℕ) (hn : 1 ≤ n)
    [StandardBorelSpace (CoupledPath (Fin n → E) E)] (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    {𝒢 : ℕ → MeasurableSpace (CoupledPath (Fin n → E) E)}
    (h𝒢 : ReverseChain R ha n x Φ 𝒢)
    (hW :
      let q := R.opinion n x
      let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      W ^ 2 = R.featureLoss Φ n x) :
    featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
      ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
        featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) = 0 := by
  have hi : MemLp Φ 2 (R.opinion n x) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hmono := monotonePairs_of_lower_boundary R ha n hn x hΦ hi hW
  have hΓ := monotonePairs_iUnion_support 𝒢 h𝒢.le (memLp_centeredInitial R ha n x hi)
    (memLp_centeredTerminal R ha n x hi)
    (fun k ↦ (h𝒢.centeredTerminal_measurable k).stronglyMeasurable.aestronglyMeasurable)
    (h𝒢.ae_eq_condExp_centeredInitial hΦ hi) hmono
  exact comp_residual_eq_zero_of_markov R ha n hn x hΦ hb hΓ
    (fun k ↦ Set.subset_iUnion (fun i ↦ ((R.jointLaw ha n x).map
      fun ω : CoupledPath (Fin n → E) E ↦
        ((∫ y, Φ y ∂((latent i ω : ProbabilityMeasure E) : Measure E)) -
          ∫ v, Φ v ∂R.opinion n x, centeredTerminal R ha Φ n x ω)).support) k)
    fun k ↦ exists_kernel_of_condIndepFun R ha n x k (h𝒢.condIndepFun_step k)




theorem exists_projection_of_lower_boundary (n : ℕ) (hn : 1 ≤ n)
    [StandardBorelSpace (CoupledPath (Fin n → E) E)] (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    {𝒢 : ℕ → MeasurableSpace (CoupledPath (Fin n → E) E)}
    (h𝒢 : ReverseChain R ha n x Φ 𝒢)
    (hW :
      let q := R.opinion n x
      let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      W ^ 2 = R.featureLoss Φ n x) :
    ∃ (K : Submodule ℝ H) (_ : K.HasOrthogonalProjection), ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω) :=
  (featureCovariance_criterion R ha n x hΦ
    (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb))).1
    (comp_residual_eq_zero_of_lower_boundary R ha n hn x hΦ hb h𝒢 hW)




theorem lower_boundary_iff_comp_residual_eq_zero (n : ℕ) (hn : 1 ≤ n)
    [StandardBorelSpace (CoupledPath (Fin n → E) E)] (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    {𝒢 : ℕ → MeasurableSpace (CoupledPath (Fin n → E) E)}
    (h𝒢 : ReverseChain R ha n x Φ 𝒢) :
    (let q := R.opinion n x
     let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
     let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
     let L' := (stickLaw (a + n) (by positivity) q).map
       (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
     let W := Real.sqrt (quadraticTransportSq L L').toReal
     W ^ 2 = R.featureLoss Φ n x) ↔
      featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x) ∘L
        ((a + n + 1)⁻¹ • featureCovariance (R.opinion n x) Φ -
          featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) = 0 :=
  ⟨comp_residual_eq_zero_of_lower_boundary R ha n hn x hΦ hb h𝒢,
    lower_boundary_of_featureCovariance R ha n x hΦ
      (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb))⟩

end Rule

end CovarianceLoss.TransportRegion
