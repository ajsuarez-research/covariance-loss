import CovarianceLoss.EmpiricalContinuation

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

noncomputable def posteriorMean (n : ℕ) (x : Fin n → E) : Kernel (ℕ → E) E :=
  evaluation E ∘ₖ condDistrib (latent 0) observations (R.jointLaw ha n x)

instance posteriorMean_markov (n : ℕ) (x : Fin n → E) :
    IsMarkovKernel (R.posteriorMean ha n x) := by
  unfold posteriorMean
  infer_instance

theorem posteriorMean_barycenter (n : ℕ) (x : Fin n → E) :
    R.posteriorMean ha n x ∘ₘ continuation (R.future n) x = R.opinion n x := by
  rw [posteriorMean, ← Measure.comp_assoc, ← R.jointLaw_observations ha n x,
    condDistrib_comp_map measurable_observations.aemeasurable
      (measurable_latent 0).aemeasurable]
  have h : (R.jointLaw ha n x).map (latent 0) = R.latentKernel ha n 0 (start x) :=
    path_initial_latent (R.coupledStep ha n) (R.latentKernel ha n 0) x
  rw [h]
  apply mixture_eq_of_mean
  intro A hA
  have hg := R.latentKernel_mean ha n 0 (start x) A hA
  rw [R.future_zero] at hg
  exact hg

omit [StandardBorelSpace E] [Nonempty E] in
theorem observations_le (n : ℕ) :
    MeasurableSpace.comap (observations : CoupledPath (Fin n → E) E → ℕ → E) inferInstance ≤
      ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k := by
  let m := ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k
  have g : Measurable[m] (observations : CoupledPath (Fin n → E) E → ℕ → E) := by
    let _ : MeasurableSpace (CoupledPath (Fin n → E) E) := m
    refine Measurable.of_eval fun k ↦ ?_
    exact ((measurable_pi_apply (Fin.last k)).comp (measurable_snd.comp
      (adapted_history (H := Fin n → E) (S := ProbabilityMeasure E) (k + 1)))).mono
        (le_iSup (fun i ↦ observed (Fin n → E) E (ProbabilityMeasure E) i) (k + 1)) le_rfl
  exact g.comap_le

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Φ : E → H}

theorem posteriorMean_feature (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : Integrable Φ (R.opinion n x)) :
    ∀ᵐ y ∂continuation (R.future n) x, Integrable Φ (R.posteriorMean ha n x y) ∧
      R.terminalFeature Φ n x y = ∫ z, Φ z ∂R.posteriorMean ha n x y := by
  let μ := R.jointLaw ha n x
  let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
  let Y := (observations : CoupledPath (Fin n → E) E → ℕ → E)
  let V := fun p : ProbabilityMeasure E ↦ ∫ z, Φ z ∂(p : Measure E)
  let T := R.terminalFeature Φ n x
  let K := R.posteriorMean ha n x
  have hV : StronglyMeasurable V := hΦ.integral_kernel (κ := evaluation E)
  have hT : StronglyMeasurable T := R.stronglyMeasurable_terminalFeature hΦ n x
  have hY : Measurable Y := measurable_observations
  have hm : MeasurableSpace.comap Y inferInstance ≤ ⨆ i, ℱ i := observations_le n
  have hp : Integrable Φ (K ∘ₘ continuation (R.future n) x) := by
    rw [R.posteriorMean_barycenter ha n x]
    exact hi
  have haei := Measure.ae_integrable_of_integrable_comp hp
  refine haei.and ?_
  rw [← R.jointLaw_observations ha n x]
  apply (ae_map_iff hY.aemeasurable
    (measurableSet_eq_fun hT.measurable (hΦ.integral_kernel (κ := K)).measurable)).mpr
  have hai : ∀ᵐ ω ∂μ, Integrable Φ (K (Y ω)) := by
    rw [← R.jointLaw_observations ha n x] at haei
    exact ae_of_ae_map hY.aemeasurable haei
  obtain ⟨hv, _, _, _, _, _, h⟩ := R.jointLaw_integrable ha n x hΦ hi
  have hv' : Integrable (fun ω ↦ V (latent 0 ω)) μ := hv
  have he : T ∘ Y =ᵐ[μ] μ[fun ω ↦ V (latent 0 ω) | ⨆ i, ℱ i] := h
  have ht : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] (T ∘ Y) :=
    hT.comp_measurable (Measurable.of_comap_le le_rfl)
  have htm : Integrable (T ∘ Y) μ := integrable_condExp.congr he.symm
  have ht' : T ∘ Y =ᵐ[μ] μ[fun ω ↦ V (latent 0 ω) | MeasurableSpace.comap Y inferInstance] := by
    refine EventuallyEq.trans ?_ (condExp_condExp_of_le hm (iSup_le ℱ.le))
    rw [← condExp_of_stronglyMeasurable hY.comap_le ht htm]
    exact condExp_congr_ae he
  have hce := condExp_ae_eq_integral_condDistrib hY (measurable_latent 0).aemeasurable hV hv'
  filter_upwards [hai, ht'.trans hce] with ω hiω heω
  exact heω.trans (Kernel.integral_comp (κ := condDistrib (latent 0) Y μ)
    (η := evaluation E) hiω).symm

theorem posteriorMean_limits (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : Integrable Φ (R.opinion n x)) :
    ∀ᵐ y ∂continuation (R.future n) x,
      let q := R.posteriorMean ha n x y
      Integrable Φ q ∧
      Tendsto (fun k ↦ ∫ z, Φ z ∂R.future n k (withStart x k y)) atTop (𝓝 (∫ z, Φ z ∂q)) ∧
      ((∃ B, ∀ z, ‖Φ z‖ ≤ B) →
        Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, Φ (joinedPath x y i)) atTop
          (𝓝 (∫ z, Φ z ∂q)) ∧ empiricalFeature Φ (joinedPath x y) = ∫ z, Φ z ∂q) := by
  have hb : ∀ᵐ y ∂continuation (R.future n) x, (∃ B, ∀ z, ‖Φ z‖ ≤ B) →
      Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, Φ (joinedPath x y i)) atTop
        (𝓝 (R.terminalFeature Φ n x y)) := by
    by_cases hb : ∃ B, ∀ z, ‖Φ z‖ ≤ B
    · obtain ⟨_, hB⟩ := hb
      exact (R.ae_empirical_joined ha n x hΦ hB).mono fun _ hy _ ↦ hy
    · exact ae_of_all _ fun _ h ↦ (hb h).elim
  filter_upwards [R.tendsto_terminalFeature ha n x hΦ hi,
    R.posteriorMean_feature ha n x hΦ hi, hb] with y ht hy hy'
  dsimp only
  rw [← hy.2]
  exact ⟨hy.1, ht, fun h ↦ ⟨hy' h, empiricalFeature_eq (hy' h)⟩⟩

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] in
theorem posteriorMean_memLp (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    ∀ᵐ y ∂continuation (R.future n) x, MemLp Φ 2 (R.posteriorMean ha n x y) := by
  have h : Integrable (fun z ↦ ‖Φ z‖ ^ 2)
      (R.posteriorMean ha n x ∘ₘ continuation (R.future n) x) := by
    rw [R.posteriorMean_barycenter ha n x]
    exact hi.integrable_norm_pow (by decide : 2 ≠ 0)
  filter_upwards [Measure.ae_integrable_of_integrable_comp h] with y hy
  exact (memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).mpr hy

end CovarianceLoss.GaussianInterval.HarmonicRule
