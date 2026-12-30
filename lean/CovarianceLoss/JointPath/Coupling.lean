import CovarianceLoss.JointPath.OneStep

open MeasureTheory ProbabilityTheory CovarianceLoss.Dirichlet

namespace CovarianceLoss.JointPath

universe u

abbrev CoupledPath (H E : Type u) [MeasurableSpace E] := Path H E (ProbabilityMeasure E)

theorem law_nonempty (E : Type*) [MeasurableSpace E] [Nonempty E] :
    Nonempty (ProbabilityMeasure E) :=
  ⟨(Measure.dirac (Classical.arbitrary E)).toProbabilityMeasure⟩

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]

noncomputable def initialMeasure (H E : Type u) [MeasurableSpace H] [MeasurableSpace E] :
    Kernel (CoupledPath H E) E :=
  (evaluation E).comap (latent 0) (measurable_latent 0)

instance initialMeasure_markov : IsMarkovKernel (initialMeasure H E) := by
  unfold initialMeasure
  infer_instance

noncomputable def forecasts (n : ℕ) (q : (k : ℕ) → Kernel (History H E k) E)
    (i : ℕ) : Kernel (CoupledPath H E) E :=
  (q (i - n)).comap (history (i - n)) (measurable_history (i - n))

instance forecasts_markov (n : ℕ) (q : (k : ℕ) → Kernel (History H E k) E)
    [∀ k, IsMarkovKernel (q k)] (i : ℕ) : IsMarkovKernel (forecasts n q i) := by
  unfold forecasts
  infer_instance

def sample (n i : ℕ) : CoupledPath H E → E := draw (i - (n + 1))

theorem forecasts_apply (n : ℕ) (q : (k : ℕ) → Kernel (History H E k) E)
    (k : ℕ) (ω : CoupledPath H E) : forecasts n q (n + k) ω = q k (history k ω) := by
  rw [forecasts, Kernel.comap_apply, Nat.add_sub_cancel_left]

omit [MeasurableSpace H] in
theorem sample_apply (n k : ℕ) : (sample n (n + k + 1) : CoupledPath H E → E) = draw k := by
  simp only [sample, Nat.succ_sub_succ_eq_sub, Nat.add_sub_cancel_left]

variable [StandardBorelSpace E] [Nonempty E]
  (ρ : (k : ℕ) → Kernel (History H E k) (Triple E)) [∀ k, IsMarkovKernel (ρ k)]
  (ν₀ : Kernel (History H E 0) (ProbabilityMeasure E)) [IsMarkovKernel ν₀]

noncomputable def coupling : Kernel H (CoupledPath H E) := pathLaw ρ ν₀

instance coupling_markov : IsMarkovKernel (coupling ρ ν₀) := by
  unfold coupling
  infer_instance

theorem initialMeasure_law (h : H) :
    (coupling ρ ν₀ h).map (initialMeasure H E) =
      (ν₀ (start h)).map (fun p : ProbabilityMeasure E ↦ (p : Measure E)) := by
  change (pathLaw ρ ν₀ h).map (ProbabilityMeasure.toMeasure ∘ latent 0) = _
  have hm : Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure E → Measure E) :=
    measurable_subtypeVal
  rw [← Measure.map_map hm (measurable_latent 0), path_initial_latent]

theorem fixed_start [MeasurableSingletonClass H] (h : H) :
    ∀ᵐ ω ∂coupling ρ ν₀ h, history 0 ω = start h := by
  refine ae_of_ae_map (measurable_history 0).aemeasurable
    (p := fun x ↦ x = start h) ?_
  rw [coupling, path_initial_history, ae_dirac_eq]
  exact Filter.eventually_pure.mpr rfl

variable {ρ}
  {ν : (k : ℕ) → Kernel (History H E k) (ProbabilityMeasure E)} [∀ k, IsMarkovKernel (ν k)]
  {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
  (hν : ∀ k, (ρ k).fst = ν k)
  (hq : ∀ k, (ρ k).snd = q k ⊗ₖ (ν (k + 1)).comap append measurable_append)
  (hb : ∀ k, OneStepMean (ρ k))

include hν hq hb

theorem latent_coupling (h : H) (k : ℕ) :
    let P := coupling ρ (ν 0) h
    let ℱ := observed H E (ProbabilityMeasure E)
    let X := fun ω : CoupledPath H E ↦ (history k ω, latent k ω)
    (∀ᵐ ω ∂P, @condDistrib _ _ _ _ _ _ _ (ℱ k) (latent k) id P _ ω = ν k (history k ω)) ∧
    ∀ A, MeasurableSet A →
      (fun ω ↦ (ProbabilityMeasure.toMeasure (latent k ω) A).toReal) =ᵐ[P]
        P[fun ω ↦ (ProbabilityMeasure.toMeasure (latent 0 ω) A).toReal | MeasurableSpace.comap X inferInstance] := by
  intro P ℱ X
  exact ⟨latent_law hν hq h k,
    fun A hA ↦ latent_projection hν hq h k (evaluation E) hA (fun i ↦ (hb i).barycentric hA)⟩

theorem path_coupling [MeasurableSingletonClass H] (n : ℕ) (h : H)
    (hmean : ∀ k x A, MeasurableSet A →
      (∫ p, ((p : Measure E) A).toReal ∂ν k x) = (q k x A).toReal) :
    let P := coupling ρ (ν 0) h
    let ℱ := observed H E (ProbabilityMeasure E)
    let Q := forecasts n q
    let Y := (sample n : ℕ → CoupledPath H E → E)
    let M := initialMeasure H E
    P.map observations = continuation q h ∧
    P.map (latent 0) = ν 0 (start h) ∧
    (∀ᵐ ω ∂P, Q n ω = q 0 (start h)) ∧
    (∀ k, Measurable[ℱ k] (fun ω ↦ Q (n + k) ω)) ∧
    (∀ k, AEMeasurable (Y (n + k + 1)) P) ∧
    (∀ k, ∀ᵐ ω ∂P, @condDistrib _ _ E _ _ _ _ (ℱ k) (Y (n + k + 1)) id P _ ω = Q (n + k) ω) ∧
    (∀ k A, MeasurableSet A →
      (fun ω ↦ (Q (n + k) ω A).toReal) =ᵐ[P] P[fun ω ↦ (M ω A).toReal | ℱ k]) := by
  intro P ℱ Q Y M
  refine ⟨continuation_marginal hν hq h, path_initial_latent ρ (ν 0) h, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [fixed_start ρ (ν 0) h] with ω hω
    exact (forecasts_apply n q 0 ω).trans (congrArg (q 0) hω)
  · intro k
    simp only [Q, forecasts_apply]
    exact (q k).measurable.comp (adapted_history k)
  · intro k
    rw [show Y (n + k + 1) = draw k from sample_apply n k]
    exact (measurable_draw k).aemeasurable
  · intro k
    simp only [Q, Y, sample_apply, forecasts_apply]
    exact observation_law hν hq h k
  · intro k A hA
    simp only [Q, forecasts_apply]
    exact setwise_projection hν hq h k (evaluation E) (mixture_mean (hmean k)) hA
      (fun i ↦ (hb i).barycentric hA)

end CovarianceLoss.JointPath
