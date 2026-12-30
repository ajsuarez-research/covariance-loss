import CovarianceLoss.JointPath.Coupling

open MeasureTheory ProbabilityTheory Preorder CovarianceLoss.Dirichlet
open scoped ENNReal

namespace CovarianceLoss.JointPath

universe u v

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]
  [StandardBorelSpace E] [Nonempty E]

section Kernel

variable {S : Type v} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  (ρ : (k : ℕ) → Kernel (History H E k) (S × E × S)) [∀ k, IsMarkovKernel (ρ k)]

theorem shifted_path_step (ν₀ : Kernel (History H E 0) S) [IsMarkovKernel ν₀]
    (h : H) {j k : ℕ} (hjk : j ≤ k) :
    HasCondDistrib (fun ω ↦ (draw k ω, latent (k + 1) ω))
      (fun ω ↦ ((history k ω, latent k ω), latent j ω))
      ((ρ k).condKernel.comap (Prod.fst : (History H E k × S) × S → History H E k × S)
        (by fun_prop)) (pathLaw ρ ν₀ h) := by
  let f : Prefix H E S k → (History H E k × S) × S :=
    fun z ↦ ((summary k z).1, (z ⟨j, Finset.mem_Iic.mpr hjk⟩).2)
  have hf : Measurable f := (measurable_summary k).fst.prodMk (measurable_pi_apply _).snd
  let K := (ρ k).condKernel.comap (Prod.fst : (History H E k × S) × S → History H E k × S)
    (by fun_prop)
  have hs : HasCondDistrib (fun ω ↦ ω (k + 1)) (frestrictLe k) (K.comap f hf)
      (pathLaw ρ ν₀ h) := by
    change HasCondDistrib _ _ (step ρ k) _
    rw [pathLaw_apply]
    exact ⟨((measurable_frestrictLe k).prodMk (measurable_pi_apply _)).aemeasurable,
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm⟩
  exact HasCondDistrib.comp_right hs

variable {ρ}
  {ν : (k : ℕ) → Kernel (History H E k) S} [∀ k, IsMarkovKernel (ν k)]
  {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
  (hν : ∀ k, (ρ k).fst = ν k)
  (hq : ∀ k, (ρ k).snd = q k ⊗ₖ (ν (k + 1)).comap append measurable_append)

include hν hq

theorem shifted_projects (h : H) {j k : ℕ} (hjk : j ≤ k) {u : S → ℝ≥0∞}
    (hu : Measurable u) (hb : ∀ i, j ≤ i → i < k → Barycentric (ρ i) u) :
    Projects (pathLaw ρ (ν 0) h) (fun ω ↦ (history k ω, latent k ω))
      (u ∘ latent j) (u ∘ latent k) := by
  induction k, hjk using Nat.le_induction with
  | base => exact fun _ _ ↦ rfl
  | succ k hjk ih =>
    have he : (history (k + 1) : Path H E S → _) = fun ω ↦ append (history k ω, draw k ω) :=
      funext (history_succ k)
    rw [he]
    exact transition_project measurable_append hu (hb k hjk (Nat.lt_succ_self k))
      (ih fun i hji hik ↦ hb i hji (Nat.lt_succ_of_lt hik))
      (shifted_path_step ρ (ν 0) h hjk) (path_triple hν hq h k)

theorem shifted_latent_projection (h : H) {j k : ℕ} (hjk : j ≤ k)
    (D : Kernel S E) [IsMarkovKernel D] {A : Set E} (hA : MeasurableSet A)
    (hb : ∀ i, j ≤ i → i < k → Barycentric (ρ i) (fun s ↦ D s A)) :
    let P := pathLaw ρ (ν 0) h
    let X := fun ω : Path H E S ↦ (history k ω, latent k ω)
    (fun ω ↦ (D (latent k ω) A).toReal) =ᵐ[P]
      P[fun ω ↦ (D (latent j ω) A).toReal | MeasurableSpace.comap X inferInstance] := by
  intro P X
  have hu := D.measurable_coe hA
  exact Projects.condExp (P := P) (X := X) (U := fun ω ↦ D (latent j ω) A)
    (v := fun z ↦ D z.2 A) (shifted_projects hν hq h hjk hu hb)
    ((measurable_history k).prodMk (measurable_latent k))
    (hu.comp (measurable_latent j)) (hu.comp measurable_snd)
    (fun ω ↦ prob_le_one D A (latent j ω)) (fun z ↦ prob_le_one D A z.2)

theorem shifted_setwise_projection (h : H) {j k : ℕ} (hjk : j ≤ k)
    (D : Kernel S E) [IsMarkovKernel D] (hmean : D ∘ₖ ν k = q k)
    {A : Set E} (hA : MeasurableSet A)
    (hb : ∀ i, j ≤ i → i < k → Barycentric (ρ i) (fun s ↦ D s A)) :
    let P := pathLaw ρ (ν 0) h
    (fun ω ↦ (q k (history k ω) A).toReal) =ᵐ[P]
      P[fun ω ↦ (D (latent j ω) A).toReal | observed H E S k] := by
  intro P
  have hu := D.measurable_coe hA
  refine Projects.condExp (P := P) (v := fun x ↦ q k x A) ?_ (measurable_history k)
    (hu.comp (measurable_latent j)) ((q k).measurable_coe hA)
    (fun ω ↦ prob_le_one D A (latent j ω)) (prob_le_one (q k) A)
  intro f hf
  have hp := shifted_projects hν hq h hjk hu hb
  refine (hp (fun z ↦ f z.1) (hf.comp measurable_fst)).trans ?_
  refine (test_conditional (path_induction hν hq h k).1
    (f := fun z ↦ f z.1 * D z.2 A) ((hf.comp measurable_fst).mul (hu.comp measurable_snd))).trans ?_
  simp only [P, ← hmean, Function.comp_apply, Kernel.comp_apply' _ _ _ hA, lintegral_const_mul _ hu]

end Kernel

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

variable {ρ : (k : ℕ) → Kernel (History H E k) (Triple E)} [∀ k, IsMarkovKernel (ρ k)]
  {ν : (k : ℕ) → Kernel (History H E k) (ProbabilityMeasure E)} [∀ k, IsMarkovKernel (ν k)]
  {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
  (hν : ∀ k, (ρ k).fst = ν k)
  (hq : ∀ k, (ρ k).snd = q k ⊗ₖ (ν (k + 1)).comap append measurable_append)
  (hb : ∀ k, OneStepMean (ρ k))

include hν hq hb

theorem shifted_latent_coupling (h : H) (j : ℕ) :
    let P := coupling ρ (ν 0) h
    ∀ k, j ≤ k → ∀ A, MeasurableSet A →
      let X := fun ω : CoupledPath H E ↦ (history k ω, latent k ω)
      (fun ω ↦ (ProbabilityMeasure.toMeasure (latent k ω) A).toReal) =ᵐ[P]
        P[fun ω ↦ (ProbabilityMeasure.toMeasure (latent j ω) A).toReal |
          MeasurableSpace.comap X inferInstance] := by
  intro P k hjk A hA
  exact shifted_latent_projection hν hq h hjk (evaluation E) hA
    (fun i _ _ ↦ (hb i).barycentric hA)

theorem shifted_path_coupling (n : ℕ) (h : H)
    (hmean : ∀ k x A, MeasurableSet A →
      (∫ p, ((p : Measure E) A).toReal ∂ν k x) = (q k x A).toReal) (j : ℕ) :
    let P := coupling ρ (ν 0) h
    let ℱ := observed H E (ProbabilityMeasure E)
    ∀ k, j ≤ k → ∀ A, MeasurableSet A →
      (fun ω ↦ (forecasts n q (n + k) ω A).toReal) =ᵐ[P]
        P[fun ω ↦ (ProbabilityMeasure.toMeasure (latent j ω) A).toReal | ℱ k] := by
  intro P ℱ k hjk A hA
  simp only [forecasts_apply]
  exact shifted_setwise_projection hν hq h hjk (evaluation E) (mixture_mean (hmean k)) hA
    (fun i _ _ ↦ (hb i).barycentric hA)

end CovarianceLoss.JointPath
