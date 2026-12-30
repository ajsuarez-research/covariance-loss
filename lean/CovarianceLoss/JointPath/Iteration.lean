import CovarianceLoss.JointPath.Trajectory

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CovarianceLoss.JointPath

universe u v

variable {H E : Type u} {S : Type v} [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace S]
  [StandardBorelSpace E] [Nonempty E] [StandardBorelSpace S] [Nonempty S]
  {ρ : (k : ℕ) → Kernel (History H E k) (S × E × S)} [∀ k, IsMarkovKernel (ρ k)]
  {ν : (k : ℕ) → Kernel (History H E k) S} [∀ k, IsMarkovKernel (ν k)]
  {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
  (hν : ∀ k, (ρ k).fst = ν k)
  (hq : ∀ k, (ρ k).snd = q k ⊗ₖ (ν (k + 1)).comap append measurable_append)

include hν hq

theorem path_induction (h : H) (k : ℕ) :
    HasCondDistrib (latent k) (history k) (ν k) (pathLaw ρ (ν 0) h) ∧
    ∀ u : S → ℝ≥0∞, Measurable u → (∀ i, Barycentric (ρ i) u) →
      Projects (pathLaw ρ (ν 0) h) (fun ω ↦ (history k ω, latent k ω))
        (u ∘ latent 0) (u ∘ latent k) := by
  induction k with
  | zero => exact ⟨initial_conditional ρ (ν 0) h, fun _ _ _ _ _ ↦ rfl⟩
  | succ k ih =>
    have hs := path_step ρ (ν 0) h k
    obtain ⟨hc, _, hm⟩ := transition_law measurable_append (hν k) (hq k) ih.1 hs
    have he : (history (k + 1) : Path H E S → _) = fun ω ↦ append (history k ω, draw k ω) :=
      funext (history_succ k)
    rw [he]
    exact ⟨hm, fun u hu hb ↦
      transition_project measurable_append hu (hb k) (ih.2 u hu hb) hs hc⟩

theorem path_triple (h : H) (k : ℕ) :
    HasCondDistrib (fun ω ↦ (latent k ω, draw k ω, latent (k + 1) ω)) (history k)
      (ρ k) (pathLaw ρ (ν 0) h) :=
  (transition_law measurable_append (hν k) (hq k) (path_induction hν hq h k).1
    (path_step ρ (ν 0) h k)).1

theorem path_observation (h : H) (k : ℕ) :
    HasCondDistrib (draw k) (history k) (q k) (pathLaw ρ (ν 0) h) :=
  (transition_law measurable_append (hν k) (hq k) (path_induction hν hq h k).1
    (path_step ρ (ν 0) h k)).2.1

theorem path_projection (h : H) (k : ℕ) {u : S → ℝ≥0∞}
    (hu : Measurable u) (hb : ∀ i, Barycentric (ρ i) u) :
    Projects (pathLaw ρ (ν 0) h) (history k) (u ∘ latent 0)
      (fun ω ↦ ∫⁻ m, u m ∂ν k (history k ω)) := by
  intro f hf
  obtain ⟨hm, hp⟩ := path_induction hν hq h k
  refine (hp u hu hb (fun z ↦ f z.1) (by fun_prop)).trans ?_
  refine (test_conditional hm (f := fun z ↦ f z.1 * u z.2) (by fun_prop)).trans ?_
  simp_rw [lintegral_const_mul _ hu]

theorem path_setwise (h : H) (k : ℕ) (D : Kernel S E)
    (hmean : D ∘ₖ ν k = q k) {A : Set E} (hA : MeasurableSet A)
    (hb : ∀ i, Barycentric (ρ i) (fun s ↦ D s A)) :
    Projects (pathLaw ρ (ν 0) h) (history k) (fun ω ↦ D (latent 0 ω) A)
      (fun ω ↦ q k (history k ω) A) := by
  have hp := path_projection hν hq h k (D.measurable_coe hA) hb
  rw [← hmean]
  simp only [Kernel.comp_apply', hA]
  exact hp

end CovarianceLoss.JointPath
