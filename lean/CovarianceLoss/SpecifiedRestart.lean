import CovarianceLoss.GaussianInterval.ContinuationMoments
import CovarianceLoss.GaussianInterval.PolyaPosterior
import CovarianceLoss.JointPath.ExtensionByConditioning
import CovarianceLoss.RestartLaw

























open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.Interior CovarianceLoss.GaussianInterval

namespace CovarianceLoss.JointPath

universe u v

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]
  (q : (k : ℕ) → Kernel (History H E k) E) [∀ k, IsMarkovKernel (q k)] (h : H)



theorem isExtension_continuation :
    IsExtension (T := fun _ => E) (q 0 (start h))
      (fun k => (q (k + 1)).comap (extendStart h k) (measurable_extendStart h k))
      (continuation q h) :=
  isExtension_trajMeasure

end CovarianceLoss.JointPath

namespace CovarianceLoss.Interior

section Uniqueness

variable {E : Type*} [MeasurableSpace E] {ν ν' : Measure (ℕ → E)}
  {κ : ∀ m, Kernel (Fin m → E) E} {n : ℕ}

 
theorem DrawsFrom.map_samplePrefix_succ (h : DrawsFrom ν κ n) {m : ℕ} (hm : n ≤ m) :
    ν.map (samplePrefix (m + 1)) =
      (ν.map (samplePrefix m) ⊗ₘ κ m).map fun z => Fin.snoc (α := fun _ => E) z.1 z.2 := by
  have he : (samplePrefix (m + 1) : (ℕ → E) → _) =
      (fun z : (Fin m → E) × E => Fin.snoc (α := fun _ => E) z.1 z.2) ∘
        fun ω => (samplePrefix m ω, ω m) := funext (GaussianInterval.samplePrefix_succ m)
  rw [he, ← Measure.map_map (measurable_snoc m) (measurable_prefix_pair m), (h m hm).map_eq]



theorem DrawsFrom.eq [IsFiniteMeasure ν'] (h : DrawsFrom ν κ n) (h' : DrawsFrom ν' κ n)
    (hn : ν.map (samplePrefix n) = ν'.map (samplePrefix n)) : ν = ν' := by
  refine GaussianInterval.eq_of_map_samplePrefix fun k => ?_
  obtain hk | hk := le_total k n
  · have he : (samplePrefix k : (ℕ → E) → _) =
        (fun x : Fin n → E => fun i : Fin k => x (Fin.castLE hk i)) ∘ samplePrefix n := rfl
    have hm : Measurable fun x : Fin n → E => fun i : Fin k => x (Fin.castLE hk i) :=
      Measurable.of_eval fun i => measurable_pi_apply _
    rw [he, ← Measure.map_map hm (measurable_samplePrefix n),
      ← Measure.map_map hm (measurable_samplePrefix n), hn]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction j with
    | zero => exact hn
    | succ j ih =>
      rw [← Nat.add_assoc, h.map_samplePrefix_succ (Nat.le_add_right n j),
        h'.map_samplePrefix_succ (Nat.le_add_right n j), ih]

end Uniqueness

section MonotoneClass

variable {E : Type*} [MeasurableSpace E] {α : Type*} [MeasurableSpace α]




theorem measurable_of_measurable_prefix {μ : α → Measure (ℕ → E)}
    [∀ a, IsProbabilityMeasure (μ a)]
    (h : ∀ (k : ℕ) (S : Set (Fin k → E)), MeasurableSet S →
      Measurable fun a => μ a (samplePrefix k ⁻¹' S)) : Measurable μ := by
  refine measurable_of_measurable_cylinders (T := fun _ => E) fun I S hS => ?_
  let k := I.sup id + 1
  let g : (Fin k → E) → (I → E) := fun z i =>
    z ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have he : cylinder (α := fun _ : ℕ => E) I S = samplePrefix k ⁻¹' (g ⁻¹' S) := by
    ext ω
    rfl
  rw [he]
  exact h k _ (hg hS)

end MonotoneClass

end CovarianceLoss.Interior

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)



theorem eq_specifiedContinuation {n : ℕ} {x : Fin n → E} {ν : Measure (ℕ → E)}
    (hx : ν.map (samplePrefix n) = Measure.dirac x) (hν : DrawsFrom ν R.opinion n) :
    ν = R.specifiedContinuation n x :=
  hν.eq (R.drawsFrom_specifiedContinuation n x) (hx.trans (R.specifiedPrefix_start n x).symm)

theorem eq_specifiedContinuation_iff {n : ℕ} {x : Fin n → E} {ν : Measure (ℕ → E)} :
    ν = R.specifiedContinuation n x ↔
      ν.map (samplePrefix n) = Measure.dirac x ∧ DrawsFrom ν R.opinion n :=
  ⟨fun h => h ▸ ⟨R.specifiedPrefix_start n x, R.drawsFrom_specifiedContinuation n x⟩,
    fun h => R.eq_specifiedContinuation h.1 h.2⟩

 
theorem measurable_specifiedContinuation (n : ℕ) {B : Set (ℕ → E)} (hB : MeasurableSet B) :
    Measurable fun x : Fin n → E => R.specifiedContinuation n x B :=
  (R.specifiedContinuation n).measurable_coe hB



theorem condDistrib_ae_eq_specifiedContinuation (n : ℕ) :
    condDistrib id (samplePrefix n) R.workingLaw
      =ᵐ[R.workingLaw.map (samplePrefix n)] R.specifiedContinuation n :=
  (hasCondDistrib_iff_condDistrib_ae_eq (measurable_samplePrefix n).aemeasurable
    measurable_id.aemeasurable).1 (R.specifiedContinuation_condDistrib n)



theorem ae_eq_specifiedContinuation (n : ℕ) {κ : Kernel (Fin n → E) (ℕ → E)} [IsFiniteKernel κ]
    (h : HasCondDistrib id (samplePrefix n) κ R.workingLaw) :
    ∀ᵐ x ∂R.workingLaw.map (samplePrefix n), κ x = R.specifiedContinuation n x :=
  ((hasCondDistrib_iff_condDistrib_ae_eq (measurable_samplePrefix n).aemeasurable
    measurable_id.aemeasurable).1 h).symm.trans (R.condDistrib_ae_eq_specifiedContinuation n)

end CovarianceLoss.GaussianInterval.HarmonicRule
