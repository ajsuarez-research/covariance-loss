import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory

namespace Agreement.Probability

variable {X : Type*}

@[simp] def samplePrefix (n : ℕ) (ω : ℕ → X) : Fin n → X := fun i => ω i

def leftShift (ω : ℕ → X) (i : ℕ) := ω (i + 1)

variable [MeasurableSpace X]

theorem measurable_samplePrefix (n : ℕ) : Measurable (samplePrefix (X := X) n) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)

theorem infinitePi_map_prefix (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (samplePrefix n) = Measure.pi fun _ : Fin n => μ :=
  (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ)
    (Fin.val_injective (n := n))).trans (Measure.infinitePi_eq_pi _)

theorem measurable_leftShift : Measurable (leftShift (X := X)) :=
  Measurable.of_eval fun i => measurable_pi_apply (i + 1)

theorem measurePreserving_leftShift (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving leftShift (Measure.infinitePi fun _ : ℕ => μ)
      (Measure.infinitePi fun _ : ℕ => μ) :=
  ⟨measurable_leftShift, Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => μ) Nat.succ_injective⟩

def prefixFiltration (X : Type*) [MeasurableSpace X] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → X)) where
  seq n := MeasurableSpace.comap (samplePrefix n) inferInstance
  mono' m n h := by
    have hm : Measurable (fun (x : Fin n → X) (i : Fin m) => x (Fin.castLE h i)) :=
      Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE h i)
    exact (hm.comp (comap_measurable (samplePrefix n))).comap_le
  le' n := (measurable_samplePrefix n).comap_le

theorem measurePreserving_prefix_next (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun ω => (samplePrefix n ω, ω n)) (Measure.infinitePi fun _ : ℕ => μ)
      ((Measure.pi fun _ : Fin n => μ).prod μ) := by
  have h : MeasurePreserving (samplePrefix (n + 1)) (Measure.infinitePi fun _ : ℕ => μ)
      (Measure.pi fun _ : Fin (n + 1) => μ) :=
    ⟨measurable_samplePrefix _, infinitePi_map_prefix μ _⟩
  have he : (fun ω : ℕ → X => (samplePrefix n ω, ω n)) =
      Prod.swap ∘ (MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last n)) ∘
        samplePrefix (n + 1) := by
    funext ω
    refine Prod.ext (funext fun i => ?_) ?_
    · simp [Fin.init]
    · simp
  rw [he]
  exact Measure.measurePreserving_swap.comp
    ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)).comp h)

theorem iSup_prefixFiltration (X : Type*) [MeasurableSpace X] :
    (⨆ n, prefixFiltration X n) = (inferInstance : MeasurableSpace (ℕ → X)) := by
  refine le_antisymm (iSup_le (prefixFiltration X).le) (iSup_le fun i => ?_)
  exact le_iSup_of_le (i + 1) (MeasurableSpace.comap_le_comap_pi
    (g := fun j : Fin (i + 1) => fun ω : ℕ → X => ω j) (Fin.last i))

end Agreement.Probability
