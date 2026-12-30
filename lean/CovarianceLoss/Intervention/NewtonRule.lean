import CovarianceLoss.GaussianInterval.HarmonicRule
import CovarianceLoss.Intervention.PolicyRule
import Mathlib.Probability.Kernel.Disintegration.StandardBorel















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval
open scoped ENNReal

universe u

section SecondObservation

variable {X : Type*} {Θ E : Type u} [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace E]

 
noncomputable def observationLaw (F : Kernel Θ E) (H : Kernel X Θ) : Kernel X (E × Θ) :=
  (F ×ₖ Kernel.id) ∘ₖ H

theorem observationLaw_apply (F : Kernel Θ E) (H : Kernel X Θ) (x : X) :
    observationLaw F H x = (F ×ₖ Kernel.id) ∘ₘ H x := by
  rw [observationLaw, Kernel.comp_apply]

variable (F : Kernel Θ E) [IsMarkovKernel F] (H : Kernel X Θ)

 
theorem fst_observationLaw : (observationLaw F H).fst = F ∘ₖ H := by
  rw [observationLaw, Kernel.fst_comp, Kernel.fst_prod]

 
theorem map_swap_twoObservations (μ : Measure Θ) :
    ((F ×ₖ F) ∘ₘ μ).map Prod.swap = (F ×ₖ F) ∘ₘ μ := by
  rw [Measure.map_comp _ _ measurable_swap, Kernel.map_prod_swap]

variable [IsMarkovKernel H]

instance : IsMarkovKernel (observationLaw F H) := by
  unfold observationLaw
  infer_instance

variable [StandardBorelSpace Θ] [Nonempty Θ] [StandardBorelSpace E]

 
noncomputable def posteriorKernel : Kernel (X × E) Θ :=
  (observationLaw F H).condKernel

instance : IsMarkovKernel (posteriorKernel F H) := by
  unfold posteriorKernel
  infer_instance

 
theorem compProd_posteriorKernel : (F ∘ₖ H) ⊗ₖ posteriorKernel F H = observationLaw F H := by
  rw [← fst_observationLaw, posteriorKernel]
  exact (observationLaw F H).disintegrate _

theorem compProd_sectR_posteriorKernel (x : X) :
    (F ∘ₘ H x) ⊗ₘ (posteriorKernel F H).sectR x = (F ×ₖ Kernel.id) ∘ₘ H x := by
  rw [← observationLaw_apply, ← compProd_posteriorKernel, Kernel.compProd_apply_eq_compProd_sectR,
    Kernel.comp_apply]



noncomputable def secondKernel : Kernel (X × E) E :=
  F ∘ₖ posteriorKernel F H

instance : IsMarkovKernel (secondKernel F H) := by
  unfold secondKernel
  infer_instance



theorem compProd_secondKernel (x : X) :
    (F ∘ₘ H x) ⊗ₘ (secondKernel F H).sectR x = (F ×ₖ F) ∘ₘ H x := by
  have h1 : (secondKernel F H).sectR x = F ∘ₖ (posteriorKernel F H).sectR x := by
    ext y : 1
    rw [Kernel.sectR_apply, secondKernel, Kernel.comp_apply, Kernel.comp_apply,
      Kernel.sectR_apply]
  rw [h1, ← Measure.parallelComp_comp_compProd, compProd_sectR_posteriorKernel, Measure.comp_assoc,
    Kernel.parallelComp_comp_prod, Kernel.id_comp, Kernel.comp_id]

 
theorem secondKernel_invariant (x : X) :
    (secondKernel F H).sectR x ∘ₘ (F ∘ₘ H x) = F ∘ₘ H x := by
  rw [← Measure.snd_compProd, compProd_secondKernel, ← map_swap_twoObservations,
    Measure.snd_map_swap, ← compProd_secondKernel, Measure.fst_compProd]

end SecondObservation

section Recursion

variable {Θ E : Type u} [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace E]
  [StandardBorelSpace E] (F : Kernel Θ E) [IsMarkovKernel F] (H₀ : Measure Θ)
  [IsProbabilityMeasure H₀] {a : ℝ}

 
noncomputable def newtonState (ha : 0 ≤ a) : ∀ n, {κ : Kernel (Fin n → E) Θ // IsMarkovKernel κ}
  | 0 => ⟨Kernel.const _ H₀, inferInstance⟩
  | n + 1 =>
    have := (newtonState ha n).2
    ⟨blend (fun _ => (a + n + 1)⁻¹) measurable_const
      ((newtonState ha n).1.comap (fun x => (Fin.init x : Fin n → E)) (Policy.measurable_init n))
      ((posteriorKernel F (newtonState ha n).1).comap
        (fun x => ((Fin.init x : Fin n → E), x (Fin.last n)))
        ((Policy.measurable_init n).prodMk (measurable_pi_apply _))),
      isMarkovKernel_blend _ (fun _ => (Policy.gain_mem ha n).1)
        (fun _ => (Policy.gain_mem ha n).2) _ _⟩




noncomputable def newtonMixing (ha : 0 ≤ a) (n : ℕ) : Kernel (Fin n → E) Θ :=
  (newtonState F H₀ ha n).1

instance (ha : 0 ≤ a) (n : ℕ) : IsMarkovKernel (newtonMixing F H₀ ha n) :=
  (newtonState F H₀ ha n).2

theorem newtonMixing_zero (ha : 0 ≤ a) (x : Fin 0 → E) : newtonMixing F H₀ ha 0 x = H₀ :=
  rfl

theorem newtonMixing_succ (ha : 0 ≤ a) (n : ℕ) :
    newtonMixing F H₀ ha (n + 1) = blend (fun _ => (a + n + 1)⁻¹) measurable_const
      ((newtonMixing F H₀ ha n).comap (fun x => (Fin.init x : Fin n → E))
        (Policy.measurable_init n))
      ((posteriorKernel F (newtonMixing F H₀ ha n)).comap
        (fun x => ((Fin.init x : Fin n → E), x (Fin.last n)))
        ((Policy.measurable_init n).prodMk (measurable_pi_apply _))) :=
  rfl

theorem newtonMixing_snoc (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E) (y : E) :
    newtonMixing F H₀ ha (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      ENNReal.ofReal (1 - (a + n + 1)⁻¹) • newtonMixing F H₀ ha n x +
        ENNReal.ofReal (a + n + 1)⁻¹ • posteriorKernel F (newtonMixing F H₀ ha n) (x, y) := by
  rw [newtonMixing_succ, blend_apply, Kernel.comap_apply, Kernel.comap_apply, Fin.init_snoc,
    Fin.snoc_last]




noncomputable def newtonRule (ha : 0 ≤ a) : HarmonicRule E a where
  opinion n := F ∘ₖ newtonMixing F H₀ ha n
  smoothing n := secondKernel F (newtonMixing F H₀ ha n)
  markov_opinion _ := inferInstance
  markov_smoothing _ := inferInstance
  invariant n x := by
    rw [Kernel.comp_apply]
    exact secondKernel_invariant F _ x
  update n x y := by
    rw [Kernel.comp_apply, newtonMixing_snoc, Measure.comp_add, Measure.comp_smul,
      Measure.comp_smul, Kernel.comp_apply, secondKernel, Kernel.comp_apply]

theorem newtonRule_opinion (ha : 0 ≤ a) (n : ℕ) :
    (newtonRule F H₀ ha).opinion n = F ∘ₖ newtonMixing F H₀ ha n :=
  rfl

theorem newtonRule_smoothing (ha : 0 ≤ a) (n : ℕ) :
    (newtonRule F H₀ ha).smoothing n = secondKernel F (newtonMixing F H₀ ha n) :=
  rfl

end Recursion

end CovarianceLoss.Intervention
