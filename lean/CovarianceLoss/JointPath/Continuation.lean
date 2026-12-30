import CovarianceLoss.JointPath.Conditional

open MeasureTheory ProbabilityTheory Preorder

namespace CovarianceLoss.JointPath

universe u v

variable {H E : Type u} {S : Type v} [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace S]

def observations (ω : Path H E S) (k : ℕ) := draw k ω

def withStart (h : H) (k : ℕ) (x : ℕ → E) : History H E k := (h, fun i ↦ x i)

def extendStart (h : H) (k : ℕ) (z : Finset.Iic k → E) : History H E (k + 1) :=
  (h, fun i ↦ z ⟨i.val, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩)

@[fun_prop] theorem measurable_observations : Measurable (observations : Path H E S → ℕ → E) :=
  Measurable.of_eval measurable_draw

@[fun_prop] theorem measurable_withStart (h : H) (k : ℕ) :
    Measurable (withStart h k : (ℕ → E) → _) :=
  measurable_const.prodMk (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)

@[fun_prop] theorem measurable_extendStart (h : H) (k : ℕ) :
    Measurable (extendStart h k : (Finset.Iic k → E) → _) :=
  measurable_const.prodMk (Measurable.of_eval fun _ ↦ measurable_pi_apply _)

omit [MeasurableSpace H] [MeasurableSpace E] in
theorem withStart_succ (h : H) (k : ℕ) (x : ℕ → E) :
    withStart h (k + 1) x = append (withStart h k x, x k) := by
  refine Prod.ext rfl (funext fun i ↦ ?_)
  cases i using Fin.lastCases with
  | last => simp only [append, Fin.snoc_last]; rfl
  | cast i => simp only [append, Fin.snoc_castSucc]; rfl

section Reference

variable (q : (k : ℕ) → Kernel (History H E k) E) [∀ k, IsMarkovKernel (q k)] (h : H)

noncomputable def continuation : Measure (ℕ → E) :=
  Kernel.trajMeasure (X := fun _ ↦ E) (q 0 (start h))
    (fun k ↦ (q (k + 1)).comap (extendStart h k) (measurable_extendStart h k))

instance continuation_probability : IsProbabilityMeasure (continuation q h) := by
  unfold continuation
  infer_instance

theorem withStart_zero :
    (continuation q h).map (withStart h 0) = Measure.dirac (start h) := by
  have he : (withStart h 0 : (ℕ → E) → _) = fun _ ↦ start h :=
    funext fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)
  rw [he, Measure.map_const, measure_univ, one_smul]

theorem continuation_draw (k : ℕ) :
    HasCondDistrib (fun x ↦ x k) (withStart h k) (q k) (continuation q h) := by
  cases k with
  | zero =>
    refine ⟨((measurable_withStart h 0).prodMk (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have he : (fun x : ℕ → E ↦ (withStart h 0 x, x 0)) =
        (Prod.mk (start h)) ∘ (fun x ↦ x 0) :=
      funext fun x ↦ Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl
    have heval : Measurable (fun x : ℕ → E ↦ x 0) := measurable_pi_apply _
    have hm : Measurable (Prod.mk (start h : History H E 0) : E → _) := measurable_prodMk_left
    rw [he, ← Measure.map_map hm heval,
      withStart_zero, Measure.dirac_compProd, continuation, initial_marginal]
  | succ k =>
    have hd : HasCondDistrib (fun x ↦ x (k + 1)) (frestrictLe k)
        ((q (k + 1)).comap (extendStart h k) (measurable_extendStart h k))
        (continuation q h) := by
      unfold continuation
      exact ⟨((measurable_frestrictLe k).prodMk (measurable_pi_apply _)).aemeasurable,
        Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm⟩
    exact hd.comp_right

end Reference

section Marginal

variable [StandardBorelSpace E] [Nonempty E] [StandardBorelSpace S] [Nonempty S]
  {ρ : (k : ℕ) → Kernel (History H E k) (S × E × S)} [∀ k, IsMarkovKernel (ρ k)]
  {ν : (k : ℕ) → Kernel (History H E k) S} [∀ k, IsMarkovKernel (ν k)]
  {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
  (hν : ∀ k, (ρ k).fst = ν k)
  (hq : ∀ k, (ρ k).snd = q k ⊗ₖ (ν (k + 1)).comap append measurable_append)

include hν hq

theorem history_marginal (h : H) (k : ℕ) :
    (pathLaw ρ (ν 0) h).map (history k) = (continuation q h).map (withStart h k) := by
  induction k with
  | zero => rw [path_initial_history, withStart_zero]
  | succ k ih =>
    have he : (history (k + 1) : Path H E S → _) =
        append ∘ (fun ω ↦ (history k ω, draw k ω)) := funext (history_succ k)
    have hf : (withStart h (k + 1) : (ℕ → E) → _) =
        append ∘ (fun x ↦ (withStart h k x, x k)) := funext (withStart_succ h k)
    rw [he, hf, ← Measure.map_map measurable_append
      ((measurable_history k).prodMk (measurable_draw k)),
      ← Measure.map_map measurable_append ((measurable_withStart h k).prodMk (measurable_pi_apply k)),
      (path_observation hν hq h k).map_eq, (continuation_draw q h k).map_eq, ih]

theorem continuation_marginal (h : H) :
    (pathLaw ρ (ν 0) h).map observations = continuation q h := by
  let p : (I : Finset ℕ) → Measure (I → E) := fun I ↦ (continuation q h).map I.restrict
  have hp : ∀ I, IsFiniteMeasure (p I) := fun I ↦ by unfold p; infer_instance
  have hl : IsProjectiveLimit (α := fun _ : ℕ ↦ E) (continuation q h) p := fun _ ↦ rfl
  refine IsProjectiveLimit.unique ?_ hl
  intro I
  let k := I.sup id + 1
  let g : History H E k → (I → E) := fun z i ↦
    z.2 ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have hg : Measurable g :=
    Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_snd
  have he := congrArg (Measure.map g) (history_marginal hν hq h k)
  rw [Measure.map_map hg (measurable_history k), Measure.map_map hg (measurable_withStart h k)] at he
  rw [Measure.map_map (by fun_prop) measurable_observations]
  exact he

end Marginal

end CovarianceLoss.JointPath
