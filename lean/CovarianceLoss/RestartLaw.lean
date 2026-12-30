import CovarianceLoss.ContinuationPrefix

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)

theorem restart_prefix {n m : ℕ} (h : n ≤ m) (x : Fin n → E) (k : ℕ) :
    let μ := R.specifiedContinuation n x
    (R.specifiedContinuation m ∘ₘ μ.map (samplePrefix m)).map (samplePrefix (m + k)) =
      μ.map (samplePrefix (m + k)) := by
  intro μ
  induction k with
  | zero =>
    rw [Nat.add_zero, Measure.map_bind (R.specifiedContinuation m).aemeasurable
      (measurable_samplePrefix m).aemeasurable]
    simp_rw [R.specifiedPrefix_start]
    exact Measure.bind_dirac
  | succ k ih =>
    have hs : μ.map (samplePrefix (m + k + 1)) =
        R.opinionStep (m + k) ∘ₘ μ.map (samplePrefix (m + k)) := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (h.trans (Nat.le_add_right m k))
      rw [hj]
      exact R.specifiedPrefix_step n j x
    rw [← Nat.add_assoc, hs, ← ih, Measure.map_comp _ _ (measurable_samplePrefix (m + k + 1)),
      Measure.map_comp _ _ (measurable_samplePrefix (m + k)), Measure.comp_assoc]
    apply Measure.comp_congr
    exact ae_of_all _ fun z ↦ by
      rw [Kernel.map_apply _ (measurable_samplePrefix _), Kernel.comp_apply,
        Kernel.map_apply _ (measurable_samplePrefix _)]
      exact R.specifiedPrefix_step m k z

theorem restart_mixture {n m : ℕ} (h : n ≤ m) (x : Fin n → E) :
    let μ := R.specifiedContinuation n x
    R.specifiedContinuation m ∘ₘ μ.map (samplePrefix m) = μ := by
  intro μ
  let p := fun I : Finset ℕ ↦ μ.map I.restrict
  have hp (I : Finset ℕ) : IsFiniteMeasure (p I) := by unfold p; infer_instance
  have hl : IsProjectiveLimit (α := fun _ : ℕ ↦ E) μ p := fun _ ↦ rfl
  refine IsProjectiveLimit.unique ?_ hl
  intro I
  let k := I.sup id + 1
  let g : (Fin (m + k) → E) → (I → E) := fun z i ↦
    z ⟨i.val, lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property))
      (Nat.le_add_left k m)⟩
  have hg : Measurable g := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have he := congrArg (Measure.map g) (R.restart_prefix h x k)
  rw [Measure.map_map hg (measurable_samplePrefix _),
    Measure.map_map hg (measurable_samplePrefix _)] at he
  exact he

theorem restart_condDistrib {n m : ℕ} (h : n ≤ m) (x : Fin n → E) :
    HasCondDistrib id (samplePrefix m) (R.specifiedContinuation m)
      (R.specifiedContinuation n x) := by
  let f := fun y : ℕ → E ↦ (samplePrefix m y, y)
  have hf : Measurable f := (measurable_samplePrefix m).prodMk measurable_id
  refine ⟨hf.aemeasurable, ?_⟩
  change (R.specifiedContinuation n x).map f = _
  have he := congrArg (Measure.map f) (R.restart_mixture h x)
  rw [Measure.map_comp _ _ hf] at he
  rw [← he, Measure.compProd_eq_comp_prod]
  apply Measure.comp_congr
  refine ae_of_all _ fun z ↦ ?_
  have hz : Measurable (joinedPath z) :=
    (measurable_joinedPath m).comp measurable_prodMk_left
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    R.specifiedContinuation_apply, Measure.map_map hf hz, Measure.map_map measurable_prodMk_left hz]
  exact congrArg (fun g ↦ (continuation (R.future m) z).map g)
    (funext fun y ↦ Prod.ext (prefix_start m z y) rfl)

theorem occupation_restart [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
    {n m : ℕ} (h : n ≤ m) (x : Fin n → E) :
    HasCondDistrib R.occupation (samplePrefix m) (R.occupationPosterior m)
      (R.specifiedContinuation n x) :=
  (R.restart_condDistrib h x).comp_left R.measurable_occupation

end CovarianceLoss.GaussianInterval.HarmonicRule
