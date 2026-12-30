import CovarianceLoss.OccupationPosterior

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)

omit [MeasurableSpace E] in
theorem prefix_joinedPath (n k : ℕ) (x : Fin n → E) (y : ℕ → E) :
    samplePrefix (n + k) (joinedPath x y) = Fin.append x (samplePrefix k y) := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left]
    simp [samplePrefix, joinedPath]
  · rw [Fin.append_right]
    exact joinedPath_tail x y j

omit [MeasurableSpace E] in
theorem prefix_start (n : ℕ) (x : Fin n → E) (y : ℕ → E) :
    samplePrefix n (joinedPath x y) = x := by
  funext i
  simp [samplePrefix, joinedPath]

def prefixStep (k : ℕ) (p : (Fin k → E) × E) : Fin (k + 1) → E :=
  Fin.snoc (α := fun _ ↦ E) p.1 p.2

theorem measurable_prefixStep (k : ℕ) : Measurable (prefixStep (E := E) k) := by
  have h : Measurable (fun p : (Fin k → E) × E ↦ ((p.2, p.1), p.2)) :=
    (measurable_snd.prodMk measurable_fst).prodMk measurable_snd
  exact measurable_snd.comp ((measurable_append (H := E) (E := E) (k := k)).comp h)

noncomputable def opinionStep (k : ℕ) : Kernel (Fin k → E) (Fin (k + 1) → E) :=
  (Kernel.id ×ₖ R.opinion k).map (prefixStep k)

variable [StandardBorelSpace E] [Nonempty E]

theorem specifiedPrefix_start (n : ℕ) (x : Fin n → E) :
    (R.specifiedContinuation n x).map (samplePrefix n) = Measure.dirac x := by
  have hm : Measurable (joinedPath x) :=
    (measurable_joinedPath n).comp measurable_prodMk_left
  rw [R.specifiedContinuation_apply, Measure.map_map (measurable_samplePrefix n) hm,
    show samplePrefix n ∘ joinedPath x = fun _ ↦ x from funext (prefix_start n x),
    Measure.map_const, measure_univ, one_smul]

theorem specifiedPrefix_step (n k : ℕ) (x : Fin n → E) :
    (R.specifiedContinuation n x).map (samplePrefix (n + k + 1)) =
      R.opinionStep (n + k) ∘ₘ (R.specifiedContinuation n x).map (samplePrefix (n + k)) := by
  let Q := R.future n
  let F := (samplePrefix (n + k) ∘ joinedPath x)
  have hm : Measurable (joinedPath x) :=
    (measurable_joinedPath n).comp measurable_prodMk_left
  have hF : Measurable F := (measurable_samplePrefix _).comp hm
  have h : HasCondDistrib (fun y ↦ y k) F (R.opinion (n + k)) (continuation Q x) := by
    have he : F = (fun z : History (Fin n → E) E k ↦ Fin.append z.1 z.2) ∘ withStart x k :=
      funext (prefix_joinedPath n k x)
    rw [he]
    exact (continuation_draw Q x k).comp_right
  have he : samplePrefix (n + k + 1) ∘ joinedPath x =
      prefixStep (n + k) ∘ (fun y ↦ (F y, y k)) := by
    funext y
    have hh := withStart_succ x k y
    change samplePrefix (n + (k + 1)) (joinedPath x y) =
      Fin.snoc (α := fun _ ↦ E) (samplePrefix (n + k) (joinedPath x y)) (y k)
    rw [prefix_joinedPath, prefix_joinedPath, ← Fin.append_snoc]
    exact congrArg (Fin.append x) (congrArg Prod.snd hh)
  rw [R.specifiedContinuation_apply, Measure.map_map (measurable_samplePrefix _) hm,
    Measure.map_map (measurable_samplePrefix _) hm, he,
    ← Measure.map_map (measurable_prefixStep _) (hF.prodMk (measurable_pi_apply k)),
    h.map_eq, Measure.compProd_eq_comp_prod, Measure.map_comp _ _ (measurable_prefixStep _)]
  rfl

noncomputable def workingLaw : Measure (ℕ → E) := R.specifiedContinuation 0 Fin.elim0

instance workingLaw_probability : IsProbabilityMeasure R.workingLaw := by
  unfold workingLaw
  infer_instance

theorem workingPrefix_step (k : ℕ) :
    R.workingLaw.map (samplePrefix (k + 1)) =
      R.opinionStep k ∘ₘ R.workingLaw.map (samplePrefix k) := by
  have h := R.specifiedPrefix_step 0 k Fin.elim0
  exact Eq.mp (congrArg (fun j ↦ R.workingLaw.map (samplePrefix (j + 1)) =
    R.opinionStep j ∘ₘ R.workingLaw.map (samplePrefix j)) (Nat.zero_add k)) h

theorem mixedPrefix (n k : ℕ) :
    (R.specifiedContinuation n ∘ₘ R.workingLaw.map (samplePrefix n)).map (samplePrefix (n + k)) =
      R.workingLaw.map (samplePrefix (n + k)) := by
  induction k with
  | zero =>
    rw [Nat.add_zero, Measure.map_bind (R.specifiedContinuation n).aemeasurable
      (measurable_samplePrefix n).aemeasurable]
    simp_rw [R.specifiedPrefix_start]
    exact Measure.bind_dirac
  | succ k ih =>
    rw [← Nat.add_assoc, R.workingPrefix_step (n + k), ← ih,
      Measure.map_comp _ _ (measurable_samplePrefix (n + k + 1)),
      Measure.map_comp _ _ (measurable_samplePrefix (n + k)), Measure.comp_assoc]
    apply Measure.comp_congr
    exact ae_of_all _ fun x ↦ by
      rw [Kernel.map_apply _ (measurable_samplePrefix _), Kernel.comp_apply,
        Kernel.map_apply _ (measurable_samplePrefix _)]
      exact R.specifiedPrefix_step n k x

theorem continuation_mixture (n : ℕ) :
    R.specifiedContinuation n ∘ₘ R.workingLaw.map (samplePrefix n) = R.workingLaw := by
  let p := fun I : Finset ℕ ↦ R.workingLaw.map I.restrict
  have hp (I : Finset ℕ) : IsFiniteMeasure (p I) := by unfold p; infer_instance
  have hl : IsProjectiveLimit (α := fun _ : ℕ ↦ E) R.workingLaw p := fun _ ↦ rfl
  refine IsProjectiveLimit.unique ?_ hl
  intro I
  let k := I.sup id + 1
  let g : (Fin (n + k) → E) → (I → E) := fun z i ↦
    z ⟨i.val, lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property))
      (Nat.le_add_left k n)⟩
  have hg : Measurable g := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have he := congrArg (Measure.map g) (R.mixedPrefix n k)
  rw [Measure.map_map hg (measurable_samplePrefix _),
    Measure.map_map hg (measurable_samplePrefix _)] at he
  exact he

theorem specifiedContinuation_condDistrib (n : ℕ) :
    HasCondDistrib id (samplePrefix n) (R.specifiedContinuation n) R.workingLaw := by
  let f := fun y : ℕ → E ↦ (samplePrefix n y, y)
  have hf : Measurable f := (measurable_samplePrefix n).prodMk measurable_id
  refine ⟨hf.aemeasurable, ?_⟩
  change R.workingLaw.map f = _
  have he := congrArg (Measure.map f) (R.continuation_mixture n)
  rw [Measure.map_comp _ _ hf] at he
  rw [← he, Measure.compProd_eq_comp_prod]
  apply Measure.comp_congr
  refine ae_of_all _ fun x ↦ ?_
  have hx : Measurable (joinedPath x) :=
    (measurable_joinedPath n).comp measurable_prodMk_left
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    R.specifiedContinuation_apply, Measure.map_map hf hx,
    Measure.map_map measurable_prodMk_left hx]
  exact congrArg (fun g ↦ (continuation (R.future n) x).map g)
    (funext fun y ↦ Prod.ext (prefix_start n x y) rfl)

theorem workingLaw_predicts (n : ℕ) :
    HasCondDistrib (fun y ↦ y n) (samplePrefix n) (R.opinion n) R.workingLaw := by
  have h := (R.specifiedContinuation_condDistrib n).comp_left (measurable_pi_apply n)
  suffices (R.specifiedContinuation n).map (fun y ↦ y n) = R.opinion n by
    rw [this] at h
    exact h
  ext x : 1
  have hx : Measurable (joinedPath x) :=
    (measurable_joinedPath n).comp measurable_prodMk_left
  have he : (fun y ↦ y n) ∘ joinedPath x = fun y ↦ y 0 := by
    funext y
    exact joinedPath_tail x y 0
  rw [Kernel.map_apply _ (measurable_pi_apply n), R.specifiedContinuation_apply,
    Measure.map_map (measurable_pi_apply n) hx, he, continuation,
    initial_marginal, R.future_zero]

theorem occupationPosterior_condDistrib [TopologicalSpace E] [PolishSpace E] [BorelSpace E] (n : ℕ) :
    HasCondDistrib R.occupation (samplePrefix n) (R.occupationPosterior n) R.workingLaw :=
  (R.specifiedContinuation_condDistrib n).comp_left R.measurable_occupation

end CovarianceLoss.GaussianInterval.HarmonicRule
