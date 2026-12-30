import CovarianceLoss.GaussianInterval.FreezeRule
import CovarianceLoss.GaussianInterval.RepeatTrigger











namespace CovarianceLoss.BoundedShifts

open CovarianceLoss.GaussianInterval
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u

section Event

variable {E : Type u} {G : ∀ n, Set (Fin n → E)} {n : ℕ} {x : Fin n → E}

 
def active (G : ∀ n, Set (Fin n → E)) : ∀ n, Set (Fin n → E)
  | 0 => G 0
  | n + 1 => {x | (Function.Injective x ∧ x ∈ G (n + 1)) ∨
      (¬Function.Injective x ∧ initHistory n x ∈ active G n)}

theorem mem_active_of_injective (hx : Function.Injective x) : x ∈ active G n ↔ x ∈ G n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (Function.Injective x ∧ x ∈ G (n + 1)) ∨ (¬Function.Injective x ∧ _) ↔ _
    simp only [hx, true_and, not_true_eq_false, false_and, or_false]

 
theorem mem_active_snoc_of_repeated {y : E}
    (h : ¬Function.Injective (Fin.snoc (α := fun _ => E) x y)) :
    Fin.snoc (α := fun _ => E) x y ∈ active G (n + 1) ↔ x ∈ active G n := by
  change (Function.Injective _ ∧ _) ∨ (¬Function.Injective _ ∧ initHistory n _ ∈ active G n) ↔ _
  rw [initHistory_snoc]
  simp only [h, false_and, not_false_eq_true, true_and, false_or]

 
theorem not_injective_snoc_of_mem {y : E} (hy : y ∈ range x) :
    ¬Function.Injective (Fin.snoc (α := fun _ => E) x y) := fun h =>
  (Fin.snoc_injective_iff.1 h).2 hy

theorem not_injective_append (hx : ¬Function.Injective x) {k : ℕ} (z : Fin k → E) :
    ¬Function.Injective (Fin.append x z) := fun h => hx fun i j hij =>
  Fin.castAdd_injective n k (h (by rwa [Fin.append_left, Fin.append_left]))

 
theorem mem_active_append_of_repeated (hx : ¬Function.Injective x) {k : ℕ} (z : Fin k → E) :
    Fin.append x z ∈ active G (n + k) ↔ x ∈ active G n := by
  induction k with
  | zero =>
    rw [Subsingleton.elim z Fin.elim0, Fin.append_elim0]
    rfl
  | succ k ih =>
    have h1 : Fin.append x z = Fin.snoc (α := fun _ => E) (Fin.append x (Fin.init z))
        (z (Fin.last k)) := by
      rw [← Fin.append_snoc, Fin.snoc_init_self]
    have h2 := not_injective_append hx z
    rw [h1] at h2 ⊢
    exact (mem_active_snoc_of_repeated h2).trans (ih _)

theorem measurableSet_active [MeasurableSpace E] [MeasurableEq E]
    (hG : ∀ n, MeasurableSet (G n)) : ∀ n, MeasurableSet (active G n)
  | 0 => hG 0
  | n + 1 => by
    have h1 : MeasurableSet {x : Fin (n + 1) → E | ¬Function.Injective x} :=
      measurableSet_repeated (E := E) (n + 1)
    have h2 : MeasurableSet {x : Fin (n + 1) → E | Function.Injective x} := by
      simpa only [compl_ofPred, not_not] using h1.compl
    exact (h2.inter (hG (n + 1))).union
      (h1.inter (measurable_initHistory n (measurableSet_active hG n)))

end Event

section Rule

variable {E : Type u} [MeasurableSpace E] [MeasurableEq E] {a : ℝ} (A B : HarmonicRule E a)
  (hAB : ∀ n (x : Fin n → E), Function.Injective x → A.opinion n x = B.opinion n x)
  {G : ∀ n, Set (Fin n → E)} (hG : ∀ n, MeasurableSet (G n)) {n : ℕ} {x : Fin n → E}

open Classical in
 
noncomputable def switchOpinion (n : ℕ) : Kernel (Fin n → E) E :=
  Kernel.piecewise (measurableSet_active hG n) (A.opinion n) (B.opinion n)

open Classical in
 
noncomputable def switchSmoothing (n : ℕ) : Kernel ((Fin n → E) × E) E :=
  Kernel.piecewise (measurable_fst (measurableSet_active hG n)) (A.smoothing n) (B.smoothing n)

theorem switchOpinion_of_mem (hx : x ∈ active G n) :
    switchOpinion A B hG n x = A.opinion n x := by
  classical
  rw [switchOpinion, Kernel.piecewise_apply]
  exact ite_eq_left hx

theorem switchOpinion_of_notMem (hx : x ∉ active G n) :
    switchOpinion A B hG n x = B.opinion n x := by
  classical
  rw [switchOpinion, Kernel.piecewise_apply]
  exact ite_eq_right hx

theorem switchSmoothing_of_mem (hx : x ∈ active G n) (y : E) :
    switchSmoothing A B hG n (x, y) = A.smoothing n (x, y) := by
  classical
  rw [switchSmoothing, Kernel.piecewise_apply]
  exact ite_eq_left hx

theorem switchSmoothing_of_notMem (hx : x ∉ active G n) (y : E) :
    switchSmoothing A B hG n (x, y) = B.smoothing n (x, y) := by
  classical
  rw [switchSmoothing, Kernel.piecewise_apply]
  exact ite_eq_right hx



noncomputable def switchRule : HarmonicRule E a where
  opinion := switchOpinion A B hG
  smoothing := switchSmoothing A B hG
  markov_opinion n := by
    have := A.markov_opinion n
    have := B.markov_opinion n
    rw [switchOpinion]
    infer_instance
  markov_smoothing n := by
    have := A.markov_smoothing n
    have := B.markov_smoothing n
    rw [switchSmoothing]
    infer_instance
  invariant n x := by
    by_cases hx : x ∈ active G n
    · have h : (switchSmoothing A B hG n).sectR x = (A.smoothing n).sectR x := by
        ext y : 1
        rw [Kernel.sectR_apply, Kernel.sectR_apply, switchSmoothing_of_mem A B hG hx]
      rw [h, switchOpinion_of_mem A B hG hx]
      exact A.invariant n x
    · have h : (switchSmoothing A B hG n).sectR x = (B.smoothing n).sectR x := by
        ext y : 1
        rw [Kernel.sectR_apply, Kernel.sectR_apply, switchSmoothing_of_notMem A B hG hx]
      rw [h, switchOpinion_of_notMem A B hG hx]
      exact B.invariant n x
  update n x y := by
    have hcommon (h : Function.Injective (Fin.snoc (α := fun _ => E) x y)) :
        switchOpinion A B hG (n + 1) (Fin.snoc (α := fun _ => E) x y) =
            A.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) ∧
          switchOpinion A B hG (n + 1) (Fin.snoc (α := fun _ => E) x y) =
            B.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) := by
      by_cases hs : Fin.snoc (α := fun _ => E) x y ∈ active G (n + 1)
      · exact ⟨switchOpinion_of_mem A B hG hs,
          (switchOpinion_of_mem A B hG hs).trans (hAB _ _ h)⟩
      · exact ⟨(switchOpinion_of_notMem A B hG hs).trans (hAB _ _ h).symm,
          switchOpinion_of_notMem A B hG hs⟩
    by_cases hx : x ∈ active G n
    · have h1 : switchOpinion A B hG (n + 1) (Fin.snoc (α := fun _ => E) x y) =
          A.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) := by
        by_cases h : Function.Injective (Fin.snoc (α := fun _ => E) x y)
        · exact (hcommon h).1
        · exact switchOpinion_of_mem A B hG ((mem_active_snoc_of_repeated h).2 hx)
      rw [h1, switchOpinion_of_mem A B hG hx, switchSmoothing_of_mem A B hG hx]
      exact A.update n x y
    · have h1 : switchOpinion A B hG (n + 1) (Fin.snoc (α := fun _ => E) x y) =
          B.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) := by
        by_cases h : Function.Injective (Fin.snoc (α := fun _ => E) x y)
        · exact (hcommon h).2
        · exact switchOpinion_of_notMem A B hG fun hs => hx ((mem_active_snoc_of_repeated h).1 hs)
      rw [h1, switchOpinion_of_notMem A B hG hx, switchSmoothing_of_notMem A B hG hx]
      exact B.update n x y

 
theorem switchRule_opinion_of_injective (hx : Function.Injective x) :
    (switchRule A B hAB hG).opinion n x = A.opinion n x ∧
      (switchRule A B hAB hG).opinion n x = B.opinion n x := by
  change switchOpinion A B hG n x = _ ∧ switchOpinion A B hG n x = _
  by_cases h : x ∈ active G n
  · rw [switchOpinion_of_mem A B hG h]
    exact ⟨rfl, hAB n x hx⟩
  · rw [switchOpinion_of_notMem A B hG h]
    exact ⟨(hAB n x hx).symm, rfl⟩

 
theorem switchRule_opinion_append_of_mem (hx : Function.Injective x) (hG' : x ∈ G n) {y : E}
    (hy : y ∈ range x) {k : ℕ} (z : Fin k → E) :
    (switchRule A B hAB hG).opinion (n + 1 + k)
        (Fin.append (Fin.snoc (α := fun _ => E) x y) z) =
      A.opinion (n + 1 + k) (Fin.append (Fin.snoc (α := fun _ => E) x y) z) := by
  have h1 := not_injective_snoc_of_mem hy
  exact switchOpinion_of_mem A B hG ((mem_active_append_of_repeated h1 z).2
    ((mem_active_snoc_of_repeated h1).2 ((mem_active_of_injective hx).2 hG')))

 
theorem switchRule_opinion_append_of_notMem (hx : Function.Injective x) (hG' : x ∉ G n) {y : E}
    (hy : y ∈ range x) {k : ℕ} (z : Fin k → E) :
    (switchRule A B hAB hG).opinion (n + 1 + k)
        (Fin.append (Fin.snoc (α := fun _ => E) x y) z) =
      B.opinion (n + 1 + k) (Fin.append (Fin.snoc (α := fun _ => E) x y) z) := by
  have h1 := not_injective_snoc_of_mem hy
  exact switchOpinion_of_notMem A B hG fun h => hG' ((mem_active_of_injective hx).1
    ((mem_active_snoc_of_repeated h1).1 ((mem_active_append_of_repeated h1 z).1 h)))

end Rule

end CovarianceLoss.BoundedShifts
