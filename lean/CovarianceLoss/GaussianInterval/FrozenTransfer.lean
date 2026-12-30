import CovarianceLoss.GaussianInterval.TriggerClock
import CovarianceLoss.Interior.HybridLaw











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.JointPath CovarianceLoss.Interior

universe u

section StopAt

variable {E : Type u} {β : Type*} {S : ∀ n, Set (Fin n → E)} {Ψ Ψ' : ∀ n, (Fin n → E) → β}

theorem mem_stoppedBy_of_mem {m : ℕ} {x : Fin m → E} (h : x ∈ S m) : x ∈ stoppedBy S m := by
  cases m with
  | zero => exact h
  | succ m => exact Or.inr h

 
theorem stopAt_congr_of_mem (h : ∀ m, ∀ x ∈ S m, Ψ m x = Ψ' m x) {m : ℕ} {x : Fin m → E}
    (hx : x ∈ stoppedBy S m) : stopAt S Ψ m x = stopAt S Ψ' m x := by
  have h1 := stopAt_of_mem (S := S) (Ψ := fun m x => (Ψ m x, Ψ' m x)) (q := fun c => c.1 = c.2)
    (fun m x hx => h m x hx) m x hx
  rwa [stopAt_prodMk] at h1

end StopAt

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)

open Classical in
 
noncomputable def lookAhead (S : ∀ n, Set (Fin n → E)) (Ψ : ∀ m, (Fin m → E) → ℝ) (m : ℕ)
    (z : Fin m → E) : ℝ :=
  if z ∈ S m then Ψ m z else ∫ y, Ψ (m + 1) (Fin.snoc (α := fun _ => E) z y) ∂(R.opinion m z)

variable {S : ∀ n, Set (Fin n → E)} (hS : ∀ n, MeasurableSet (S n)) {Ψ : ∀ m, (Fin m → E) → ℝ}
  (hΨ : ∀ m, Measurable (Ψ m)) {C : ℝ} (hC : ∀ m z, |Ψ m z| ≤ C)

include hS hΨ in
theorem measurable_lookAhead (m : ℕ) : Measurable (R.lookAhead S Ψ m) := by
  have := R.markov_opinion m
  have h1 : Measurable fun q : (Fin m → E) × E =>
      Ψ (m + 1) (Fin.snoc (α := fun _ => E) q.1 q.2) := (hΨ (m + 1)).comp (measurable_snoc m)
  exact Measurable.ite (hS m) (hΨ m)
    (h1.stronglyMeasurable.integral_kernel_prod_right' (κ := R.opinion m)).measurable

include hC in
theorem abs_lookAhead_le (m : ℕ) (z : Fin m → E) : |R.lookAhead S Ψ m z| ≤ C := by
  have := R.markov_opinion m
  unfold lookAhead
  split_ifs
  · exact hC m z
  · exact abs_integral_le_of_abs_le fun y => hC _ _

variable [StandardBorelSpace E] [Nonempty E] {Q : HarmonicRule E a}
  (hQ : ∀ m, ∀ z : Fin m → E, z ∉ stoppedBy S m → Q.opinion m z = R.opinion m z)

include hS hΨ hC hQ

 
theorem integral_stopAt_succ {n : ℕ} (x : Fin n → E) (K : ℕ) :
    ∫ p, stopAt S Ψ (n + (K + 1)) (joinedHistory x (K + 1) p) ∂(continuation (Q.future n) x) =
      ∫ p, stopAt S (R.lookAhead S Ψ) (n + K) (joinedHistory x K p)
        ∂(continuation (Q.future n) x) := by
  have hb (m : ℕ) (z : Fin m → E) : |stopAt S Ψ m z| ≤ C :=
    stopAt_induction (p := fun c : ℝ => |c| ≤ C) (fun x => hC 0 x) (fun m x _ => hC (m + 1) x) m z
  refine (integral_withStart_succ (Q.future n) x K
    (Ψ := fun w => stopAt S Ψ (n + (K + 1)) (Fin.append w.1 w.2))
    ((measurable_stopAt hS hΨ (n + (K + 1))).comp (measurable_fin_append n (K + 1)))
    (fun w => hb _ _)).trans (integral_congr_ae (ae_of_all _ fun p => ?_))
  set z := joinedHistory x K p with hz
  have := Q.markov_opinion (n + K)
  have h2 (y : E) : Fin.append (append (withStart x K p, y)).1 (append (withStart x K p, y)).2 =
      Fin.snoc (α := fun _ => E) z y := Fin.append_snoc _ _ _
  have h3 : (Q.future n K) (withStart x K p) = Q.opinion (n + K) z := rfl
  simp only [h2, h3]
  by_cases h5 : z ∈ stoppedBy S (n + K)
  · have h6 (y : E) : stopAt S Ψ (n + (K + 1)) (Fin.snoc (α := fun _ => E) z y) =
        stopAt S Ψ (n + K) z := stopAt_snoc_of_mem h5 y
    simp only [h6]
    rw [integral_const, probReal_univ, one_smul]
    exact stopAt_congr_of_mem (fun m x hx => (ite_eq_left hx).symm) h5
  · have h6 (y : E) : stopAt S Ψ (n + (K + 1)) (Fin.snoc (α := fun _ => E) z y) =
        Ψ (n + K + 1) (Fin.snoc (α := fun _ => E) z y) := stopAt_snoc_of_notMem h5 y
    simp only [h6]
    rw [hQ _ z h5, stopAt_of_notMem h5]
    exact (ite_eq_right fun h => h5 (mem_stoppedBy_of_mem h)).symm

omit hC in


theorem integral_stopAt_eq_of_opinion_eq (hC : ∀ m z, |Ψ m z| ≤ C) {n : ℕ} (x : Fin n → E) (K : ℕ) :
    ∫ p, stopAt S Ψ (n + K) (joinedHistory x K p) ∂(continuation (Q.future n) x) =
      ∫ p, stopAt S Ψ (n + K) (joinedHistory x K p) ∂(continuation (R.future n) x) := by
  induction K generalizing Ψ with
  | zero =>
    simp only [joinedHistory_zero, integral_const, probReal_univ, one_smul]
  | succ K ih =>
    rw [R.integral_stopAt_succ hS hΨ hC hQ x K,
      R.integral_stopAt_succ hS hΨ hC (fun _ _ _ => rfl) x K]
    exact ih (fun m => R.measurable_lookAhead hS hΨ m) fun m z => R.abs_lookAhead_le hC m z

end HarmonicRule

end CovarianceLoss.GaussianInterval
