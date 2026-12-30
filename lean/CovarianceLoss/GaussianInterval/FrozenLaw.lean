import CovarianceLoss.GaussianInterval.StoppedTest










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open scoped Topology BoundedContinuousFunction

universe u

section Agree

variable {H E : Type u} (x : H)

theorem withStart_congr {k : ℕ} {p p' : ℕ → E} (h : ∀ i < k, p i = p' i) :
    withStart x k p = withStart x k p' :=
  Prod.ext rfl (funext fun i => h i i.2)

theorem append_withStart (k : ℕ) (p : ℕ → E) (y : E) :
    append (withStart x k p, y) = withStart x (k + 1) (Function.update p k y) := by
  rw [withStart_succ, Function.update_self]
  rw [withStart_congr x fun i hi => (Function.update_of_ne hi.ne y p).symm]

variable [MeasurableSpace H] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {q q' : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
  [∀ k, IsMarkovKernel (q' k)] {S : (k : ℕ) → Set (History H E k)}



theorem integral_withStart_eq_of_agree (hq : ∀ k w, w ∉ S k → q k w = q' k w) {C : ℝ} (K : ℕ) :
    ∀ {f : History H E K → ℝ}, Measurable f → (∀ w, |f w| ≤ C) →
      (∀ k ≤ K, ∀ p p' : ℕ → E, (∀ i < k, p i = p' i) → withStart x k p ∈ S k →
        f (withStart x K p) = f (withStart x K p')) →
      ∫ p, f (withStart x K p) ∂(continuation q x) =
        ∫ p, f (withStart x K p) ∂(continuation q' x) := by
  induction K with
  | zero =>
    intro f _ _ _
    have h0 (p : ℕ → E) : withStart x 0 p = start x := Prod.ext rfl (funext fun i => i.elim0)
    simp only [h0, integral_const, probReal_univ]
  | succ K ih =>
    intro f hf hC hS
    have hstep (p : ℕ → E) : ∫ y, f (append (withStart x K p, y)) ∂(q K (withStart x K p)) =
        ∫ y, f (append (withStart x K p, y)) ∂(q' K (withStart x K p)) := by
      by_cases h : withStart x K p ∈ S K
      · have h1 (y : E) : f (append (withStart x K p, y)) = f (withStart x (K + 1) p) := by
          rw [append_withStart]
          exact (hS K K.le_succ p _ (fun i hi => (Function.update_of_ne hi.ne _ _).symm) h).symm
        simp only [h1, integral_const, probReal_univ]
      · rw [hq K _ h]
    have hm : Measurable fun w : History H E K => ∫ y, f (append (w, y)) ∂(q K w) := by
      have h3 : Measurable fun p : History H E K × E => f (append p) := hf.comp measurable_append
      exact (h3.stronglyMeasurable.integral_kernel_prod_right' (κ := q K)).measurable
    have hb (w : History H E K) : |∫ y, f (append (w, y)) ∂(q K w)| ≤ C :=
      abs_integral_le_of_abs_le fun y => hC _
    have h2 := ih hm hb fun k hk p p' hpp hp => by
      have h3 (p₁ : ℕ → E) (h : ∀ i < k, p i = p₁ i) (y : E) :
          f (append (withStart x K p₁, y)) = f (withStart x (K + 1) p) := by
        rw [append_withStart]
        refine (hS k (hk.trans K.le_succ) p _ (fun i hi => ?_) hp).symm
        rw [Function.update_of_ne (hi.trans_le hk).ne]
        exact h i hi
      simp only [h3 p fun _ _ => rfl, h3 p' hpp, integral_const, probReal_univ]
    rw [integral_withStart_succ q x K hf hC, integral_withStart_succ q' x K hf hC, h2]
    exact integral_congr_ae (ae_of_all _ hstep)

end Agree

namespace HarmonicRule

variable {E : Type u} {β : Type*} {S : ∀ n, Set (Fin n → E)} {Ψ : ∀ n, (Fin n → E) → β} {n : ℕ}
  {x : Fin n → E}

theorem joinedHistory_succ (x : Fin n → E) (k : ℕ) (p : ℕ → E) :
    joinedHistory x (k + 1) p = Fin.snoc (α := fun _ => E) (joinedHistory x k p) (p k) := by
  have h : (fun i : Fin (k + 1) => p i) =
      Fin.snoc (α := fun _ => E) (fun i : Fin k => p i) (p k) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, Fin.val_last]
    · rw [Fin.snoc_castSucc, Fin.val_castSucc]
  rw [joinedHistory, h, Fin.append_snoc]
  rfl

 
theorem stopAt_joinedHistory {k K : ℕ} (hk : k ≤ K) {p : ℕ → E}
    (h : joinedHistory x k p ∈ stoppedBy S (n + k)) :
    joinedHistory x K p ∈ stoppedBy S (n + K) ∧
      stopAt S Ψ (n + K) (joinedHistory x K p) = stopAt S Ψ (n + k) (joinedHistory x k p) := by
  induction K, hk using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ K hk ih =>
    have h1 : initHistory (n + K) (joinedHistory x (K + 1) p) = joinedHistory x K p := by
      rw [joinedHistory_succ]
      exact initHistory_snoc _ _ _
    refine ⟨mem_stoppedBy_succ.2 (Or.inl ?_), ?_⟩
    · exact h1 ▸ ih.1
    · rw [joinedHistory_succ]
      exact (stopAt_snoc_of_mem ih.1 (p K)).trans ih.2

variable [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ} (R : HarmonicRule E a)
  (hS : ∀ n, MeasurableSet (S n)) (ha : 0 ≤ a)



theorem integral_stopAt_freeze_eq {Ψ : ∀ m, (Fin m → E) → ℝ} (hΨ : ∀ m, Measurable (Ψ m)) {C : ℝ}
    (hC : ∀ m x, |stopAt S Ψ m x| ≤ C) (x : Fin n → E) (K : ℕ) :
    ∫ p, stopAt S Ψ (n + K) (joinedHistory x K p) ∂(continuation ((R.freeze hS ha).future n) x) =
      ∫ p, stopAt S Ψ (n + K) (joinedHistory x K p) ∂(continuation (R.future n) x) := by
  refine integral_withStart_eq_of_agree x
    (S := fun k => {w : History (Fin n → E) E k | Fin.append w.1 w.2 ∈ stoppedBy S (n + k)})
    (fun k w hw => R.frozenOpinion_of_notMem hS hw) K
    (f := fun w => stopAt S Ψ (n + K) (Fin.append w.1 w.2))
    ((measurable_stopAt hS hΨ (n + K)).comp (measurable_fin_append n K)) (fun w => hC _ _)
    fun k hk p p' hpp hp => ?_
  have h1 : joinedHistory x k p = joinedHistory x k p' := by
    have h2 := withStart_congr x hpp
    exact congrArg (fun w : History (Fin n → E) E k => Fin.append w.1 w.2) h2
  have h3 : joinedHistory x k p ∈ stoppedBy S (n + k) := hp
  have h4 := (stopAt_joinedHistory (Ψ := Ψ) hk h3).2
  have h5 := (stopAt_joinedHistory (Ψ := Ψ) hk (h1 ▸ h3)).2
  exact h4.trans ((congrArg _ h1).trans h5.symm)

end HarmonicRule

end CovarianceLoss.GaussianInterval
