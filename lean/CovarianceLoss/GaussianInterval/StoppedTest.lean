import CovarianceLoss.GaussianInterval.ExitLimit











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.JointPath

universe u

section Chain

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  (q : (k : ℕ) → Kernel (History H E k) E) [∀ k, IsMarkovKernel (q k)] (h : H)



theorem abs_integral_chain_le_sum {Ψ : ∀ k, History H E k → ℝ} (hΨ : ∀ k, Measurable (Ψ k)) {C : ℝ}
    (hC : ∀ k w, |Ψ k w| ≤ C) {b : ℕ → (ℕ → E) → ℝ}
    (hbi : ∀ k, Integrable (b k) (continuation q h))
    (hb : ∀ k p, |∫ y, Ψ (k + 1) (append (withStart h k p, y)) ∂(q k (withStart h k p)) -
      Ψ k (withStart h k p)| ≤ b k p) (K : ℕ) :
    |∫ p, Ψ K (withStart h K p) ∂(continuation q h) - Ψ 0 (start h)| ≤
      ∑ k ∈ Finset.range K, ∫ p, b k p ∂(continuation q h) := by
  induction K with
  | zero =>
    have h0 (p : ℕ → E) : withStart h 0 p = start h :=
      Prod.ext rfl (funext fun i => i.elim0)
    have h1 (c : ℝ) : ∫ _, c ∂(continuation q h) = c := by
      rw [integral_const, probReal_univ, one_smul]
    have h2 : ∫ p, Ψ 0 (withStart h 0 p) ∂(continuation q h) = Ψ 0 (start h) :=
      (integral_congr_ae (ae_of_all _ fun p => congrArg (Ψ 0) (h0 p))).trans (h1 _)
    rw [h2, sub_self, abs_zero, Finset.sum_range_zero]
  | succ K ih =>
    have hm (k : ℕ) : Measurable fun p : ℕ → E => Ψ k (withStart h k p) :=
      (hΨ k).comp (measurable_withStart h k)
    have hi : Integrable (fun p => Ψ K (withStart h K p)) (continuation q h) :=
      Integrable.of_bound (hm K).aestronglyMeasurable C (ae_of_all _ fun p => hC _ _)
    have hsm : StronglyMeasurable fun w : History H E K =>
        ∫ y, Ψ (K + 1) (append (w, y)) ∂(q K w) := by
      have h3 : Measurable fun p : History H E K × E => Ψ (K + 1) (append p) :=
        (hΨ (K + 1)).comp measurable_append
      have h4 := h3.stronglyMeasurable.integral_kernel_prod_right' (κ := q K)
      exact h4
    have hi2 : Integrable (fun p => ∫ y, Ψ (K + 1) (append (withStart h K p, y))
        ∂(q K (withStart h K p))) (continuation q h) :=
      Integrable.of_bound (hsm.comp_measurable (measurable_withStart h K)).aestronglyMeasurable C
        (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le
          (abs_integral_le_of_abs_le fun y => hC _ _))
    have h1 : |∫ p, Ψ (K + 1) (withStart h (K + 1) p) ∂(continuation q h) -
        ∫ p, Ψ K (withStart h K p) ∂(continuation q h)| ≤ ∫ p, b K p ∂(continuation q h) := by
      rw [integral_withStart_succ q h K (hΨ (K + 1)) (hC (K + 1)), ← integral_sub hi2 hi]
      exact (abs_integral_le_integral_abs).trans (integral_mono (hi2.sub hi).abs (hbi K) (hb K))
    rw [Finset.sum_range_succ]
    calc |∫ p, Ψ (K + 1) (withStart h (K + 1) p) ∂(continuation q h) - Ψ 0 (start h)|
        ≤ |∫ p, Ψ (K + 1) (withStart h (K + 1) p) ∂(continuation q h) -
            ∫ p, Ψ K (withStart h K p) ∂(continuation q h)| +
          |∫ p, Ψ K (withStart h K p) ∂(continuation q h) - Ψ 0 (start h)| := abs_sub_le _ _ _
      _ ≤ ∑ k ∈ Finset.range K, ∫ p, b k p ∂(continuation q h) +
            ∫ p, b K p ∂(continuation q h) := by linarith

end Chain

section StopAt

variable {E : Type u} {β γ : Type*}

open Classical in


noncomputable def stopAt (S : ∀ n, Set (Fin n → E)) (Ψ : ∀ n, (Fin n → E) → β) :
    ∀ n, (Fin n → E) → β
  | 0, x => Ψ 0 x
  | n + 1, x =>
    if initHistory n x ∈ stoppedBy S n then stopAt S Ψ n (initHistory n x) else Ψ (n + 1) x

variable {S : ∀ n, Set (Fin n → E)} {Ψ : ∀ n, (Fin n → E) → β} {n : ℕ} {x : Fin n → E}

theorem stopAt_of_notMem (h : x ∉ stoppedBy S n) : stopAt S Ψ n x = Ψ n x := by
  cases n with
  | zero => rfl
  | succ n => exact ite_eq_right fun h1 => h (Or.inl h1)

theorem stopAt_snoc_of_mem (h : x ∈ stoppedBy S n) (y : E) :
    stopAt S Ψ (n + 1) (Fin.snoc (α := fun _ => E) x y) = stopAt S Ψ n x := by
  rw [stopAt, initHistory_snoc]
  exact ite_eq_left h

theorem stopAt_snoc_of_notMem (h : x ∉ stoppedBy S n) (y : E) :
    stopAt S Ψ (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      Ψ (n + 1) (Fin.snoc (α := fun _ => E) x y) := by
  rw [stopAt, initHistory_snoc]
  exact ite_eq_right h

 
theorem stopAt_induction {p : β → Prop} (h0 : ∀ x : Fin 0 → E, p (Ψ 0 x))
    (h1 : ∀ m (x : Fin (m + 1) → E), initHistory m x ∉ stoppedBy S m → p (Ψ (m + 1) x)) :
    ∀ (n : ℕ) (x : Fin n → E), p (stopAt S Ψ n x)
  | 0, x => h0 x
  | n + 1, x => by
    rw [stopAt]
    split_ifs with h
    · exact stopAt_induction h0 h1 n _
    · exact h1 n x h

 
theorem stopAt_comp (g : β → γ) :
    ∀ (n : ℕ) (x : Fin n → E), stopAt S (fun n x => g (Ψ n x)) n x = g (stopAt S Ψ n x)
  | 0, _ => rfl
  | n + 1, x => by
    rw [stopAt, stopAt]
    split_ifs
    · exact stopAt_comp g n _
    · rfl

theorem stopAt_prodMk {Ψ' : ∀ n, (Fin n → E) → γ} :
    ∀ (n : ℕ) (x : Fin n → E),
      stopAt S (fun n x => (Ψ n x, Ψ' n x)) n x = (stopAt S Ψ n x, stopAt S Ψ' n x)
  | 0, _ => rfl
  | n + 1, x => by
    rw [stopAt, stopAt, stopAt]
    split_ifs
    · exact stopAt_prodMk n _
    · rfl

theorem measurable_stopAt [MeasurableSpace E] [MeasurableSpace β]
    (hS : ∀ n, MeasurableSet (S n)) (hΨ : ∀ n, Measurable (Ψ n)) : ∀ n, Measurable (stopAt S Ψ n)
  | 0 => hΨ 0
  | n + 1 => Measurable.ite (measurable_initHistory n (measurableSet_stoppedBy hS n))
      ((measurable_stopAt hS hΨ n).comp (measurable_initHistory n)) (hΨ (n + 1))

end StopAt

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {S : ∀ n, Set (Fin n → E)} (hS : ∀ n, MeasurableSet (S n))

 
theorem frozenOpinion_eq_stopAt :
    ∀ (n : ℕ) (x : Fin n → E),
      R.frozenOpinion hS n x = stopAt S (fun n x => R.opinion n x) n x
  | 0, _ => rfl
  | n + 1, x => by
    by_cases h : initHistory n x ∈ stoppedBy S n
    · rw [R.frozenOpinion_succ_of_mem hS h, frozenOpinion_eq_stopAt n, stopAt, ite_eq_left h]
    · rw [R.frozenOpinion_succ_of_notMem hS h, stopAt, ite_eq_right h]

variable (ha : 0 ≤ a)

theorem freeze_predictiveMean (f : E → ℝ) (n : ℕ) (x : Fin n → E) :
    (R.freeze hS ha).predictiveMean f n x = stopAt S (R.predictiveMean f) n x := by
  rw [predictiveMean, freeze_opinion, frozenOpinion_eq_stopAt]
  exact (stopAt_comp (fun μ : Measure E => ∫ y, f y ∂μ) n x).symm

variable [StandardBorelSpace E] [Nonempty E]

 
def joinedHistory {n : ℕ} (x : Fin n → E) (k : ℕ) (p : ℕ → E) : Fin (n + k) → E :=
  Fin.append x fun i => p i



theorem abs_integral_stopAt_sub_le {Ψ : ∀ m, (Fin m → E) → ℝ} (hΨ : ∀ m, Measurable (Ψ m)) {C : ℝ}
    (hC : ∀ m x, |stopAt S Ψ m x| ≤ C) {n : ℕ} (x : Fin n → E) {b : ∀ m, (Fin m → E) → ℝ}
    (hbi : ∀ k, Integrable (fun p => b (n + k) (joinedHistory x k p))
      (continuation ((R.freeze hS ha).future n) x))
    (hb0 : ∀ k p, 0 ≤ b (n + k) (joinedHistory x k p))
    (hb : ∀ k (z : Fin (n + k) → E), z ∉ stoppedBy S (n + k) →
      |∫ y, Ψ (n + k + 1) (Fin.snoc (α := fun _ => E) z y) ∂(R.opinion (n + k) z) - Ψ (n + k) z| ≤
        b (n + k) z) (K : ℕ) :
    |∫ p, stopAt S Ψ (n + K) (joinedHistory x K p) ∂(continuation ((R.freeze hS ha).future n) x) -
      stopAt S Ψ n x| ≤
        ∑ k ∈ Finset.range K, ∫ p, b (n + k) (joinedHistory x k p)
          ∂(continuation ((R.freeze hS ha).future n) x) := by
  set Q := R.freeze hS ha with hQ
  have h1 := abs_integral_chain_le_sum (Q.future n) x
    (Ψ := fun k w => stopAt S Ψ (n + k) (Fin.append w.1 w.2)) (C := C)
    (fun k => (measurable_stopAt hS hΨ (n + k)).comp (measurable_fin_append n k))
    (fun k w => hC _ _) (b := fun k p => b (n + k) (joinedHistory x k p)) hbi (fun k p => by
      set z := joinedHistory x k p with hz
      have := Q.markov_opinion (n + k)
      have h2 (y : E) : Fin.append (append (withStart x k p, y)).1 (append (withStart x k p, y)).2 =
          Fin.snoc (α := fun _ => E) z y := Fin.append_snoc _ _ _
      have h3 : (Q.future n k) (withStart x k p) = Q.opinion (n + k) z := rfl
      have h4 : Fin.append (withStart x k p).1 (withStart x k p).2 = z := rfl
      simp only [h2, h3, h4]
      by_cases h5 : z ∈ stoppedBy S (n + k)
      · have h6 (y : E) : stopAt S Ψ (n + (k + 1)) (Fin.snoc (α := fun _ => E) z y) =
            stopAt S Ψ (n + k) z := stopAt_snoc_of_mem h5 y
        simp only [h6]
        rw [integral_const, probReal_univ, one_smul, sub_self, abs_zero]
        exact hb0 k p
      · have h6 (y : E) : stopAt S Ψ (n + (k + 1)) (Fin.snoc (α := fun _ => E) z y) =
            Ψ (n + k + 1) (Fin.snoc (α := fun _ => E) z y) := stopAt_snoc_of_notMem h5 y
        have h7 : Q.opinion (n + k) z = R.opinion (n + k) z := R.frozenOpinion_of_notMem hS h5
        simp only [h6]
        rw [h7, stopAt_of_notMem h5]
        exact hb k z h5) K
  have h2 : Fin.append (start (E := E) x).1 (start (E := E) x).2 = x :=
    (Fin.append_elim0 x).trans rfl
  rw [h2] at h1
  exact h1

end HarmonicRule

end CovarianceLoss.GaussianInterval
