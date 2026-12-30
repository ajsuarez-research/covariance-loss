import CovarianceLoss.DirectPosterior.NullHistories
import CovarianceLoss.FixedKernel.SuffixRule



















namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath
open scoped ENNReal

universe u

section Histories

variable {E : Type u} {n m : ℕ}

 
def Extends (x : Fin n → E) (z : Fin m → E) : Prop :=
  ∃ h : n ≤ m, ∀ i, z (Fin.castLE h i) = x i

 
def dropFirst (n : ℕ) (z : Fin m → E) : Fin (m - n) → E :=
  fun i => z ⟨n + i, by have := i.isLt; omega⟩

theorem extends_append (x : Fin n → E) (z : Fin m → E) : Extends x (Fin.append x z) :=
  ⟨Nat.le_add_right n m, fun i => Fin.append_left x z i⟩

theorem dropFirst_append (x : Fin n → E) (z : Fin m → E) (i : Fin (n + m - n)) :
    dropFirst n (Fin.append x z) i = z (Fin.cast (Nat.add_sub_cancel_left n m) i) :=
  Fin.append_right x z (Fin.cast (Nat.add_sub_cancel_left n m) i)

 
theorem extends_snoc_iff (x : Fin n → E) (z : Fin m → E) (y : E) (h : n ≤ m) :
    Extends x (Fin.snoc (α := fun _ => E) z y) ↔ Extends x z := by
  have h1 (i : Fin n) : Fin.snoc (α := fun _ => E) z y (Fin.castLE (h.trans (Nat.le_succ m)) i) =
      z (Fin.castLE h i) := Fin.snoc_castSucc (α := fun _ => E) y z (Fin.castLE h i)
  constructor
  · rintro ⟨_, h2⟩
    exact ⟨h, fun i => (h1 i).symm.trans (h2 i)⟩
  · rintro ⟨_, h2⟩
    exact ⟨h.trans (Nat.le_succ m), fun i => (h1 i).trans (h2 i)⟩

theorem dropFirst_snoc (z : Fin m → E) (y : E) (h : n ≤ m) (i : Fin (m + 1 - n)) :
    dropFirst n (Fin.snoc (α := fun _ => E) z y) i =
      Fin.snoc (α := fun _ => E) (dropFirst n z) y (Fin.cast (Nat.succ_sub h) i) := by
  unfold dropFirst Fin.snoc
  have h1 : (i : ℕ) < m - n ↔ n + (i : ℕ) < m := by omega
  by_cases h2 : (i : ℕ) < m - n
  · have h3 := h1.1 h2
    simp [h2, h3]
  · have h3 : ¬n + (i : ℕ) < m := fun h4 => h2 (h1.2 h4)
    simp [h2, h3]

variable [MeasurableSpace E]

theorem measurable_dropFirst (n m : ℕ) :
    Measurable (dropFirst n : (Fin m → E) → Fin (m - n) → E) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurableSet_extends [MeasurableSingletonClass E] (x : Fin n → E) (m : ℕ) :
    MeasurableSet {z : Fin m → E | Extends x z} := by
  by_cases h : n ≤ m
  · have h1 : {z : Fin m → E | Extends x z} =
        ⋂ i, (fun z : Fin m → E => z (Fin.castLE h i)) ⁻¹' {x i} := by
      ext z
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h2 i => h2.2 i, fun h2 => ⟨h, h2⟩⟩
    rw [h1]
    exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)
  · have h1 : {z : Fin m → E | Extends x z} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun z h2 => h h2.1
    rw [h1]
    exact MeasurableSet.empty

end Histories

section Splice

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ} {n : ℕ}

open Classical in
 
noncomputable def spliceOpinion (R : HarmonicRule E a) (x : Fin n → E) (S : HarmonicRule E (a + n))
    (m : ℕ) : Kernel (Fin m → E) E :=
  Kernel.piecewise (measurableSet_extends x m)
    ((S.opinion (m - n)).comap (dropFirst n) (measurable_dropFirst n m)) (R.opinion m)

open Classical in
 
noncomputable def spliceSmoothing (R : HarmonicRule E a) (x : Fin n → E)
    (S : HarmonicRule E (a + n)) (m : ℕ) : Kernel ((Fin m → E) × E) E :=
  Kernel.piecewise (s := Prod.fst ⁻¹' {z : Fin m → E | Extends x z})
    (measurable_fst (measurableSet_extends x m))
    ((S.smoothing (m - n)).comap (fun p => (dropFirst n p.1, p.2))
      (((measurable_dropFirst n m).comp measurable_fst).prodMk measurable_snd)) (R.smoothing m)

variable (R : HarmonicRule E a) (x : Fin n → E) (S : HarmonicRule E (a + n)) {m : ℕ}
  {z : Fin m → E}

open Classical in
theorem spliceOpinion_of_extends (h : Extends x z) :
    spliceOpinion R x S m z = S.opinion (m - n) (dropFirst n z) := by
  rw [spliceOpinion, Kernel.piecewise_apply, ite_eq_left (by exact h), Kernel.comap_apply]

open Classical in
theorem spliceOpinion_of_not_extends (h : ¬Extends x z) :
    spliceOpinion R x S m z = R.opinion m z := by
  rw [spliceOpinion, Kernel.piecewise_apply, ite_eq_right (by exact h)]

open Classical in
theorem spliceSmoothing_of_extends (h : Extends x z) (y : E) :
    spliceSmoothing R x S m (z, y) = S.smoothing (m - n) (dropFirst n z, y) := by
  rw [spliceSmoothing, Kernel.piecewise_apply, ite_eq_left (by exact h), Kernel.comap_apply]

open Classical in
theorem spliceSmoothing_of_not_extends (h : ¬Extends x z) (y : E) :
    spliceSmoothing R x S m (z, y) = R.smoothing m (z, y) := by
  rw [spliceSmoothing, Kernel.piecewise_apply, ite_eq_right (by exact h)]



noncomputable def splice (h0 : S.opinion 0 Fin.elim0 = R.opinion n x) : HarmonicRule E a where
  opinion := spliceOpinion R x S
  smoothing := spliceSmoothing R x S
  markov_opinion m := by
    unfold spliceOpinion
    infer_instance
  markov_smoothing m := by
    unfold spliceSmoothing
    infer_instance
  invariant m z := by
    by_cases h : Extends x z
    · have h1 : (spliceSmoothing R x S m).sectR z =
          (S.smoothing (m - n)).sectR (dropFirst n z) := by
        ext y : 1
        exact spliceSmoothing_of_extends R x S h y
      rw [h1, spliceOpinion_of_extends R x S h, S.invariant]
    · have h1 : (spliceSmoothing R x S m).sectR z = (R.smoothing m).sectR z := by
        ext y : 1
        exact spliceSmoothing_of_not_extends R x S h y
      rw [h1, spliceOpinion_of_not_extends R x S h, R.invariant]
  update m z y := by
    by_cases h : Extends x z
    · have hn : n ≤ m := h.1
      have h1 : S.opinion (m + 1 - n) (dropFirst n (Fin.snoc (α := fun _ => E) z y)) =
          S.opinion (m - n + 1) (Fin.snoc (α := fun _ => E) (dropFirst n z) y) :=
        S.opinion_cast (Nat.succ_sub hn) _ _ (dropFirst_snoc z y hn)
      have h2 : a + n + (m - n : ℕ) + 1 = a + m + 1 := by
        push_cast [Nat.cast_sub hn]
        ring
      rw [spliceOpinion_of_extends R x S ((extends_snoc_iff x z y hn).2 h),
        spliceOpinion_of_extends R x S h, spliceSmoothing_of_extends R x S h, h1, S.update, h2]
    · rw [spliceOpinion_of_not_extends R x S h, spliceSmoothing_of_not_extends R x S h]
      by_cases h1 : Extends x (Fin.snoc (α := fun _ => E) z y)
      · have hn : n = m + 1 := by
          refine le_antisymm h1.1 (Nat.lt_iff_add_one_le.1 (lt_of_not_ge fun h2 => h ?_))
          exact (extends_snoc_iff x z y h2).1 h1
        subst hn
        have h2 : Fin.snoc (α := fun _ => E) z y = x := funext h1.2
        have h3 : S.opinion (m + 1 - (m + 1)) (dropFirst (m + 1)
            (Fin.snoc (α := fun _ => E) z y)) = S.opinion 0 Fin.elim0 :=
          S.opinion_cast (Nat.sub_self _) _ _ fun i => (Fin.cast (Nat.sub_self _) i).elim0
        rw [spliceOpinion_of_extends R x S h1, h3, h0, ← h2, R.update]
      · rw [spliceOpinion_of_not_extends R x S h1, R.update]

variable (h0 : S.opinion 0 Fin.elim0 = R.opinion n x)

 
theorem splice_opinion_of_not_extends (h : ¬Extends x z) :
    (R.splice x S h0).opinion m z = R.opinion m z := spliceOpinion_of_not_extends R x S h

theorem splice_smoothing_of_not_extends (h : ¬Extends x z) (y : E) :
    (R.splice x S h0).smoothing m (z, y) = R.smoothing m (z, y) :=
  spliceSmoothing_of_not_extends R x S h y

 
theorem splice_restartAt : (R.splice x S h0).restartAt x = S := by
  refine ext_apply (fun k z => ?_) fun k p => ?_
  · exact (spliceOpinion_of_extends R x S (extends_append x z)).trans
      (S.opinion_cast (Nat.add_sub_cancel_left n k) _ _ (dropFirst_append x z))
  · exact (spliceSmoothing_of_extends R x S (extends_append x p.1) p.2).trans
      (S.smoothing_cast (Nat.add_sub_cancel_left n k) _ _ (dropFirst_append x p.1) p.2)

theorem splice_opinion_self : (R.splice x S h0).opinion n x = R.opinion n x := by
  rw [← (R.splice x S h0).restartAt_opinion_zero x Fin.elim0, splice_restartAt, h0]

end Splice

section NullHistories

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ} {n : ℕ}
  (R : HarmonicRule E a) (x : Fin n → E) (S : HarmonicRule E (a + n))
  (h0 : S.opinion 0 Fin.elim0 = R.opinion n x)

 
theorem continuation_splice :
    continuation ((R.splice x S h0).future n) x = S.workingLaw := by
  rw [← (R.splice x S h0).workingLaw_restartAt x, splice_restartAt]

 
theorem workingLaw_splice (hx : R.workingLaw.map (samplePrefix n) {x} = 0) :
    (R.splice x S h0).workingLaw = R.workingLaw := by
  refine (DirectPosterior.workingLaw_eq_iff.2 fun m => ?_).symm
  rw [Measure.map_apply (measurable_samplePrefix n) (measurableSet_singleton x),
    measure_eq_zero_iff_ae_notMem] at hx
  have h1 : ∀ᵐ z ∂R.workingLaw.map (samplePrefix m), ¬Extends x z := by
    refine (ae_map_iff (measurable_samplePrefix m).aemeasurable
      (measurableSet_extends x m).compl).2 ?_
    filter_upwards [hx] with ω hω h
    exact hω (funext fun i => h.2 i)
  filter_upwards [h1] with z hz
  exact (splice_opinion_of_not_extends R x S h0 hz).symm

omit S h0 in
 
theorem workingLaw_eq_dirac (T : HarmonicRule E a) (ha : 0 ≤ a) {c : E}
    (h : T.opinion 0 Fin.elim0 = Measure.dirac c) : T.workingLaw = Measure.dirac fun _ => c := by
  have h1 : ∀ᵐ y ∂T.workingLaw, y = fun _ => c := by
    have h2 : ∀ᵐ y ∂T.workingLaw, ∀ k, y k = c := ae_all_iff.2 fun k => by
      have h2 : ∀ᵐ z ∂T.workingLaw.map (fun y => y k), z = c := by
        rw [DirectPosterior.map_workingLaw_draw T ha k, h, ae_dirac_eq]
        exact Filter.eventually_pure.2 rfl
      exact ae_of_ae_map (measurable_pi_apply k).aemeasurable h2
    exact h2.mono fun y hy => funext hy
  calc T.workingLaw = T.workingLaw.map id := Measure.map_id.symm
    _ = T.workingLaw.map fun _ _ => c := Measure.map_congr h1
    _ = Measure.dirac fun _ => c := by rw [Measure.map_const, measure_univ, one_smul]



theorem workingLaw_polyaRule_ne {q : Measure E} [IsProbabilityMeasure q] {s : ℝ} (hs : 0 < s)
    (hq : ∀ c, q ≠ Measure.dirac c) : (polyaRule q hs).workingLaw ≠
      (ofCellKernel hs (DirectPosterior.isCellKernel_const q)).workingLaw := by
  intro h
  obtain ⟨x, hx⟩ := (DirectPosterior.workingLaw_eq_iff.1 h 1).exists
  refine hq (x 0) (Measure.ext fun B hB => ?_)
  have h1 := congrArg (fun m : Measure E => m B) hx
  have h2 : ENNReal.ofReal (s + 1)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h3 : ENNReal.ofReal (s / (s + 1)) * q B ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top q B)
  simp only [polyaRule_opinion, ofCellKernel_opinion, cellOpinion_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Kernel.const_apply, Nat.cast_one, add_apply,
    smul_apply, smul_eq_mul] at h1
  exact ((ENNReal.mul_right_inj h2 ENNReal.ofReal_ne_top).1 ((ENNReal.add_right_inj h3).1 h1)).symm

 
theorem continuation_eq_of_workingLaw_eq {R R' : HarmonicRule E a}
    (h : R'.workingLaw = R.workingLaw) (hx : R.workingLaw.map (samplePrefix n) {x} ≠ 0) :
    continuation (R'.future n) x = continuation (R.future n) x := by
  have h1 : R'.specifiedContinuation n x = R.specifiedContinuation n x := by
    by_contra h2
    have h3 := DirectPosterior.ae_specifiedContinuation_eq h n
    rw [h] at h3
    exact hx (measure_mono_null (Set.singleton_subset_iff.2 h2) (ae_iff.1 h3))
  have h4 : Measurable (joinedPath x) := (measurable_joinedPath n).comp measurable_prodMk_left
  have h5 : Measurable fun (y : ℕ → E) k => y (n + k) := by fun_prop
  have h6 (T : HarmonicRule E a) : (T.specifiedContinuation n x).map (fun y k => y (n + k)) =
      continuation (T.future n) x := by
    rw [T.specifiedContinuation_apply, Measure.map_map h5 h4]
    exact (congrArg (fun g => (continuation (T.future n) x).map g)
      (funext fun y => funext fun k => joinedPath_tail x y k)).trans Measure.map_id
  rw [← h6, h1, h6]




theorem exists_continuation_ne_iff (hs : 0 < a + n) :
    (∃ R' : HarmonicRule E a, R'.workingLaw = R.workingLaw ∧ R'.opinion n x = R.opinion n x ∧
      continuation (R'.future n) x ≠ continuation (R.future n) x) ↔
      R.workingLaw.map (samplePrefix n) {x} = 0 ∧ ∀ c, R.opinion n x ≠ Measure.dirac c := by
  constructor
  · rintro ⟨R', h1, h2, h3⟩
    refine ⟨not_not.1 fun hx => h3 (continuation_eq_of_workingLaw_eq x h1 hx), fun c hc => h3 ?_⟩
    rw [← R'.workingLaw_restartAt, ← R.workingLaw_restartAt,
      workingLaw_eq_dirac _ hs.le ((R'.restartAt_opinion_zero x Fin.elim0).trans (h2.trans hc)),
      workingLaw_eq_dirac _ hs.le ((R.restartAt_opinion_zero x Fin.elim0).trans hc)]
  · rintro ⟨hx, hq⟩
    have h1 : (polyaRule (R.opinion n x) hs).opinion 0 Fin.elim0 = R.opinion n x :=
      DirectPosterior.ofCellKernel_opinion_zero hs _
    have h2 := DirectPosterior.ofCellKernel_opinion_zero hs
      (DirectPosterior.isCellKernel_const (R.opinion n x))
    by_cases h : (polyaRule (R.opinion n x) hs).workingLaw = continuation (R.future n) x
    · refine ⟨R.splice x _ h2, workingLaw_splice R x _ h2 hx, splice_opinion_self R x _ h2, ?_⟩
      rw [continuation_splice, ← h]
      exact (workingLaw_polyaRule_ne hs hq).symm
    · refine ⟨R.splice x _ h1, workingLaw_splice R x _ h1 hx, splice_opinion_self R x _ h1, ?_⟩
      rwa [continuation_splice]

end NullHistories

end CovarianceLoss.GaussianInterval.HarmonicRule

namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ} {n : ℕ}
  {K : Kernel E E} [IsMarkovKernel K]





theorem exists_usesKernelAfter_iff (R : HarmonicRule E a) (x : Fin n → E) (hs : 0 < a + n) :
    (∃ R' : HarmonicRule E a, UsesKernelAfter R' K x ∧ R'.opinion n x = R.opinion n x ∧
      ∀ m (z : Fin m → E), ¬Extends x z →
        R'.opinion m z = R.opinion m z ∧ ∀ y, R'.smoothing m (z, y) = R.smoothing m (z, y)) ↔
      K ∘ₘ R.opinion n x = R.opinion n x ∧ ∀ y, K ∘ₘ K y = K y := by
  constructor
  · rintro ⟨R', h, h1, -⟩
    exact ⟨h1 ▸ h.comp_opinion, h.comp_row hs⟩
  · rintro ⟨h1, h2⟩
    have h3 : (ofFixedKernel hs h1 h2).opinion 0 Fin.elim0 = R.opinion n x := by
      change cellOpinion (R.opinion n x) K (a + n) 0 Fin.elim0 = R.opinion n x
      rw [cellOpinion_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero,
        add_zero, div_self hs.ne', ENNReal.ofReal_one, one_smul]
    refine ⟨R.splice x _ h3, ?_, splice_opinion_self R x _ h3, fun m z hz =>
      ⟨splice_opinion_of_not_extends R x _ h3 hz, splice_smoothing_of_not_extends R x _ h3 hz⟩⟩
    have h4 := usesKernel_ofFixedKernel hs h1 h2
    rw [← splice_restartAt R x _ h3] at h4
    exact h4

end CovarianceLoss.FixedKernel
