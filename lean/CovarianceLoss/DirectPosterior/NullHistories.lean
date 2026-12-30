import CovarianceLoss.ContinuationPrefix
import CovarianceLoss.DirectPosterior.HarmonicOccupation
import CovarianceLoss.DirectPosterior.LaterDraws
import CovarianceLoss.GaussianInterval.EmpiricalUrn
import CovarianceLoss.GaussianInterval.PolyaExit
import Mathlib.Probability.Kernel.CompProdEqIff
















namespace CovarianceLoss.DirectPosterior

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Dirichlet CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a b : ℝ}
  {R : HarmonicRule E a} {S : HarmonicRule E b}

theorem map_samplePrefix_eq (h : ∀ n, ∀ᵐ x ∂R.workingLaw.map (samplePrefix n),
    R.opinion n x = S.opinion n x) (k : ℕ) :
    R.workingLaw.map (samplePrefix k) = S.workingLaw.map (samplePrefix k) := by
  induction k with
  | zero =>
    exact (R.specifiedPrefix_start 0 Fin.elim0).trans (S.specifiedPrefix_start 0 Fin.elim0).symm
  | succ k ih =>
    rw [R.workingPrefix_step, S.workingPrefix_step, ← ih]
    refine Measure.bind_congr_right ?_
    filter_upwards [h k] with x hx
    rw [opinionStep, opinionStep, Kernel.map_apply _ (measurable_prefixStep k),
      Kernel.map_apply _ (measurable_prefixStep k), Kernel.prod_apply, Kernel.prod_apply, hx]

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem eq_of_map_samplePrefix {P Q : Measure (ℕ → E)} [IsFiniteMeasure P]
    (h : ∀ k, P.map (samplePrefix k) = Q.map (samplePrefix k)) : P = Q := by
  let p := fun I : Finset ℕ => Q.map I.restrict
  have hQ : IsFiniteMeasure Q := by
    refine ⟨?_⟩
    have h1 := congrArg (fun m => m Set.univ) (h 0)
    simp only [Measure.map_apply (measurable_samplePrefix 0) MeasurableSet.univ,
      Set.preimage_univ] at h1
    rw [← h1]
    exact measure_lt_top P _
  have hp (I : Finset ℕ) : IsFiniteMeasure (p I) := by unfold p; infer_instance
  have hl : IsProjectiveLimit (α := fun _ : ℕ => E) Q p := fun _ => rfl
  refine IsProjectiveLimit.unique ?_ hl
  intro I
  let k := I.sup id + 1
  let g : (Fin k → E) → (I → E) := fun z i =>
    z ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have he := congrArg (Measure.map g) (h k)
  rw [Measure.map_map hg (measurable_samplePrefix _),
    Measure.map_map hg (measurable_samplePrefix _)] at he
  exact he

 
theorem workingLaw_eq_iff : R.workingLaw = S.workingLaw ↔
    ∀ n, ∀ᵐ x ∂R.workingLaw.map (samplePrefix n), R.opinion n x = S.opinion n x := by
  refine ⟨fun h n => ?_, fun h => eq_of_map_samplePrefix (map_samplePrefix_eq h)⟩
  have h1 := (R.workingLaw_predicts n).map_eq
  have h2 := (S.workingLaw_predicts n).map_eq
  rw [← h] at h2
  exact Kernel.ae_eq_of_compProd_eq (h1.symm.trans h2)



theorem ae_specifiedContinuation_eq (h : R.workingLaw = S.workingLaw) (n : ℕ) :
    ∀ᵐ x ∂R.workingLaw.map (samplePrefix n),
      R.specifiedContinuation n x = S.specifiedContinuation n x := by
  have h1 := (R.specifiedContinuation_condDistrib n).map_eq
  have h2 := (S.specifiedContinuation_condDistrib n).map_eq
  rw [← h] at h2
  exact Kernel.ae_eq_of_compProd_eq (h1.symm.trans h2)

 
theorem map_specifiedContinuation_next (R : HarmonicRule E a) (n : ℕ) (x : Fin n → E) :
    (R.specifiedContinuation n x).map (fun y => y n) = R.opinion n x := by
  have hx : Measurable (joinedPath x) := (measurable_joinedPath n).comp measurable_prodMk_left
  have he : (fun y : ℕ → E => y n) ∘ joinedPath x = fun y => y 0 := by
    funext y
    exact joinedPath_tail x y 0
  rw [R.specifiedContinuation_apply, Measure.map_map (measurable_pi_apply n) hx, he, continuation,
    initial_marginal, R.future_zero]

 
theorem map_workingLaw_draw (R : HarmonicRule E a) (ha : 0 ≤ a) (k : ℕ) :
    R.workingLaw.map (fun y => y k) = R.opinion 0 Fin.elim0 := by
  have h : IsCid (R.future 0) := harmonic_isCid R (by simpa using ha)
  rw [workingLaw_eq_continuation, h.map_draw Fin.elim0 k, R.future_zero]

section FixedKernel

variable {Q₀ : Measure E} [IsProbabilityMeasure Q₀] {K L : Kernel E E} [IsMarkovKernel K]
  [IsMarkovKernel L]

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem isCellKernel_const (Q₀ : Measure E) [IsProbabilityMeasure Q₀] :
    IsCellKernel Q₀ (Kernel.const E Q₀) := by
  refine ⟨?_, fun _ => Eventually.of_forall fun _ => rfl⟩
  rw [Measure.const_comp, measure_univ, one_smul]

omit [StandardBorelSpace E] [Nonempty E] in
theorem ofCellKernel_opinion_zero (ha : 0 < a) (hK : IsCellKernel Q₀ K) :
    (ofCellKernel ha hK).opinion 0 Fin.elim0 = Q₀ := by
  rw [ofCellKernel_opinion, cellOpinion_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Nat.cast_zero, add_zero, div_self ha.ne', ENNReal.ofReal_one, one_smul]



theorem workingLaw_ofCellKernel_eq (ha : 0 < a) (hK : IsCellKernel Q₀ K)
    (hL : IsCellKernel Q₀ L) (h : ∀ᵐ e ∂Q₀, K e = L e) :
    (ofCellKernel ha hK).workingLaw = (ofCellKernel ha hL).workingLaw := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ y ∂(ofCellKernel ha hK).workingLaw, ∀ k, y k ∉ N := by
    refine ae_all_iff.2 fun k => ?_
    have h2 : (ofCellKernel ha hK).workingLaw.map (fun y => y k) N = 0 := by
      rw [map_workingLaw_draw _ ha.le, ofCellKernel_opinion_zero, hN0]
    exact ae_of_ae_map (measurable_pi_apply k).aemeasurable (measure_eq_zero_iff_ae_notMem.1 h2)
  refine workingLaw_eq_iff.2 fun n => ?_
  have h3 : MeasurableSet {x : Fin n → E | ∀ i, x i ∉ N} := by
    have h4 : {x : Fin n → E | ∀ i, x i ∉ N} = ⋂ i, (fun x : Fin n → E => x i) ⁻¹' Nᶜ := by
      ext x
      simp
    rw [h4]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i hNm.compl
  have h5 : ∀ᵐ x ∂(ofCellKernel ha hK).workingLaw.map (samplePrefix n), ∀ i, x i ∉ N :=
    (ae_map_iff (measurable_samplePrefix n).aemeasurable h3).2 (h1.mono fun y hy i => hy i)
  filter_upwards [h5] with x hx
  rw [ofCellKernel_opinion, ofCellKernel_opinion, cellOpinion_apply, cellOpinion_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [not_not.1 fun hne => hx i (hN hne)]

end FixedKernel





theorem exists_same_workingLaw (ha : 0 < a) : ∃ R S : HarmonicRule Bool a,
    R.workingLaw = S.workingLaw ∧ ∃ x : Fin 1 → Bool,
      R.workingLaw.map (samplePrefix 1) {x} = 0 ∧ R.opinion 1 x ≠ S.opinion 1 x ∧
      R.specifiedContinuation 1 x ≠ S.specifiedContinuation 1 x ∧
      R.occupationPosterior 1 x ≠ S.occupationPosterior 1 x := by
  set R := polyaRule (Measure.dirac false) ha with hR
  set S := ofCellKernel ha (isCellKernel_const (Measure.dirac false)) with hS
  have h1 : R.opinion 1 (fun _ => true) ≠ S.opinion 1 fun _ => true := by
    intro h2
    have h3 := congrArg (fun m => m {true}) h2
    have h4 : (0 : ℝ) < a + 1 := by positivity
    simp [hR, hS, polyaRule_opinion, ofCellKernel_opinion, cellOpinion_apply, h4.not_ge] at h3
  refine ⟨R, S, ?_, fun _ => true, ?_, h1, fun h2 => h1 ?_, fun h2 => h1 ?_⟩
  · refine workingLaw_ofCellKernel_eq ha _ _ ?_
    rw [ae_dirac_eq]
    exact eventually_pure.2 (by rw [Kernel.id_apply, Kernel.const_apply])
  · have h2 : R.workingLaw.map (fun y => y 0) {true} = 0 := by
      rw [map_workingLaw_draw _ ha.le, hR, polyaRule, ofCellKernel_opinion_zero]
      simp
    have h3 := ae_of_ae_map (measurable_pi_apply 0).aemeasurable
      (measure_eq_zero_iff_ae_notMem.1 h2)
    rw [Measure.map_apply (measurable_samplePrefix 1) (measurableSet_singleton _),
      measure_eq_zero_iff_ae_notMem]
    filter_upwards [h3] with y hy hy'
    exact hy (congrFun hy' 0)
  · rw [← map_specifiedContinuation_next R, h2, map_specifiedContinuation_next S]
  · have h3 : (0 : ℝ) ≤ a + (1 : ℕ) := by positivity
    rw [← harmonic_barycenter R h3, h2, harmonic_barycenter S h3]

end CovarianceLoss.DirectPosterior
