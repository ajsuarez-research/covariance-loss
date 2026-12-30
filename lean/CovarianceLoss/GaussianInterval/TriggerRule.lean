import CovarianceLoss.GaussianInterval.FiniteCoverage
import CovarianceLoss.GaussianInterval.StoppedTest










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

universe u

section Visits

variable {E : Type u} {A : Set E} [DecidablePred (· ∈ A)]

 
def visited (A : Set E) [DecidablePred (· ∈ A)] (k n : ℕ) : Set (Fin n → E) :=
  {x | k ≤ hitCount A x}

theorem hitCount_initHistory_le {n : ℕ} (x : Fin (n + 1) → E) :
    hitCount A (initHistory n x) ≤ hitCount A x := by
  have h := hitCount_snoc A (initHistory n x) (x (Fin.last n))
  rw [snoc_initHistory] at h
  rw [h]
  exact Nat.le_add_right _ _

theorem hitCount_le_initHistory {n : ℕ} (x : Fin (n + 1) → E) :
    hitCount A x ≤ hitCount A (initHistory n x) + 1 := by
  have h := hitCount_snoc A (initHistory n x) (x (Fin.last n))
  rw [snoc_initHistory] at h
  rw [h]
  refine Nat.add_le_add_left ?_ _
  split_ifs
  exacts [le_rfl, Nat.zero_le _]

theorem stoppedBy_visited (k n : ℕ) : stoppedBy (visited A k) n = visited A k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    rw [mem_stoppedBy_succ, ih]
    exact ⟨fun h => h.elim (fun h => le_trans h (hitCount_initHistory_le x)) id, Or.inr⟩

theorem notMem_stoppedBy_visited {k n : ℕ} {x : Fin n → E} :
    x ∉ stoppedBy (visited A k) n ↔ hitCount A x < k := by
  rw [stoppedBy_visited]
  exact not_le (a := k) (b := hitCount A x)

 
theorem stopAt_visited_induction {β : Type*} {k : ℕ} {Ψ : ∀ n, (Fin n → E) → β} {p : β → Prop}
    (h : ∀ m (x : Fin m → E), hitCount A x ≤ k → p (Ψ m x)) (n : ℕ) (x : Fin n → E) :
    p (stopAt (visited A k) Ψ n x) := by
  refine stopAt_induction (fun x => h 0 x ?_) (fun m x hx => h (m + 1) x ?_) n x
  · exact (hitCount_le x).trans (Nat.zero_le k)
  · exact (hitCount_le_initHistory x).trans (notMem_stoppedBy_visited.1 hx)

theorem measurableSet_visited [MeasurableSpace E] (hA : MeasurableSet A) (k n : ℕ) :
    MeasurableSet (visited A k n) :=
  measurable_hitCount hA n (measurableSet_Ici (a := k))

end Visits

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E} [DecidablePred (· ∈ A)]
  (hA : MeasurableSet A) (k : ℕ)

include hA in
 
theorem polyaRule_real {n : ℕ} (x : Fin n → E) :
    ((polyaRule Q₀ ha).opinion n x).real A = (a * Q₀.real A + hitCount A x) / (a + n) := by
  have h0 : 0 ≤ a / (a + n) := by positivity
  have h1 : 0 ≤ (a + n)⁻¹ := by positivity
  have h2 (i : Fin n) : (Measure.dirac (x i) : Measure E) A = if x i ∈ A then 1 else 0 := by
    rw [Measure.dirac_apply' _ hA, indicator_apply]
    rfl
  rw [polyaRule_opinion, measureReal_def, add_apply, smul_apply, sum_apply]
  simp only [smul_apply, h2]
  rw [← Finset.smul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, nsmul_eq_mul, mul_one, ENNReal.toReal_add (by finiteness)
      (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_natCast]
  change a / (a + n) * Q₀.real A + (a + n)⁻¹ * (hitCount A x : ℝ) = _
  ring



noncomputable def triggerRule : HarmonicRule E a :=
  (polyaRule Q₀ ha).freeze (measurableSet_visited hA k) ha.le

variable {k} {n : ℕ} {x : Fin n → E}

 
theorem triggerRule_opinion_of_lt (h : hitCount A x < k) :
    (triggerRule Q₀ ha hA k).opinion n x = (polyaRule Q₀ ha).opinion n x :=
  (polyaRule Q₀ ha).frozenOpinion_of_notMem _ (notMem_stoppedBy_visited.2 h)

theorem triggerRule_opinion_snoc_of_lt (h : hitCount A x < k) (y : E) :
    (triggerRule Q₀ ha hA k).opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      (polyaRule Q₀ ha).opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) :=
  (polyaRule Q₀ ha).frozenOpinion_succ_of_notMem _ (by
    rw [initHistory_snoc]
    exact notMem_stoppedBy_visited.2 h)

 
theorem triggerRule_opinion_snoc_of_le (h : k ≤ hitCount A x) (y : E) :
    (triggerRule Q₀ ha hA k).opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      (triggerRule Q₀ ha hA k).opinion n x := by
  have h1 := (polyaRule Q₀ ha).frozenOpinion_succ_of_mem (measurableSet_visited hA k)
    (x := Fin.snoc (α := fun _ => E) x y) (by
      rw [initHistory_snoc, stoppedBy_visited]
      exact h)
  rw [initHistory_snoc] at h1
  exact h1

 
theorem triggerRule_smoothing_of_lt (h : hitCount A x < k) (y : E) :
    (triggerRule Q₀ ha hA k).smoothing n (x, y) = Measure.dirac y := by
  have h1 := (polyaRule Q₀ ha).frozenSmoothing_of_notMem (measurableSet_visited hA k)
    (x := x) (notMem_stoppedBy_visited.2 h) y
  rw [polyaRule_smoothing] at h1
  exact h1

 
theorem triggerRule_smoothing_of_le (h : k ≤ hitCount A x) (y : E) :
    (triggerRule Q₀ ha hA k).smoothing n (x, y) = (triggerRule Q₀ ha hA k).opinion n x :=
  (polyaRule Q₀ ha).frozenSmoothing_of_mem _ (by
    rw [stoppedBy_visited]
    exact h) y

 
theorem triggerRule_real (h : hitCount A x < k) :
    ((triggerRule Q₀ ha hA k).opinion n x).real A =
      (a * Q₀.real A + hitCount A x) / (a + n) := by
  rw [triggerRule_opinion_of_lt Q₀ ha hA h]
  exact polyaRule_real Q₀ ha hA x

variable {f : E → ℝ} {B : ℝ}

 
theorem triggerRule_predictiveMean_snoc_of_lt (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (h : hitCount A x < k) (y : E) :
    (triggerRule Q₀ ha hA k).predictiveMean f (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      (triggerRule Q₀ ha hA k).predictiveMean f n x +
        (a + n + 1)⁻¹ * (f y - (triggerRule Q₀ ha hA k).predictiveMean f n x) := by
  rw [predictiveMean_snoc _ ha.le hf hB, triggerRule_smoothing_of_lt Q₀ ha hA h, integral_dirac]

theorem triggerRule_predictiveMean_snoc_of_le (h : k ≤ hitCount A x) (y : E) :
    (triggerRule Q₀ ha hA k).predictiveMean f (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      (triggerRule Q₀ ha hA k).predictiveMean f n x := by
  rw [predictiveMean, triggerRule_opinion_snoc_of_le Q₀ ha hA h]
  rfl

end HarmonicRule

end CovarianceLoss.GaussianInterval
