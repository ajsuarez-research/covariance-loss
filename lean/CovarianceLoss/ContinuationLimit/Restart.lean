import CovarianceLoss.ContinuationLimit.RuleLimit
import CovarianceLoss.SpectralCollapse.PersistentRule
import CovarianceLoss.GaussianInterval.EmpiricalUrn











namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval

universe u

section Kernels

variable {H H' E : Type u} [MeasurableSpace H] [MeasurableSpace H'] [MeasurableSpace E]

 
theorem continuation_congr {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
    {q' : (k : ℕ) → Kernel (History H' E k) E} [∀ k, IsMarkovKernel (q' k)] {h : H} {h' : H'}
    (hq : ∀ k (y : Fin k → E), q k (h, y) = q' k (h', y)) :
    continuation q h = continuation q' h' :=
  CovarianceLoss.GaussianInterval.continuation_congr hq

end Kernels

section Rules

variable {E : Type u} [MeasurableSpace E] {a b : ℝ} {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [MeasurableSpace F]



theorem errorLaw_congr (R : HarmonicRule E a) (R' : HarmonicRule E b) (Φ : E → F) (l : ℕ) {n m : ℕ}
    {x : Fin n → E} {x' : Fin m → E} (h : ∀ k (y : Fin k → E),
      R.opinion (n + k) (Fin.append x y) = R'.opinion (m + k) (Fin.append x' y)) :
    errorLaw R Φ l n x = errorLaw R' Φ l m x' := by
  have h1 : continuation (R.future n) x = continuation (R'.future m) x' :=
    continuation_congr fun k y => h k y
  have h2 (k : ℕ) (y : ℕ → E) : R.future n k (withStart x k y) = R'.future m k (withStart x' k y) :=
    h k _
  have h3 : R.opinion n x = R'.opinion m x' := by
    rw [← R.future_zero, ← R'.future_zero]
    exact h 0 _
  unfold errorLaw HarmonicRule.terminalFeature
  simp only [h1, h2, h3]

end Rules

section Smoother

variable {E : Type u} [Fintype E] [DecidableEq E] (S : PersistentSmoother E) {a b : ℝ}

 
theorem state_append_congr (ha : 0 < a) (hb : 0 < b) {q q' : openSimplex E} {n m : ℕ}
    (hnm : a + n = b + m) {x : Fin n → E} {x' : Fin m → E}
    (h : S.state ha q n x = S.state hb q' m x') (k : ℕ) (y : Fin k → E) :
    S.state ha q (n + k) (Fin.append x y) = S.state hb q' (m + k) (Fin.append x' y) := by
  induction k with
  | zero =>
    have hy : y = Fin.elim0 := Subsingleton.elim _ _
    rw [hy, Fin.append_elim0, Fin.append_elim0]
    exact h
  | succ k ih =>
    have hy : y = Fin.snoc (α := fun _ => E) (Fin.init y) (y (Fin.last k)) :=
      (Fin.snoc_init_self y).symm
    refine Subtype.ext ?_
    rw [hy, Fin.append_snoc, Fin.append_snoc]
    refine (S.state_snoc ha q (n + k) _ _).trans (Eq.trans ?_ (S.state_snoc hb q' (m + k) _ _).symm)
    rw [ih, PersistentSmoother.step, PersistentSmoother.step, Nat.cast_add, Nat.cast_add,
      ← add_assoc, ← add_assoc, hnm]



theorem state_append (ha : 0 < a) (q₀ : openSimplex E) (n : ℕ) (hb : 0 < a + n) (x : Fin n → E)
    (k : ℕ) (y : Fin k → E) :
    S.state ha q₀ (n + k) (Fin.append x y) = S.state hb (S.state ha q₀ n x) k y := by
  have h1 := state_append_congr S ha hb (q' := S.state ha q₀ n x) (m := 0) (x' := Fin.elim0)
    (by simp) rfl k y
  rw [h1]
  have h2 : ∀ (m : ℕ) (h : m = k), S.state hb (S.state ha q₀ n x) m (y ∘ Fin.cast h) =
      S.state hb (S.state ha q₀ n x) k y := by
    rintro m rfl
    rfl
  rw [Fin.elim0_append]
  exact h2 _ _

variable [MeasurableSpace E] [MeasurableSingletonClass E] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [MeasurableSpace F]

 
theorem continuation_rule_congr (ha : 0 < a) (hb : 0 < b) {q q' : openSimplex E} {n m : ℕ}
    (hnm : a + n = b + m) {x : Fin n → E} {x' : Fin m → E}
    (h : S.state ha q n x = S.state hb q' m x') :
    continuation ((S.rule ha q).future n) x = continuation ((S.rule hb q').future m) x' := by
  refine continuation_congr fun k y => ?_
  change vecLaw (S.state ha q (n + k) (Fin.append x y) : EuclideanSpace ℝ E) =
    vecLaw (S.state hb q' (m + k) (Fin.append x' y) : EuclideanSpace ℝ E)
  rw [state_append_congr S ha hb hnm h]



theorem errorLaw_rule_eq_start (ha : 0 < a) (q₀ : openSimplex E) (Φ : E → F) (l n : ℕ)
    (hb : 0 < a + n) (x : Fin n → E) :
    errorLaw (S.rule ha q₀) Φ l n x =
      errorLaw (S.rule hb (S.state ha q₀ n x)) Φ l 0 Fin.elim0 := by
  refine errorLaw_congr _ _ Φ l fun k y => ?_
  change vecLaw (S.state ha q₀ (n + k) (Fin.append x y) : EuclideanSpace ℝ E) =
    vecLaw (S.state hb (S.state ha q₀ n x) (0 + k) (Fin.append Fin.elim0 y) : EuclideanSpace ℝ E)
  rw [state_append_congr S ha hb (q' := S.state ha q₀ n x) (m := 0) (x' := Fin.elim0) (by simp) rfl]

end Smoother

end CovarianceLoss.ContinuationLimit
