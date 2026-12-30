import CovarianceLoss.GaussianInterval.EmpiricalUrn
import CovarianceLoss.StickMarginals

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)

omit [Nonempty E] in
theorem future_eq_polya_of_identity (n : ℕ) (x : Fin n → E)
    (hI : ∀ k (z : Fin k → E) y, R.smoothing (n + k) (Fin.append x z, y) = Measure.dirac y)
    (k : ℕ) (z : Fin k → E) :
    R.future n k (x, z) = (polyaRule (R.opinion n x) (show 0 < a + n by positivity)).opinion k z := by
  induction k with
  | zero =>
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    rw [hz, polyaRule_opinion]
    change R.future n 0 (start x) = _
    simp [R.future_zero, div_self (show a + n ≠ 0 by positivity)]
  | succ k ih =>
    obtain ⟨v, y, rfl⟩ : ∃ (v : Fin k → E) (y : E), z = Fin.snoc (α := fun _ ↦ E) v y :=
      ⟨Fin.init z, z (Fin.last k), (Fin.snoc_init_self z).symm⟩
    change R.future n (k + 1) (JointPath.append ((x, v), y)) = _
    rw [(R.harmonicSteps n).update, ih, update, polyaRule_smoothing]
    have he : R.futureSmoothing n k ((x, v), y) = Measure.dirac y := hI k v y
    rw [he]

theorem continuation_of_identity (n : ℕ) (x : Fin n → E)
    (hI : ∀ k (z : Fin k → E) y, R.smoothing (n + k) (Fin.append x z, y) = Measure.dirac y) :
    continuation (R.future n) x = drawSequence E ∘ₘ
      stickLaw (a + n) (by positivity) (R.opinion n x) := by
  rw [← workingLaw_polyaRule, workingLaw_eq_continuation]
  refine GaussianInterval.continuation_congr fun k z ↦ ?_
  rw [R.future_eq_polya_of_identity ha n x hI, future, Kernel.comap_apply]
  simp
  have he (m : ℕ) (h : m = k) :
      (polyaRule (R.opinion n x) (show 0 < a + n by positivity)).opinion k z =
        (polyaRule (R.opinion n x) (show 0 < a + n by positivity)).opinion m (z ∘ Fin.cast h) := by
    subst m
    rfl
  exact he (0 + k) (Nat.zero_add k)

end CovarianceLoss.GaussianInterval.HarmonicRule
