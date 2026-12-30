import CovarianceLoss.CellStreams.PredictiveStreams
import CovarianceLoss.FixedKernel.WorkingPath
import CovarianceLoss.HarmonicFeatureLoss
















namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.CellStreams CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ}

 
theorem ext_apply {R S : HarmonicRule E a} (h1 : ∀ n x, R.opinion n x = S.opinion n x)
    (h2 : ∀ n p, R.smoothing n p = S.smoothing n p) : R = S := by
  have h3 : R.opinion = S.opinion := funext fun n => Kernel.ext (h1 n)
  have h4 : R.smoothing = S.smoothing := funext fun n => Kernel.ext (h2 n)
  cases R
  cases S
  cases h3
  cases h4
  rfl

variable (R : HarmonicRule E a) {n : ℕ}



noncomputable def restartAt (x : Fin n → E) : HarmonicRule E (a + n) where
  opinion k := (R.future n k).comap (fun z => (x, z)) measurable_prodMk_left
  smoothing k := (R.futureSmoothing n k).comap (fun p => ((x, p.1), p.2))
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  markov_opinion _ := inferInstance
  markov_smoothing _ := inferInstance
  invariant k z := (R.harmonicSteps n).invariant k (x, z)
  update k z y := (R.harmonicSteps n).update k (x, z) y

theorem restartAt_opinion (x : Fin n → E) (k : ℕ) (z : Fin k → E) :
    (R.restartAt x).opinion k z = R.opinion (n + k) (Fin.append x z) := rfl

theorem restartAt_smoothing (x : Fin n → E) (k : ℕ) (z : Fin k → E) (y : E) :
    (R.restartAt x).smoothing k (z, y) = R.smoothing (n + k) (Fin.append x z, y) := rfl

theorem restartAt_opinion_zero (x : Fin n → E) (z : Fin 0 → E) :
    (R.restartAt x).opinion 0 z = R.opinion n x := by
  rw [Subsingleton.elim z Fin.elim0]
  exact R.future_zero n x

 
theorem opinion_cast {m l : ℕ} (h : m = l) (x : Fin m → E) (y : Fin l → E)
    (hxy : ∀ i, x i = y (Fin.cast h i)) : R.opinion m x = R.opinion l y := by
  subst h
  exact congrArg _ (funext hxy)

 
theorem smoothing_cast {m l : ℕ} (h : m = l) (x : Fin m → E) (y : Fin l → E)
    (hxy : ∀ i, x i = y (Fin.cast h i)) (e : E) :
    R.smoothing m (x, e) = R.smoothing l (y, e) := by
  subst h
  rw [show x = y from funext hxy]

omit [MeasurableSpace E] in
 
theorem append_append_apply {m k : ℕ} (x : Fin n → E) (z : Fin m → E) (w : Fin k → E)
    (i : Fin (n + m + k)) : Fin.append (Fin.append x z) w i =
      Fin.append x (Fin.append z w) (Fin.cast (Nat.add_assoc n m k) i) := by
  rw [Fin.append_assoc]
  rfl

theorem future_restartAt (x : Fin n → E) (m k : ℕ) (z : Fin m → E) (w : Fin k → E) :
    (R.restartAt x).future m k (z, w) = R.future (n + m) k (Fin.append x z, w) :=
  (R.opinion_cast (Nat.add_assoc n m k) _ _ (append_append_apply x z w)).symm

theorem futureSmoothing_restartAt (x : Fin n → E) (m k : ℕ) (z : Fin m → E) (w : Fin k → E)
    (e : E) : (R.restartAt x).futureSmoothing m k ((z, w), e) =
      R.futureSmoothing (n + m) k ((Fin.append x z, w), e) :=
  (R.smoothing_cast (Nat.add_assoc n m k) _ _ (append_append_apply x z w) e).symm



theorem continuation_restartAt (x : Fin n → E) {m : ℕ} (z : Fin m → E) :
    continuation ((R.restartAt x).future m) z =
      continuation (R.future (n + m)) (Fin.append x z) := by
  have hf (k : ℕ) : Measurable fun w : History (Fin m → E) E k =>
      ((Fin.append x w.1, w.2) : History (Fin (n + m) → E) E k) :=
    ((measurable_fin_append n m).comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd
  refine eq_continuation fun k => ?_
  have h1 := continuation_draw ((R.restartAt x).future m) z k
  have h2 : (R.restartAt x).future m k = (R.future (n + m) k).comap _ (hf k) := by
    ext w : 1
    exact R.future_restartAt x m k w.1 w.2
  rw [h2] at h1
  exact h1.comp_right

 
theorem stepDeficit_restartAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : E → H) (x : Fin n → E) (k : ℕ) (w : Fin k → E) :
    (R.restartAt x).stepDeficit Φ 0 k (Fin.elim0, w) = R.stepDeficit Φ n k (x, w) := by
  have h1 : (R.restartAt x).future 0 k (Fin.elim0, w) = R.future n k (x, w) := by
    have h2 := R.future_restartAt x 0 k Fin.elim0 w
    rw [Fin.append_elim0] at h2
    exact h2
  have h3 : ((R.restartAt x).futureSmoothing 0 k).sectR (Fin.elim0, w) =
      (R.futureSmoothing n k).sectR (x, w) := by
    ext e : 1
    have h4 := R.futureSmoothing_restartAt x 0 k Fin.elim0 w e
    rw [Fin.append_elim0] at h4
    exact h4
  rw [stepDeficit, stepDeficit, h1, h3]

variable [StandardBorelSpace E] [Nonempty E]

 
theorem workingLaw_restartAt (x : Fin n → E) :
    (R.restartAt x).workingLaw = continuation (R.future n) x := by
  refine eq_continuation fun k => ?_
  have h1 := (R.restartAt x).workingLaw_predicts k
  exact HasCondDistrib.comp_right (f := fun z => ((x, z) : History (Fin n → E) E k))
    (hf := measurable_prodMk_left) h1

section Occupation

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

omit [StandardBorelSpace E] [Nonempty E] [PolishSpace E] in
 
theorem tendsto_empiricalProbability_joinedPath (x : Fin n → E) {y : ℕ → E}
    {p : ProbabilityMeasure E} (h : Tendsto (fun k => empiricalProbability k y) atTop (𝓝 p)) :
    Tendsto (fun k => empiricalProbability k (joinedPath x y)) atTop (𝓝 p) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h ⊢
  intro f
  have h1 := h f
  simp_rw [empiricalProbability_integral _ _ f.continuous.stronglyMeasurable] at h1 ⊢
  exact (tendsto_average_joinedPath x y ((tendsto_add_atTop_iff_nat
    (f := fun k : ℕ => (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, f (y i)) 1).1 h1)).comp
      (tendsto_add_atTop_nat 1)

 
theorem ae_occupation_restartAt (x : Fin n → E) (hs : 0 < a + n) :
    ∀ᵐ y ∂continuation (R.future n) x,
      R.occupation (joinedPath x y) = (R.restartAt x).occupation y := by
  have h1 := (R.restartAt x).ae_weak_limits hs 0 Fin.elim0
  rw [← workingLaw_eq_continuation, R.workingLaw_restartAt x] at h1
  filter_upwards [h1] with y hy
  have h2 := hy.1
  rw [FixedKernel.joinedPath_elim0] at h2
  rw [occupation, occupation, occupationLimit_eq _ (tendsto_empiricalProbability_joinedPath x h2),
    occupationLimit_eq _ h2]

 
theorem occupationPosterior_restartAt (x : Fin n → E) (hs : 0 < a + n) :
    (R.restartAt x).occupationPosterior 0 Fin.elim0 = R.occupationPosterior n x := by
  rw [occupationPosterior_apply, occupationPosterior_apply, ← workingLaw_eq_continuation,
    R.workingLaw_restartAt x]
  refine (Measure.map_congr ?_).symm
  filter_upwards [R.ae_occupation_restartAt x hs] with y hy
  rw [Function.comp_apply, Function.comp_apply, hy, FixedKernel.joinedPath_elim0]

end Occupation

end CovarianceLoss.GaussianInterval.HarmonicRule
