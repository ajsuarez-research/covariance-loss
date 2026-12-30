import CovarianceLoss.IdentityRestart
import CovarianceLoss.GaussianInterval.BetaTail
import CovarianceLoss.BetaMoment

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath CovarianceLoss.Dirichlet
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {A : Set E} [DecidablePred (· ∈ A)]

theorem drawSequence_hitCount (hA : MeasurableSet A) (m j : ℕ) (q : ProbabilityMeasure E) :
    (drawSequence E q).real {ω | hitCount A (samplePrefix m ω) = j} =
      m.choose j * (q : Measure E).real A ^ j * (1 - (q : Measure E).real A) ^ (m - j) := by
  have h := congrArg (fun ν : Measure ℕ ↦ ν.real {j}) (map_hitCount (q : Measure E) hA m)
  rw [← map_samplePrefix (q : Measure E) m, Measure.map_map (measurable_hitCount hA m)
    (measurable_samplePrefix m), map_measureReal_apply
      ((measurable_hitCount hA m).comp (measurable_samplePrefix m)) (measurableSet_singleton j),
    binomial_real_singleton] at h
  exact h

include ha in
theorem continuation_hitCount_mixture (n : ℕ) (x : Fin n → E)
    (hI : ∀ k (z : Fin k → E) y, R.smoothing (n + k) (Fin.append x z, y) = Measure.dirac y)
    (hA : MeasurableSet A) (m j : ℕ) :
    (continuation (R.future n) x).real {ω | hitCount A (samplePrefix m ω) = j} =
      ∫ q : ProbabilityMeasure E,
        m.choose j * (q : Measure E).real A ^ j * (1 - (q : Measure E).real A) ^ (m - j)
          ∂stickLaw (a + n) (by positivity) (R.opinion n x) := by
  let C := {ω : ℕ → E | hitCount A (samplePrefix m ω) = j}
  have hC : MeasurableSet C :=
    (measurable_hitCount hA m).comp (measurable_samplePrefix m) (measurableSet_singleton j)
  rw [R.continuation_of_identity ha n x hI, measureReal_def,
    Measure.bind_apply hC (Kernel.aemeasurable _),
    ← integral_toReal ((drawSequence E).measurable_coe hC).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  exact integral_congr_ae (ae_of_all _ fun q ↦ drawSequence_hitCount hA m j q)

include ha in
theorem continuation_hitCount_beta (n : ℕ) (x : Fin n → E)
    (hI : ∀ k (z : Fin k → E) y, R.smoothing (n + k) (Fin.append x z, y) = Measure.dirac y)
    (hA : MeasurableSet A) (hp : (R.opinion n x).real A ∈ Ioo (0 : ℝ) 1) (m j : ℕ) :
    let α := (a + n) * (R.opinion n x).real A
    let β := (a + n) * (1 - (R.opinion n x).real A)
    (continuation (R.future n) x).real {ω | hitCount A (samplePrefix m ω) = j} =
      m.choose j * (beta (α + j) (β + (m - j : ℕ)) / beta α β) := by
  intro α β
  have hα : 0 < α := mul_pos (by positivity) hp.1
  have hβ : 0 < β := mul_pos (by positivity) (sub_pos.mpr hp.2)
  let L := stickLaw (a + n) (by positivity) (R.opinion n x)
  let F := fun u : ℝ ↦ (m.choose j : ℝ) * u ^ j * (1 - u) ^ (m - j)
  have hm : Measurable (fun q : ProbabilityMeasure E ↦ (q : Measure E).real A) :=
    ((evaluation E).measurable_coe hA).ennreal_toReal
  have he : L.map (fun q : ProbabilityMeasure E ↦ (q : Measure E).real A) =
      betaMeasure α β := by
    have h := stickLaw_beta (show 0 < a + n by positivity) (R.opinion n x) A hA
    rw [ite_eq_right hp.1.ne', ite_eq_right hp.2.ne] at h
    exact h
  rw [R.continuation_hitCount_mixture ha n x hI hA]
  change (∫ q, F ((q : Measure E).real A) ∂L) = _
  rw [← integral_map hm.aemeasurable (show StronglyMeasurable F by unfold F; fun_prop).aestronglyMeasurable,
    he]
  unfold F
  simp_rw [mul_assoc]
  rw [integral_const_mul, beta_mixed_moment hα hβ]

end CovarianceLoss.GaussianInterval.HarmonicRule
