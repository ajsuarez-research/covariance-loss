import CovarianceLoss.ClippedMemory

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.Intervention CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

open HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [MeasurableEq E] {a c : ℝ} {g : E → ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) (hc : 0 ≤ c) (hg : Measurable g)

noncomputable def rule : HarmonicRule E a :=
  (Policy.mix (weights a (∫ z, g z ∂Q₀) hc hg) Policy.refresh).rule Q₀ ha.le

theorem rule_opinion_zero (x : Fin 0 → E) : (rule Q₀ ha hc hg).opinion 0 x = Q₀ := rfl

theorem rule_smoothing (n : ℕ) (x : Fin n → E) (y : E) :
    let L := gain a c x (memory a c (∫ z, g z ∂Q₀) g n x)
    (rule Q₀ ha hc hg).smoothing n (x, y) =
      ENNReal.ofReal L • Measure.dirac y + ENNReal.ofReal (1-L) • (rule Q₀ ha hc hg).opinion n x := by
  intro L
  have h := Policy.mixKernel_apply (weights a (∫ z, g z ∂Q₀) hc hg) Policy.refresh n
    ((rule Q₀ ha hc hg).opinion n) x y
  change _ = ENNReal.ofReal (1 - (1 - L)) • Measure.dirac y +
    ENNReal.ofReal (1 - L) • (rule Q₀ ha hc hg).opinion n x at h
  rw [sub_sub_cancel] at h
  exact h

theorem rule_identity {n : ℕ} {x : Fin n → E} (hx : Function.Injective x) (y : E) :
    (rule Q₀ ha hc hg).smoothing n (x, y) = Measure.dirac y := by
  have h : x ∉ repeated n := fun h => h hx
  simp [rule_smoothing, gain, h]

theorem rule_opinion [MeasurableSingletonClass E] {n : ℕ} {x : Fin n → E}
    (hx : Function.Injective x) :
    (rule Q₀ ha hc hg).opinion n x = (polyaRule Q₀ ha).opinion n x := by
  induction n with
  | zero =>
    rw [rule_opinion_zero, polyaRule_opinion, Finset.univ_eq_empty, Finset.sum_empty,
      Nat.cast_zero, add_zero, add_zero, div_self ha.ne', ENNReal.ofReal_one, one_smul]
  | succ n ih =>
    have h : Function.Injective (initHistory n x) := injective_restrictHistory n.le_succ hx
    rw [← snoc_initHistory n x, (rule Q₀ ha hc hg).update, (polyaRule Q₀ ha).update,
      rule_identity Q₀ ha hc hg h, polyaRule_smoothing, ih h]

theorem rule_smoothed_sign (hg1 : ∀ z, g z ^ 2 = 1) (n : ℕ) (x : Fin n → E) (y : E) :
    (∫ z, g z ∂(rule Q₀ ha hc hg).smoothing n (x,y)) - (rule Q₀ ha hc hg).predictiveMean g n x =
      gain a c x (memory a c (∫ z, g z ∂Q₀) g n x) *
        (g y - (rule Q₀ ha hc hg).predictiveMean g n x) := by
  have h := gain_mem (a := a) hc x (memory a c (∫ z, g z ∂Q₀) g n x)
  have hb := abs_le_one_of_sq_eq_one hg1
  have := (rule Q₀ ha hc hg).markov_opinion n
  rw [rule_smoothing, add_comm, integral_mixture h.1 h.2 (integrable_of_abs_le hg hb)
    (integrable_of_abs_le hg hb), integral_dirac' _ _ hg.stronglyMeasurable, predictiveMean,
    smul_eq_mul, smul_eq_mul]
  ring

theorem memory_mean (hg1 : ∀ z, g z ^ 2 = 1) (n : ℕ) (x : Fin n → E) :
    (memory a c (∫ z, g z ∂Q₀) g n x).mean = (rule Q₀ ha hc hg).predictiveMean g n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← snoc_initHistory n x, memory_snoc, predictiveMean_snoc _ ha.le hg
      (abs_le_one_of_sq_eq_one hg1), rule_smoothed_sign Q₀ ha hc hg hg1]
    simp only [advance, ih]

end CovarianceLoss.GaussianInterval.Clipped
