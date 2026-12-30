import CovarianceLoss.CellMoments
import CovarianceLoss.BetaMarginals
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

open MeasureTheory ProbabilityTheory Filter Topology Function
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.Dirichlet
open CovarianceLoss.HilbertCoupling

theorem bounded_charFun_series (μ : Measure ℝ) [IsFiniteMeasure μ] {B : ℝ}
    (hb : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (t : ℝ) :
    HasSum (fun n : ℕ ↦ ((t : ℂ) * Complex.I) ^ n / n.factorial *
      ((∫ x, x ^ n ∂μ : ℝ) : ℂ)) (charFun μ t) := by
  let a (n : ℕ) := ((t : ℂ) * Complex.I) ^ n / n.factorial
  let F (n : ℕ) (x : ℝ) := a n * ((x ^ n : ℝ) : ℂ)
  let b (n : ℕ) := ‖t * Complex.I‖ ^ n * B ^ n / n.factorial
  have hb' : Summable b := by
    simp only [b, ← mul_pow]
    exact (NormedSpace.expSeries_div_hasSum_exp _).summable
  have hbF (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ b n := by
    filter_upwards [hb] with x hx
    simp only [F, a, b, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_real, div_mul_eq_mul_div]
    gcongr
  have hf (n : ℕ) : AEStronglyMeasurable (F n) μ := by unfold F; fun_prop
  have he (x : ℝ) : HasSum (fun n ↦ F n x) (Complex.exp ((t : ℂ) * x * Complex.I)) := by
    rw [Complex.exp_eq_exp_ℂ]
    refine (NormedSpace.expSeries_div_hasSum_exp _).congr_fun fun n ↦ ?_
    simp only [F, a, Complex.ofReal_pow, mul_pow]
    ring
  rw [charFun_apply_real]
  have h := hasSum_integral_of_dominated_convergence (F := F)
    (f := fun x ↦ Complex.exp ((t : ℂ) * x * Complex.I))
    (fun n _ ↦ b n) hf hbF (Eventually.of_forall fun _ ↦ hb')
    (integrable_const (∑' n, b n)) (Eventually.of_forall he)
  refine h.congr_fun fun n ↦ ?_
  simp only [F, integral_const_mul, integral_complex_ofReal, a]

theorem bounded_measure_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {B : ℝ}
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ B)
    (hm : ∀ n : ℕ, ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  have h := bounded_charFun_series μ hμ t
  simp_rw [hm] at h
  exact h.unique (bounded_charFun_series ν hν t)

variable {E : Type*} [MeasurableSpace E] {A : Set E} {s : ℝ}

theorem stick_cell_eq_of_recurrence (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (hA : MeasurableSet A) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ 1)
    (hm : ∀ n : ℕ, (s + n) * (∫ x, x ^ (n + 1) ∂ν) =
      (s * q.real A + n) * (∫ x, x ^ n ∂ν)) :
    (stickLaw s hs q).map (cell A) = ν := by
  let μ := stickLaw s hs q
  have he (n : ℕ) : (∫ p, cell A p ^ n ∂μ) = ∫ x, x ^ n ∂ν := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply mul_left_cancel₀ (show s + n ≠ 0 by positivity)
      exact (cell_moment_step hs q hA n).trans
        ((congrArg (fun t ↦ (s * q.real A + n) * t) ih).trans (hm n).symm)
  refine bounded_measure_ext (B := 1) ?_ hν (fun n ↦ ?_)
  · rw [ae_map_iff (measurable_cell hA).aemeasurable (by measurability)]
    filter_upwards with p
    simpa using cell_pow_bound A p 1
  · rw [integral_map (measurable_cell hA).aemeasurable
      (show Measurable (fun x : ℝ ↦ x ^ n) from by fun_prop).aestronglyMeasurable]
    exact he n

theorem beta_moment_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (a + b + n) * (∫ x, x ^ (n + 1) ∂betaMeasure a b) =
      (a + n) * (∫ x, x ^ n ∂betaMeasure a b) := by
  have h (k : ℕ) := beta_mixed_moment ha hb k 0
  simp only [Nat.cast_zero, add_zero, pow_zero, mul_one] at h
  rw [h, h, Nat.cast_succ, ← add_assoc a, beta_add_left (by positivity) hb,
    show a + n + b = a + b + n by ring]
  have h₁ := beta_pos ha hb
  have h₂ : 0 < a + b + n := by positivity
  field_simp

theorem stickLaw_beta (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] :
    BetaMarginals (stickLaw s hs q) (evaluation E) q s := by
  intro A hA
  split
  · next h₀ =>
      apply stick_cell_eq_of_recurrence hs q hA
      · simp
      · intro n
        cases n <;> simp [h₀]
  split
  · next h₁ =>
      apply stick_cell_eq_of_recurrence hs q hA
      · simp
      · intro n
        simp [h₁]
  · next h₀ h₁ =>
      have hu : 0 < q.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm h₀)
      have hv : q.real A < 1 := lt_of_le_of_ne measureReal_le_one h₁
      have ha : 0 < s * q.real A := mul_pos hs hu
      have hb : 0 < s * (1 - q.real A) := mul_pos hs (sub_pos.mpr hv)
      let := isProbabilityMeasureBeta ha hb
      apply stick_cell_eq_of_recurrence hs q hA
      · filter_upwards [beta_open_interval _ _] with x hx
        rw [Real.norm_of_nonneg hx.1.le]
        exact hx.2.le
      · intro n
        have h := beta_moment_step ha hb n
        rwa [show s * q.real A + s * (1 - q.real A) = s by ring] at h

end CovarianceLoss.Dirichlet
