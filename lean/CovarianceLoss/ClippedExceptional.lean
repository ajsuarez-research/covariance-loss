import CovarianceLoss.ClippedFourth
import CovarianceLoss.ClippedRule
import CovarianceLoss.GaussianInterval.BootstrapLimit
import CovarianceLoss.GaussianInterval.ExitCoupling

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

open HarmonicRule

universe u

theorem second_moment_submeasure {μ ν : Measure ℝ} (hle : μ ≤ ν)
    (hν : (∫⁻ x, ENNReal.ofReal (x ^ 4) ∂ν) ≤ 3) :
    (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ) ≤ (3 * μ univ) ^ (1 / 2 : ℝ) := by
  have h := lintegral_abs_mul_le (μ := μ) (X := fun x => x ^ 2)
    (Y := fun _ => (1 : ℝ)) (by fun_prop) measurable_const
  simp only [mul_one, abs_of_nonneg (sq_nonneg (_ : ℝ)), ← pow_mul, Nat.reduceMul, one_pow,
    ENNReal.ofReal_one, lintegral_one] at h
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact h.trans (mul_le_mul_left (ENNReal.rpow_le_rpow
    ((lintegral_mono' hle fun _ => le_rfl).trans hν) (by norm_num)) _)

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [MeasurableEq E]
  {a c : ℝ} {g : E → ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
  (ha : 0 < a) (hc : 0 ≤ c) (hg : Measurable g)

theorem repeat_probability [NullSingletonClass Q₀] {n : ℕ} {x : Fin n → E}
    (hi : Function.Injective x) :
    let R := rule Q₀ ha hc hg
    let μ := continuation (R.future n) x
    let S := {p : ℕ → E | p 0 ∈ range x}
    μ.real S = n / (a+n) ∧ μ.real Sᶜ = a / (a+n) := by
  intro R μ S
  have h₁ : μ.real S = n / (a+n) := by
    unfold μ S R
    rw [real_continuation_zero _ _ _ (finite_range x).measurableSet, rule_opinion Q₀ ha hc hg hi,
      ← real_continuation_zero _ _ _ (finite_range x).measurableSet]
    exact real_repeat_polyaRule Q₀ ha x
  refine ⟨h₁, ?_⟩
  rw [probReal_compl_eq_one_sub (measurableSet_repeatPaths x), h₁]
  field_simp
  ring

theorem off_repeat_second_moment [NullSingletonClass Q₀] (hg1 : ∀ z, g z ^ 2 = 1)
    {n : ℕ} {x : Fin n → E} (hi : Function.Injective x) :
    let R := rule Q₀ ha hc hg
    let μ := continuation (R.future n) x
    let S := {p : ℕ → E | p 0 ∈ range x}
    let D := fun p => √n * (pathTerminal (R.future n) g x p - R.predictiveMean g n x)
    (∫⁻ p in Sᶜ, ENNReal.ofReal (D p ^ 2) ∂μ) ≤
      ENNReal.ofReal (√(3 * a / (a+n))) := by
  intro R μ S D
  have hd : Measurable D := ((measurable_pathTerminal_right (R.future n) hg x).sub_const _).const_mul _
  have he : μ.map D = centredErrorLaw (R.terminalLaw g) n x := by
    rw [centredErrorLaw, R.integral_terminalLaw ha hg (abs_le_one_of_sq_eq_one hg1),
      R.terminalLaw_apply hg, Measure.map_map (by fun_prop) (measurable_pathTerminal_right _ hg x)]
    rfl
  have hμ : (μ.restrict Sᶜ).map D ≤ μ.map D :=
    Measure.map_mono (Measure.restrict_le_self) hd
  have hp : ((μ.restrict Sᶜ).map D) univ = ENNReal.ofReal (a / (a+n)) := by
    rw [Measure.map_apply hd MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
      ← (repeat_probability Q₀ ha hc hg hi).2, ofReal_measureReal (measure_ne_top _ _)]
  have h := second_moment_submeasure hμ (he.symm ▸ centred_fourth R ha hg hg1 n x)
  rw [hp, lintegral_map (by fun_prop) hd] at h
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    mul_div_assoc, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ENNReal.ofReal_ofNat]
  exact h

end CovarianceLoss.GaussianInterval.Clipped
