import CovarianceLoss.GaussianInterval.BootstrapLimit
import CovarianceLoss.GaussianInterval.DirichletMoments










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet
open scoped ENNReal NNReal Topology

 
theorem norm_log_one_sub_mul_I_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    ‖Complex.log (1 - u * Complex.I) + u * Complex.I - (u : ℂ) ^ 2 / 2‖ ≤ |u| ^ 3 := by
  have hz : ‖-(u * Complex.I)‖ = |u| := by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h1 := Complex.norm_log_sub_logTaylor_le 2 (z := -(u * Complex.I)) (by rw [hz]; linarith)
  have h2 : Complex.logTaylor (2 + 1) (-(u * Complex.I)) =
      -(u * Complex.I) + (u : ℂ) ^ 2 / 2 := by
    simp only [Complex.logTaylor_succ, Complex.logTaylor_zero, Pi.add_apply]
    have h3 := Complex.I_sq
    push_cast
    linear_combination (-(u : ℂ) ^ 2 / 2) * h3
  rw [h2, hz] at h1
  have h4 : Complex.log (1 - u * Complex.I) + u * Complex.I - (u : ℂ) ^ 2 / 2 =
      Complex.log (1 + -(u * Complex.I)) - (-(u * Complex.I) + (u : ℂ) ^ 2 / 2) := by
    rw [← sub_eq_add_neg]
    ring
  rw [h4]
  refine h1.trans ?_
  have h5 : (1 - |u|)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have h6 : 0 ≤ |u| ^ 3 := by positivity
  calc |u| ^ 3 * (1 - |u|)⁻¹ / ((2 : ℕ) + 1) ≤ |u| ^ 3 * 2 / ((2 : ℕ) + 1) := by gcongr
    _ ≤ |u| ^ 3 := by
        push_cast
        linarith

variable {J : Type*} [Fintype J]

 
def gammaSum (β α y : J → ℝ) : ℝ := ∑ j, β j * (y j - α j)

theorem measurable_gammaSum (β α : J → ℝ) : Measurable (gammaSum β α) :=
  Finset.measurable_fun_sum _ fun j _ => ((measurable_pi_apply j).sub_const _).const_mul _

theorem charFun_gammaSum {α : J → ℝ} (hα : ∀ j, 0 ≤ α j) (β : J → ℝ) (t : ℝ) :
    charFun ((gammaVectorMeasure α).map (gammaSum β α)) t =
      Complex.exp (∑ j, -(α j : ℂ) * (Complex.log (1 - (t * β j : ℝ) * Complex.I) +
        (t * β j : ℝ) * Complex.I)) := by
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  have h1 := charFun_rowSum (Q := fun j => gammaMeasure0 (α j) 1)
    (Z := fun j x => β j * (x - α j)) (fun j => by fun_prop) t
  rw [Complex.exp_sum]
  refine h1.trans (Finset.prod_congr rfl fun j _ => ?_)
  have h2 (x : ℝ) : Complex.exp (((t * (β j * (x - α j)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(α j : ℂ) * ((t * β j : ℝ) * Complex.I)) *
        Complex.exp (((t * β j : ℝ) : ℂ) * x * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [h2]
  rw [integral_const_mul, ← charFun_apply_real, charFun_gammaMeasure0 (hα j), ← Complex.exp_add]
  congr 1
  ring

 
theorem tendsto_gammaSum {α β : ℕ → J → ℝ} [∀ n, IsProbabilityMeasure (gammaVectorMeasure (α n))]
    (hα : ∀ n j, 0 ≤ α n j) (hβ : ∀ j, Tendsto (fun n => β n j) atTop (𝓝 0)) {v : ℝ≥0}
    (hv : Tendsto (fun n => ∑ j, β n j ^ 2 * α n j) atTop (𝓝 (v : ℝ))) :
    Tendsto (fun n => ((gammaVectorMeasure (α n)).map (gammaSum (β n) (α n))).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  simp only [Measure.coe_toProbabilityMeasure]
  simp only [charFun_gammaSum (hα _), charFun_gaussianReal]
  refine (Complex.continuous_exp.tendsto _).comp ?_
  have hu (j : J) : Tendsto (fun n => |t * β n j|) atTop (𝓝 0) := by
    simpa using ((hβ j).const_mul t).abs
  have hsmall : ∀ᶠ n in atTop, ∀ j, |t * β n j| ≤ 1 / 2 :=
    eventually_all.2 fun j => (hu j).eventually (ge_mem_nhds (by norm_num))
  have hR : Tendsto (fun n => ∑ j, -(α n j : ℂ) * (Complex.log (1 - (t * β n j : ℝ) * Complex.I) +
      (t * β n j : ℝ) * Complex.I - ((t * β n j : ℝ) : ℂ) ^ 2 / 2)) atTop (𝓝 0) := by
    have hb : Tendsto (fun n => (∑ j, |t * β n j|) * (t ^ 2 * ∑ j, β n j ^ 2 * α n j)) atTop
        (𝓝 0) := by
      have h1 := (tendsto_finsetSum Finset.univ fun j _ => hu j).mul (hv.const_mul (t ^ 2))
      simpa using h1
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hsmall] with n hn
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hα n j)]
    have h2 : β n j ^ 2 * α n j ≤ ∑ i, β n i ^ 2 * α n i :=
      Finset.single_le_sum (f := fun i => β n i ^ 2 * α n i)
        (fun i _ => mul_nonneg (sq_nonneg _) (hα n i)) (Finset.mem_univ j)
    calc α n j * _ ≤ α n j * |t * β n j| ^ 3 :=
          mul_le_mul_of_nonneg_left (norm_log_one_sub_mul_I_le (hn j)) (hα n j)
      _ = |t * β n j| * (t ^ 2 * (β n j ^ 2 * α n j)) := by
          rw [pow_succ, sq_abs]
          ring
      _ ≤ |t * β n j| * (t ^ 2 * ∑ i, β n i ^ 2 * α n i) := by gcongr
  have h1 (n : ℕ) : ∑ j, -(α n j : ℂ) * (Complex.log (1 - (t * β n j : ℝ) * Complex.I) +
      (t * β n j : ℝ) * Complex.I) = ((-(t ^ 2 / 2 * ∑ j, β n j ^ 2 * α n j) : ℝ) : ℂ) +
        ∑ j, -(α n j : ℂ) * (Complex.log (1 - (t * β n j : ℝ) * Complex.I) +
          (t * β n j : ℝ) * Complex.I - ((t * β n j : ℝ) : ℂ) ^ 2 / 2) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [h1]
  have h2 : Tendsto (fun n => ((-(t ^ 2 / 2 * ∑ j, β n j ^ 2 * α n j) : ℝ) : ℂ)) atTop
      (𝓝 ((-(t ^ 2 / 2 * (v : ℝ)) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hv.const_mul (t ^ 2 / 2)).neg
  have h3 := h2.add hR
  convert h3 using 2
  push_cast
  ring

end CovarianceLoss.GaussianInterval
