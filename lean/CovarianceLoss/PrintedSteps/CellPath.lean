import CovarianceLoss.GaussianInterval.WindowJointLimit


















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open scoped Topology

universe u

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a) {J : ℕ} {c : E → Fin (J + 1)}

 
theorem integral_cell_opinion (hc : Measurable c) (v : Fin (J + 1) → ℝ) {n : ℕ} (x : Fin n → E) :
    ∫ y, v (c y) ∂((polyaRule Q₀ ha).opinion n x) = ∑ j, cellOpinion Q₀ a c x j * v j := by
  have hm := measurable_comp_cell hc v
  rw [integral_polyaRule_opinion Q₀ ha hm.stronglyMeasurable
    (integrable_of_abs_le hm (abs_comp_cell_le c v)) n x, integral_comp_cell Q₀ hc v,
    sum_comp_eq_sum_cellCount x c v, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [HarmonicRule.cellOpinion]
  ring

 
theorem variance_cell_opinion (hc : Measurable c) (v : Fin (J + 1) → ℝ) {n : ℕ} (x : Fin n → E) :
    Var[fun y => v (c y); (polyaRule Q₀ ha).opinion n x] = cellForm (cellOpinion Q₀ a c x) v := by
  rw [variance_eq_sub (memLp_two_of_abs_le (measurable_comp_cell hc v) (abs_comp_cell_le c v)),
    cellForm]
  simp only [Pi.pow_apply]
  rw [integral_cell_opinion Q₀ ha hc v x, integral_cell_opinion Q₀ ha hc (fun j => v j ^ 2) x]

variable [StandardBorelSpace E] [Nonempty E]




theorem tendsto_cellError_charFun (hc : Measurable c) {ω : ℕ → E} {p : Fin (J + 1) → ℝ}
    (hω : Tendsto (fun n : ℕ => cellOpinion Q₀ a c (samplePrefix n ω)) atTop (𝓝 p))
    (u : Fin (J + 1) → ℝ) :
    Tendsto (fun n : ℕ => ∫ m, Complex.exp (((∑ j, √n * (cellVector c m j -
        cellOpinion Q₀ a c (samplePrefix n ω) j) * u j : ℝ) : ℂ) * Complex.I)
          ∂(stickLaw (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))))
      atTop (𝓝 (Real.exp (-(1 / 2 * cellForm p u)) : ℂ)) := by
  have hm := measurable_comp_cell hc u
  have hB := abs_comp_cell_le c u
  have h1 : Tendsto (fun n : ℕ => cellForm (cellOpinion Q₀ a c (samplePrefix n ω)) u) atTop
      (𝓝 (cellForm p u)) := ((continuous_cellForm u).tendsto p).comp hω
  have h2 (n : ℕ) : featureVariance ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))
      (fun y => u (c y)) = cellForm (cellOpinion Q₀ a c (samplePrefix n ω)) u := by
    rw [featureVariance_eq_variance (memLp_two_of_abs_le hm hB), variance_cell_opinion Q₀ ha hc]
  have h3 : 0 ≤ cellForm p u := ge_of_tendsto' h1 fun n => by
    rw [← variance_cell_opinion Q₀ ha hc]
    exact variance_nonneg _ _
  have h4 : cellForm p u ≤ (∑ j, |u j|) ^ 2 := le_of_tendsto' h1 fun n => by
    rw [← h2 n]
    exact featureVariance_le hB _
  have h5 : Tendsto (fun n : ℕ => |featureVariance ((polyaRule Q₀ ha).opinion n
      (samplePrefix n ω)) (fun y => u (c y)) - cellForm p u|) atTop (𝓝 0) := by
    simp only [h2]
    have h6 := (h1.sub_const (cellForm p u)).abs
    rwa [sub_self, abs_zero] at h6
  simp only [← latentError_comp_cell Q₀ ha hc u]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_gaussianError ha.le tendsto_id tendsto_const_nhds h5 1 (∑ j, |u j|))
  have h7 := (polyaRule Q₀ ha).stick_charFun_le ha hm hB n (samplePrefix n ω) h3 h4 1
  rw [charFun_scaledStickLaw_one ha _ hm, one_pow] at h7
  exact h7

variable {P : Measure E} [IsProbabilityMeasure P]

include ha

omit [Nonempty E] in


theorem ae_tendsto_cellOpinion (hc : Measurable c) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => cellOpinion Q₀ a c (samplePrefix n ω)) atTop
        (𝓝 fun j => P.real (c ⁻¹' {j})) := by
  have h1 (j : Fin (J + 1)) := ae_tendsto_integral_polyaRule Q₀ ha (P := P)
    (measurable_comp_cell hc (Pi.single j 1)) (abs_comp_cell_le c (Pi.single j 1))
  have h2 (w : Fin (J + 1) → ℝ) (j : Fin (J + 1)) :
      ∑ i, w i * (Pi.single j 1 : Fin (J + 1) → ℝ) i = w j := by
    simp [Pi.single_apply]
  filter_upwards [ae_all_iff.2 h1] with ω hω
  refine tendsto_pi_nhds.2 fun j => ?_
  have h3 := hω j
  rw [integral_comp_cell P hc, h2 (fun j => P.real (c ⁻¹' {j}))] at h3
  refine h3.congr fun n => ?_
  rw [integral_cell_opinion Q₀ ha hc, h2]

 
theorem ae_forall_tendsto_cellError_charFun (hc : Measurable c) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ u : Fin (J + 1) → ℝ,
      Tendsto (fun n : ℕ => ∫ m, Complex.exp (((∑ j, √n * (cellVector c m j -
          cellOpinion Q₀ a c (samplePrefix n ω) j) * u j : ℝ) : ℂ) * Complex.I)
            ∂(stickLaw (a + n) (by positivity) ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))))
        atTop (𝓝 (Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) u)) : ℂ)) := by
  filter_upwards [ae_tendsto_cellOpinion Q₀ ha (P := P) hc] with ω hω u
  exact tendsto_cellError_charFun Q₀ ha hc hω u

end CovarianceLoss.PrintedSteps
