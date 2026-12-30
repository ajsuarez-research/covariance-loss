import CovarianceLoss.GaussianInterval.CeilingConditions
import CovarianceLoss.GaussianInterval.FourPointRoute
import CovarianceLoss.PrintedForms.IntervalLimits
















namespace CovarianceLoss.PrintedForms

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.FourPoint
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {t : ℝ} [ht : Fact (1 < t)] {a : ℝ} (ha : 0 < a)



theorem tendsto_integral_opinion_sub (h : ℝ) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f (√n * (∫ y, value y ∂((rule t ha).opinion n x) -
        ∫ y, value y ∂(localTilt (law t) (score (law t) value) n h)))
          ∂(Measure.pi fun _ : Fin n => localTilt (law t) (score (law t) value) n h)) atTop
      (𝓝 (∫ y, f y ∂(gaussianReal 0 (((t + 1) / 2) ^ 2).toNNReal))) := by
  let T := fun (n : ℕ) (x : Fin n → FourPoint t) =>
    √n * (∫ y, value y ∂((rule t ha).opinion n x) -
      ∫ y, value y ∂(localTilt (law t) (score (law t) value) n h))
  have hT (n : ℕ) : Measurable (T n) := measurable_of_countable _
  have hg := isBoundedScore_score (P := law t) measurable_value abs_value_le variances_pos.1
  have h1 := tendsto_integral_of_Icc (Q := fun n =>
    (Measure.pi fun _ : Fin n => localTilt (law t) (score (law t) value) n h).map (T n))
    (G := gaussianReal 0 (((t + 1) / 2) ^ 2).toNNReal) ?_ (fun s u => ?_) f
  · refine h1.congr fun n => ?_
    rw [integral_map (hT n).aemeasurable f.continuous.aestronglyMeasurable]
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (h ^ 2 * (2 * t / √Var[value; law t]) ^ 2)] with n hn
    have := hg.isProbabilityMeasure_localTilt hn
    exact (Measure.isProbabilityMeasure_map_iff (hT n).aemeasurable).2 inferInstance
  · refine (tendsto_measure_opinion_sub ha h s u).congr fun n => ?_
    rw [Measure.map_apply (hT n) measurableSet_Icc]
    rfl



theorem converges_continuation_variance :
    ConvergesInProbability (law t) (fun n x =>
      ∫ z, (√n * (z - ∫ y, value y ∂((rule t ha).opinion n x))) ^ 2
        ∂((rule t ha).terminalLaw value n x)) (((t + 1) / 2) ^ 2) := by
  have h2 : ConvergesInProbability (law t) (fun n _ => (n : ℝ) / (a + n + 1)) 1 := by
    rw [convergesInProbability_iff]
    refine tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => ?_)
    have h3 := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (a + 1)
    have h4 := (h3.add_const 1).inv₀ (by norm_num)
    rw [zero_add, inv_one] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    field_simp
    ring
  refine ((converges_posMass (t := t) ha).comp₂ h2
    (φ := fun p => 4 * ((t + 1) / 2) ^ 2 * p.1 * (1 - p.1) * p.2) (by fun_prop)).congr
    (fun n x => ?_) ?_
  · rw [second_moment_terminalLaw ha n x]
    ring
  · ring

 
theorem tendsto_continuation_variance_localTilt (h : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt (law t) (score (law t) value) n h)
      {x | η ≤ |∫ z, (√n * (z - ∫ y, value y ∂((rule t ha).opinion n x))) ^ 2
        ∂((rule t ha).terminalLaw value n x) - ((t + 1) / 2) ^ 2|}) atTop (𝓝 0) :=
  (converges_continuation_variance ha).tendsto_localTilt (fun _ => measurable_of_countable _)
    measurable_value abs_value_le variances_pos.1 h hη

omit ht in
 
theorem converges_continuation_variance_three :
    ConvergesInProbability (law 3) (fun n x =>
      ∫ z, (√n * (z - ∫ y, value y ∂((rule 3 ha).opinion n x))) ^ 2
        ∂((rule 3 ha).terminalLaw value n x)) 4 :=
  (converges_continuation_variance ha).congr (fun _ _ => rfl) (by norm_num)

end CovarianceLoss.PrintedForms
