import CovarianceLoss.GaussianInterval.CeilingConditions
import CovarianceLoss.GaussianInterval.FourPoint













namespace CovarianceLoss.GaussianInterval.FourPoint

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal

variable {t : ℝ} [ht : Fact (1 < t)] {a : ℝ} (ha : 0 < a)

 
def farEvent (t : ℝ) : Set (FourPoint t) := {x | |(x : ℝ)| = t}

omit ht in
theorem measurableSet_farEvent : MeasurableSet (farEvent t) :=
  (Set.toFinite _).measurableSet

theorem farEvent_values : posNear t ∉ farEvent t ∧ posFar t ∈ farEvent t ∧
    negNear t ∉ farEvent t ∧ negFar t ∈ farEvent t := by
  have h1 := ht.out
  refine ⟨?_, ?_, ?_, abs_negFar h1⟩ <;>
    simp only [farEvent, mem_ofPred_eq, posNear, posFar, negNear, abs_neg, abs_one]
  · exact h1.ne
  · exact abs_of_pos (by linarith)
  · exact h1.ne

 
theorem law_farEvent : (law t).real (farEvent t) = 1 / (t + 1) := by
  have h1 := ht.out
  have h2 : t + 1 ≠ 0 := by linarith
  obtain ⟨h3, h4, h5, h6⟩ := farEvent_values (t := t)
  rw [← integral_event measurableSet_farEvent, integral_law, indicator_of_notMem h3,
    indicator_of_mem h4, indicator_of_notMem h5, indicator_of_mem h6]
  field_simp
  norm_num

 
theorem opinion_farEvent (n : ℕ) (x : Fin n → FourPoint t) :
    ((rule t ha).opinion n x).real (farEvent t) = 1 / 2 := by
  have hn : (0 : ℝ) < a + n := by positivity
  obtain ⟨h3, h4, h5, h6⟩ := farEvent_values (t := t)
  have h7 (y : FourPoint t) :
      cellMean (kernel t) (indicator (farEvent t) fun _ => (1 : ℝ)) y = 1 / 2 := by
    rw [cellMean, integral_kernel, indicator_of_notMem h3, indicator_of_mem h4,
      indicator_of_notMem h5, indicator_of_mem h6]
    split_ifs <;> norm_num
  have h8 := HarmonicRule.integral_ofCellKernel_opinion ha (isCellKernel (t := t))
    (measurable_event measurableSet_farEvent) (abs_event_le (farEvent t)) n x
  rw [integral_base, Finset.sum_congr rfl fun i _ => h7 (x i), indicator_of_notMem h3,
    indicator_of_mem h4, indicator_of_notMem h5, indicator_of_mem h6] at h8
  rw [← integral_event measurableSet_farEvent]
  refine h8.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring



theorem variance_farEvent (n : ℕ) (x : Fin n → FourPoint t) :
    Var[(farEvent t).indicator fun _ => (1 : ℝ); law t] = t / (t + 1) ^ 2 ∧
      Var[(farEvent t).indicator fun _ => (1 : ℝ); (rule t ha).opinion n x] = 1 / 4 ∧
      Var[(farEvent t).indicator fun _ => (1 : ℝ); (rule t ha).opinion n x] =
        Var[(farEvent t).indicator fun _ => (1 : ℝ); law t] + ((t - 1) / (2 * (t + 1))) ^ 2 := by
  have h1 := ht.out
  have h2 : t + 1 ≠ 0 := by linarith
  have h3 : Var[(farEvent t).indicator fun _ => (1 : ℝ); law t] = t / (t + 1) ^ 2 := by
    rw [variance_event measurableSet_farEvent, law_farEvent]
    field_simp
    ring
  have h4 : Var[(farEvent t).indicator fun _ => (1 : ℝ); (rule t ha).opinion n x] = 1 / 4 := by
    have h5 : IsProbabilityMeasure ((rule t ha).opinion n x) :=
      ((rule t ha).markov_opinion n).isProbabilityMeasure x
    rw [variance_event measurableSet_farEvent, opinion_farEvent]
    norm_num
  refine ⟨h3, h4, ?_⟩
  rw [h3, h4]
  field_simp
  ring




theorem indicator_ceiling_fails :
    (law t).real (farEvent t) ∈ Ioo (0 : ℝ) 1 ∧
    (∀ (n : ℕ) (x : Fin n → FourPoint t),
      ((rule t ha).opinion n x).real (farEvent t) = 1 / 2) ∧
    (law t).real (farEvent t) ≠ 1 / 2 ∧
    ¬VanishesInProbability (law t) fun n x => ENNReal.ofReal
      (Var[(farEvent t).indicator fun _ => (1 : ℝ); (rule t ha).opinion n x] -
        Var[(farEvent t).indicator fun _ => (1 : ℝ); law t]) := by
  have h1 := ht.out
  have h2 : 0 < t + 1 := by linarith
  refine ⟨?_, opinion_farEvent ha, ?_, fun h => ?_⟩
  · rw [law_farEvent]
    exact ⟨by positivity, (div_lt_one h2).2 (by linarith)⟩
  · rw [law_farEvent]
    exact (one_div_lt_one_div_of_lt two_pos (by linarith)).ne
  · have h3 : 0 < ((t - 1) / (2 * (t + 1))) ^ 2 := by
      have : 0 < t - 1 := by linarith
      positivity
    have h4 := h _ (ENNReal.ofReal_pos.2 h3)
    have h5 : ∀ n, {ω : ℕ → FourPoint t | ENNReal.ofReal (((t - 1) / (2 * (t + 1))) ^ 2) ≤
        ENNReal.ofReal (Var[(farEvent t).indicator fun _ => (1 : ℝ);
          (rule t ha).opinion n (samplePrefix n ω)] -
            Var[(farEvent t).indicator fun _ => (1 : ℝ); law t])} = univ := fun n => by
      refine eq_univ_of_forall fun ω => ?_
      rw [mem_ofPred_eq, (variance_farEvent ha n _).2.2, add_sub_cancel_left]
    simp only [h5, measure_univ] at h4
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h4).symm

end CovarianceLoss.GaussianInterval.FourPoint
