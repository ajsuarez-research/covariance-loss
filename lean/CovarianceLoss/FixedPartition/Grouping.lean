import CovarianceLoss.GaussianInterval.StickPartition










namespace CovarianceLoss.FixedPartition

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval

variable {J : Type*} [Fintype J] {I : Type*} [Fintype I]

 
noncomputable def weightedSum (u : J → ℝ) : StrongDual ℝ (J → ℝ) :=
  ∑ j, u j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j

theorem weightedSum_apply (u w : J → ℝ) : weightedSum u w = ∑ j, w j * u j := by
  simp only [weightedSum, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mul_comm]

theorem weightedSum_single [DecidableEq J] (u : J → ℝ) (j : J) :
    weightedSum u (Pi.single j 1) = u j := by
  rw [weightedSum_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, one_mul]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, zero_mul]
  · exact fun h => absurd (Finset.mem_univ j) h




theorem map_weightedSum_eq_of_powerSums {α u : J → ℝ} {β w : I → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hβ : ∀ i, 0 ≤ β i) (hs : 0 < ∑ j, α j)
    (h : ∀ k : ℕ, ∑ j, α j * u j ^ k = ∑ i, β i * w i ^ k) :
    (gammaNormalizedLaw α).map (fun p => ∑ j, p j * u j) =
      (gammaNormalizedLaw β).map fun p => ∑ i, p i * w i := by
  classical
  have h0 : ∑ i, β i = ∑ j, α j := by simpa using (h 0).symm
  have := isProbabilityMeasure_gammaNormalizedLaw hα
  have := isProbabilityMeasure_gammaNormalizedLaw hβ
  have h1 := gammaNormalizedLaw_mixes hα hs (weightedSum u)
  have h2 := gammaNormalizedLaw_mixes hβ (h0.symm ▸ hs) (weightedSum w)
  have h3 : (fun k => ∑ i, β i / (∑ i, β i) * weightedSum w (Pi.single i 1) ^ k) =
      fun k => ∑ j, α j / (∑ j, α j) * weightedSum u (Pi.single j 1) ^ k := by
    funext k
    simp only [weightedSum_single, div_mul_eq_mul_div]
    rw [← Finset.sum_div, ← Finset.sum_div, h, h0]
  rw [h3, h0] at h2
  have h4 := mixes_unique hs h1 h2 (by simp) (by
    simp only [pow_zero, mul_one]
    rw [← Finset.sum_div, div_self hs.ne'])
  have hu : (fun p : J → ℝ => ∑ j, p j * u j) = weightedSum u :=
    funext fun p => (weightedSum_apply u p).symm
  have hw : (fun p : I → ℝ => ∑ i, p i * w i) = weightedSum w :=
    funext fun p => (weightedSum_apply w p).symm
  have hum : Measurable (weightedSum u) := (weightedSum u).continuous.measurable
  have hwm : Measurable (weightedSum w) := (weightedSum w).continuous.measurable
  rw [hu, hw]
  refine bounded_measure_ext (B := max ‖weightedSum u‖ ‖weightedSum w‖) ?_ ?_ fun n => ?_
  · rw [ae_map_iff hum.aemeasurable (measurableSet_le measurable_norm measurable_const)]
    filter_upwards [ae_abs_gammaNormalizedLaw_le hα] with p hp
    exact (abs_apply_le_of_abs_le _ hp).trans (le_max_left _ _)
  · rw [ae_map_iff hwm.aemeasurable (measurableSet_le measurable_norm measurable_const)]
    filter_upwards [ae_abs_gammaNormalizedLaw_le hβ] with p hp
    exact (abs_apply_le_of_abs_le _ hp).trans (le_max_right _ _)
  · have hn : Measurable fun y : ℝ => y ^ n := by fun_prop
    rw [integral_map hum.aemeasurable hn.aestronglyMeasurable,
      integral_map hwm.aemeasurable hn.aestronglyMeasurable]
    exact congrFun h4 n



theorem map_weightedSum_group [DecidableEq I] {α : J → ℝ} (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j)
    (g : J → I) (w : I → ℝ) : (gammaNormalizedLaw α).map (fun p => ∑ j, p j * w (g j)) =
      (gammaNormalizedLaw fun i => ∑ j with g j = i, α j).map fun p => ∑ i, p i * w i := by
  refine map_weightedSum_eq_of_powerSums hα (fun i => Finset.sum_nonneg fun j _ => hα j) hs
    fun k => ?_
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

end CovarianceLoss.FixedPartition
