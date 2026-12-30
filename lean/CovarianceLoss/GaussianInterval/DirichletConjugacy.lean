import CovarianceLoss.GaussianInterval.DirichletAggregation
import CovarianceLoss.GaussianInterval.PartitionRoute










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.Dirichlet
open scoped ENNReal

variable {J : Type*} {α : J → ℝ}

theorem add_single_nonneg [DecidableEq J] (hα : ∀ j, 0 ≤ α j) (j i : J) :
    0 ≤ (α + Pi.single j (1 : ℝ) : J → ℝ) i := by
  have h : (0 : J → ℝ) ≤ Pi.single j 1 := Pi.single_nonneg.2 zero_le_one
  exact add_nonneg (hα i) (h i)

variable [Fintype J]

 
theorem ae_nonneg_gammaNormalizedLaw (hα : ∀ j, 0 ≤ α j) :
    ∀ᵐ w ∂(gammaNormalizedLaw α), ∀ j, 0 ≤ w j := by
  refine ae_all_iff.2 fun j => ?_
  have hj : MeasurableSet {w : J → ℝ | 0 ≤ w j} :=
    measurableSet_le measurable_const (measurable_pi_apply j)
  rw [gammaNormalizedLaw, ae_map_iff measurable_gammaNormalized.aemeasurable hj]
  filter_upwards [ae_all_iff.2 (ae_gammaVector_nonneg hα)] with x hx
  exact div_nonneg (hx j) (Finset.sum_nonneg fun i _ => hx i)

variable [DecidableEq J]

theorem sum_add_single (α : J → ℝ) (j : J) :
    ∑ i, (α + Pi.single j (1 : ℝ) : J → ℝ) i = ∑ i, α i + 1 := by
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib, Finset.sum_pi_single', ite_eq_left (Finset.mem_univ j)]

theorem mul_prod_ascPochhammer (α : J → ℝ) (m : J → ℕ) (j : J) :
    α j * ∏ i, (ascPochhammer ℝ (m i)).eval ((α + Pi.single j (1 : ℝ) : J → ℝ) i) =
      ∏ i, (ascPochhammer ℝ ((m + Pi.single j 1 : J → ℕ) i)).eval (α i) := by
  set F : J → ℝ := fun i => (ascPochhammer ℝ (m i)).eval ((α + Pi.single j (1 : ℝ) : J → ℝ) i)
  set G : J → ℝ := fun i => (ascPochhammer ℝ ((m + Pi.single j 1 : J → ℕ) i)).eval (α i)
  have h1 : α j * F j = G j := by
    simp only [F, G, Pi.add_apply, Pi.single_eq_same]
    rw [ascPochhammer_eval_succ, ascPochhammer_succ_eval]
  have h2 : ∏ i ∈ Finset.univ.erase j, F i = ∏ i ∈ Finset.univ.erase j, G i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [F, G, Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
  change α j * ∏ i, F i = ∏ i, G i
  rw [← Finset.mul_prod_erase _ F (Finset.mem_univ j), ← Finset.mul_prod_erase _ G
    (Finset.mem_univ j), ← mul_assoc, h1, h2]



theorem gammaNormalizedLaw_withDensity (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j) (j : J) :
    (gammaNormalizedLaw α).withDensity (fun w => ENNReal.ofReal (w j)) =
      ENNReal.ofReal (α j / ∑ i, α i) • gammaNormalizedLaw (α + Pi.single j 1) := by
  have := isProbabilityMeasure_gammaNormalizedLaw hα
  have := isProbabilityMeasure_gammaNormalizedLaw (add_single_nonneg hα j)
  have hbound := ae_abs_gammaNormalizedLaw_le hα
  have hi : Integrable (fun w : J → ℝ => w j) (gammaNormalizedLaw α) :=
    Integrable.of_bound (measurable_pi_apply j).aestronglyMeasurable 1
      (hbound.mono fun w hw => hw j)
  have := isFiniteMeasure_withDensity_ofReal hi.2
  have := Measure.smul_finite (gammaNormalizedLaw (α + Pi.single j 1))
    (c := ENNReal.ofReal (α j / ∑ i, α i)) ENNReal.ofReal_ne_top
  refine bounded_pi_measure_ext zero_le_one
    ((withDensity_absolutelyContinuous _ _).ae_le hbound)
    (Measure.ae_smul_measure (ae_abs_gammaNormalizedLaw_le (add_single_nonneg hα j)) _) fun m => ?_
  have hm : AEMeasurable (fun w : J → ℝ => ENNReal.ofReal (w j)) (gammaNormalizedLaw α) :=
    (ENNReal.measurable_ofReal.comp (measurable_pi_apply j)).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm
      (ae_of_all _ fun w => ENNReal.ofReal_lt_top), integral_smul_measure,
    ENNReal.toReal_ofReal (div_nonneg (hα j) hs.le),
    integral_prod_pow_gammaNormalizedLaw (add_single_nonneg hα j)
      (by rw [sum_add_single]; positivity), sum_add_single]
  have h1 : ∫ w, (ENNReal.ofReal (w j)).toReal • ∏ i, w i ^ m i ∂(gammaNormalizedLaw α) =
      ∫ w, ∏ i, w i ^ (m + Pi.single j 1 : J → ℕ) i ∂(gammaNormalizedLaw α) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_gammaNormalizedLaw hα] with w hw
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [ENNReal.toReal_ofReal (hw j), smul_eq_mul, mul_comm]
    congr 1
    rw [Finset.prod_eq_single j (fun i _ hij => by rw [Pi.single_eq_of_ne hij, pow_zero])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, pow_one]
  have h2 : ∑ i, (m + Pi.single j 1 : J → ℕ) i = ∑ i, m i + 1 := by
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, Finset.sum_pi_single', ite_eq_left (Finset.mem_univ j)]
  rw [h1, integral_prod_pow_gammaNormalizedLaw hα hs, ← mul_prod_ascPochhammer, h2, smul_eq_mul,
    ascPochhammer_succ_eval, ← ascPochhammer_eval_succ, div_mul_div_comm]

 
theorem gammaNormalizedLaw_eq_sum (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j) :
    gammaNormalizedLaw α = ∑ j, ENNReal.ofReal (α j / ∑ i, α i) •
      gammaNormalizedLaw (α + Pi.single j 1) := by
  simp only [← gammaNormalizedLaw_withDensity hα hs]
  ext A hA
  rw [sum_apply]
  simp only [withDensity_apply _ hA]
  rw [← lintegral_finsetSum _ fun j _ => by fun_prop, ← setLIntegral_one]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_nonneg_gammaNormalizedLaw hα, ae_sum_gammaNormalizedLaw hα hs] with w hw h1
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hw j, h1, ENNReal.ofReal_one]

 
theorem gammaNormalizedLaw_single (j : J) {r : ℝ} (hr : 0 < r) :
    gammaNormalizedLaw (Pi.single j r) = Measure.dirac (Pi.single j 1 : J → ℝ) := by
  have h : (0 : J → ℝ) ≤ Pi.single j r := Pi.single_nonneg.2 hr.le
  have := isProbabilityMeasure_gammaVectorMeasure h
  have h1 : ∀ i, i ≠ j → ∀ᵐ x ∂(gammaVectorMeasure (Pi.single j r : J → ℝ)), x i = 0 := by
    intro i hi
    have h2 := gammaVectorMeasure_map_eval h i
    rw [Pi.single_eq_of_ne hi, gammaMeasure0, ite_eq_left rfl] at h2
    refine ae_of_ae_map (f := Function.eval i) (measurable_pi_apply i).aemeasurable
      (p := fun y => y = 0) ?_
    rw [h2, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  have h3 : ∀ᵐ x ∂(gammaVectorMeasure (Pi.single j r : J → ℝ)), ∀ i, i ≠ j → x i = 0 := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : i = j
    · exact ae_of_all _ fun x h => absurd hi h
    · exact (h1 i hi).mono fun x hx _ => hx
  have h4 : 0 < gammaTotal (Pi.single j r : J → ℝ) := by
    rw [gammaTotal, Finset.sum_pi_single', ite_eq_left (Finset.mem_univ j)]
    exact hr
  have h5 : gammaNormalized =ᵐ[gammaVectorMeasure (Pi.single j r : J → ℝ)]
      fun _ => (Pi.single j 1 : J → ℝ) := by
    filter_upwards [h3, ae_gammaTotal_pos h h4] with x hx hT
    have h6 : gammaTotal x = x j :=
      Finset.sum_eq_single j (fun i _ hi => hx i hi) fun hj => absurd (Finset.mem_univ j) hj
    funext i
    rw [gammaNormalized]
    by_cases hi : i = j
    · subst hi
      rw [Pi.single_eq_same, h6, div_self (h6 ▸ hT.ne')]
    · rw [Pi.single_eq_of_ne hi, hx i hi, zero_div]
  rw [gammaNormalizedLaw, Measure.map_congr h5, Measure.map_const, measure_univ, one_smul]



theorem gammaNormalizedLaw_add_single (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j) (j : J) :
    ((betaMeasure (∑ i, α i) 1).prod (gammaNormalizedLaw α)).map
      (fun p => p.1 • p.2 + (1 - p.1) • (Pi.single j 1 : J → ℝ)) =
        gammaNormalizedLaw (α + Pi.single j 1) := by
  have h : (0 : J → ℝ) ≤ Pi.single j 1 := Pi.single_nonneg.2 zero_le_one
  have h1 : ∑ i, (Pi.single j 1 : J → ℝ) i = 1 := by
    rw [Finset.sum_pi_single', ite_eq_left (Finset.mem_univ j)]
  have := isProbabilityMeasure_gammaNormalizedLaw hα
  have := isProbabilityMeasureBeta hs one_pos
  have h2 := gammaNormalizedLaw_add hα h hs (by rw [h1]; exact one_pos)
  have h3 : Measurable fun w : J → ℝ => (w, (Pi.single j 1 : J → ℝ)) :=
    measurable_id.prodMk measurable_const
  have h4 := Measure.map_prod_map (betaMeasure (∑ i, α i) 1) (gammaNormalizedLaw α) measurable_id h3
  rw [Measure.map_id] at h4
  rw [h1, gammaNormalizedLaw_single j one_pos, Measure.prod_dirac, h4,
    Measure.map_map (by fun_prop) (measurable_id.prodMap h3)] at h2
  exact h2

end CovarianceLoss.GaussianInterval
