import CovarianceLoss.GaussianInterval.VariationBounds









namespace CovarianceLoss.PrintedForms

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.GaussianInterval

variable {E : Type*} [MeasurableSpace E]

 
theorem isGreatest_integral_sub (P Q : Measure E) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    IsGreatest {r : ℝ | ∃ g : E → ℝ, Measurable g ∧ (∀ y, |g y| ≤ 1) ∧
        |∫ y, g y ∂P - ∫ y, g y ∂Q| = r}
      (2 * sSup {r : ℝ | ∃ A, MeasurableSet A ∧ |P.real A - Q.real A| = r}) := by
  rw [← half_tvDist_eq_sSup]
  have h2 : 2 * (tvDist P Q / 2) = tvDist P Q := by ring
  rw [h2]
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hA, h⟩ := (half_tvDist_isGreatest P Q).1
    refine ⟨fun y => 2 * A.indicator (fun _ => (1 : ℝ)) y - 1,
      ((measurable_const.indicator hA).const_mul 2).sub_const 1, fun y => ?_, ?_⟩
    · by_cases hy : y ∈ A <;> norm_num [hy]
    · have h1 (q : Measure E) [IsProbabilityMeasure q] :
          ∫ y, (2 * A.indicator (fun _ => (1 : ℝ)) y - 1) ∂q = 2 * q.real A - 1 := by
        rw [integral_sub (((integrable_const (1 : ℝ)).indicator hA).const_mul 2)
          (integrable_const _), integral_const_mul, integral_indicator_const _ hA, integral_const,
          probReal_univ]
        simp
      rw [h1 P, h1 Q,
        show 2 * P.real A - 1 - (2 * Q.real A - 1) = 2 * (P.real A - Q.real A) by ring,
        abs_mul, h, abs_two, h2]
  · rintro r ⟨g, hg, hb, rfl⟩
    have h := norm_integral_sub_le_tvDist (P := P) (Q := Q) hg.stronglyMeasurable (δ := 1) hb
    simpa using h

 
theorem two_mul_sSup_le_hellinger (P Q : Measure E) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    2 * sSup {r : ℝ | ∃ A, MeasurableSet A ∧ |P.real A - Q.real A| = r} ≤
      2 * √2 * hellingerDist P Q := by
  rw [← half_tvDist_eq_sSup, show 2 * (tvDist P Q / 2) = tvDist P Q by ring]
  exact tvDist_le_hellingerDist

end CovarianceLoss.PrintedForms
