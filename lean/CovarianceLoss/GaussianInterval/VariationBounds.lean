import CovarianceLoss.GaussianInterval.DisplacementTest
import CovarianceLoss.Intervention.CountableLimit










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open scoped ENNReal RealInnerProductSpace

section Events

variable {E : Type*} [MeasurableSpace E] (P Q : Measure E) [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q]

theorem abs_real_sub_le_half_tvDist {A : Set E} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ tvDist P Q / 2 := by
  have hf : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have h1 (q : Measure E) [IsProbabilityMeasure q] :
      ∫ y, (A.indicator (fun _ => (1 : ℝ)) y - 1 / 2) ∂q = q.real A - 1 / 2 := by
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator hA) (integrable_const _),
      integral_indicator_const _ hA, integral_const, probReal_univ]
    simp
  have h := norm_integral_sub_le_tvDist (P := P) (Q := Q)
    (g := fun y => A.indicator (fun _ => (1 : ℝ)) y - 1 / 2) (hf.sub_const _).stronglyMeasurable
    (δ := 1 / 2) fun y => by
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy, Real.norm_eq_abs]
        norm_num
      · rw [indicator_of_notMem hy, Real.norm_eq_abs]
        norm_num
  rw [h1, h1, sub_sub_sub_cancel_right, Real.norm_eq_abs] at h
  linarith



theorem half_tvDist_isGreatest :
    IsGreatest {r : ℝ | ∃ A, MeasurableSet A ∧ |P.real A - Q.real A| = r} (tvDist P Q / 2) := by
  constructor
  · obtain ⟨A, h⟩ := exists_isHahnDecomposition P Q
    refine ⟨A, h.measurableSet, ?_⟩
    have he : tvDist P Q = 2 * (Q.real A - P.real A) := by
      rw [h.tvDist_eq, probReal_compl_eq_one_sub h.measurableSet,
        probReal_compl_eq_one_sub h.measurableSet]
      ring
    rw [abs_of_nonpos (by linarith [tvDist_nonneg (μ := P) (ν := Q)])]
    linarith
  · rintro _ ⟨A, hA, rfl⟩
    exact abs_real_sub_le_half_tvDist P Q hA

theorem half_tvDist_eq_sSup :
    tvDist P Q / 2 = sSup {r : ℝ | ∃ A, MeasurableSet A ∧ |P.real A - Q.real A| = r} :=
  (half_tvDist_isGreatest P Q).csSup_eq.symm

 
theorem half_tvDist_le_of_events {c : ℝ}
    (h : ∀ A, MeasurableSet A → |P.real A - Q.real A| ≤ c) : tvDist P Q / 2 ≤ c := by
  obtain ⟨A, hA, h1⟩ := (half_tvDist_isGreatest P Q).1
  exact h1 ▸ h A hA

end Events

section Covariance

variable {E : Type*} [MeasurableSpace E] (P Q : Measure E) [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Φ : E → H} {B : ℝ}

 
theorem traceNormLE_integral_rankOne_sub (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    TraceNormLE (∫ y, rankOne ℝ (Φ y) (Φ y) ∂P - ∫ y, rankOne ℝ (Φ y) (Φ y) ∂Q)
      (tvDist P Q * B ^ 2) := by
  simpa only [mul_comm (B ^ 2)] using traceNormLE_integral_rankOne_sub_tvDist hΦ hB P Q

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

 
theorem traceNormLE_featureCovariance_sub (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    TraceNormLE (featureCovariance P Φ - featureCovariance Q Φ)
      (6 * B ^ 2 * (tvDist P Q / 2)) := by
  rw [show 6 * B ^ 2 * (tvDist P Q / 2) = 3 * B ^ 2 * tvDist P Q by ring]
  exact traceNormLE_featureCovariance_sub_tvDist hΦ hB P Q

 
theorem traceNorm_featureCovariance_sub_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    traceNorm (featureCovariance P Φ - featureCovariance Q Φ) ≤
      ENNReal.ofReal (6 * B ^ 2 * (tvDist P Q / 2)) :=
  (traceNorm_le_ofReal_iff (mul_nonneg (by positivity)
    (div_nonneg tvDist_nonneg two_pos.le))).2 (traceNormLE_featureCovariance_sub P Q hΦ hB)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem abs_featureVariance_sub_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    |featureVariance P Φ - featureVariance Q Φ| ≤ 6 * B ^ 2 * (tvDist P Q / 2) := by
  have hn (r : Measure E) [IsProbabilityMeasure r] : ‖∫ y, Φ y ∂r‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := r) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hn P)
  have h1 := norm_integral_sub_le_tvDist (P := P) (Q := Q) (g := fun y => ‖Φ y‖ ^ 2)
    (hΦ.norm.pow 2) (δ := B ^ 2) fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB y) 2
  have h2 := norm_integral_sub_le_tvDist (P := P) (Q := Q) hΦ hB
  have h3 : |‖∫ y, Φ y ∂P‖ ^ 2 - ‖∫ y, Φ y ∂Q‖ ^ 2| ≤ 2 * B * (tvDist P Q * B) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (by linarith [hn P, hn Q]) ((abs_norm_sub_norm_le _ _).trans h2)
      (abs_nonneg _) (by positivity)
  have he : featureVariance P Φ - featureVariance Q Φ =
      (∫ y, ‖Φ y‖ ^ 2 ∂P - ∫ y, ‖Φ y‖ ^ 2 ∂Q) -
        (‖∫ y, Φ y ∂P‖ ^ 2 - ‖∫ y, Φ y ∂Q‖ ^ 2) := by
    rw [featureVariance, featureVariance]
    ring
  rw [he]
  rw [Real.norm_eq_abs] at h1
  refine (abs_sub _ _).trans ((add_le_add h1 h3).trans_eq ?_)
  ring

end Covariance

end CovarianceLoss.GaussianInterval
