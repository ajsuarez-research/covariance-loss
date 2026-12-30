import CovarianceLoss.GaussianInterval.BrownianReflection
import CovarianceLoss.GaussianInterval.ExitDensity













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction Real Interval

section Extension

variable {z : ℝ}

 
noncomputable def foldLine (z x : ℝ) : ℝ :=
  2 * z / π * Real.arcsin (Real.sin (π / (2 * z) * x))

theorem continuous_foldLine (z : ℝ) : Continuous (foldLine z) := by
  unfold foldLine
  fun_prop

theorem foldLine_of_mem (hz : 0 < z) {x : ℝ} (hx : x ∈ Icc (-z) z) : foldLine z x = x := by
  have h1 : π / (2 * z) * z = π / 2 := by field_simp
  have h2 : 0 < π / (2 * z) := by positivity
  rw [foldLine, Real.arcsin_sin (by nlinarith [hx.1]) (by nlinarith [hx.2])]
  field_simp

 
noncomputable def endTest (z : ℝ) (h : ℝ →ᵇ ℝ) (x : ℝ) : ℝ :=
  Real.cos (π / (2 * z) * x) * h x

theorem continuous_endTest (z : ℝ) (h : ℝ →ᵇ ℝ) : Continuous (endTest z h) := by
  unfold endTest
  fun_prop

 
noncomputable def oddReflection (z : ℝ) (h : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Real.cos (π / (2 * z) * x) * h (foldLine z x))
    ((by fun_prop : Continuous fun x => Real.cos (π / (2 * z) * x)).mul
      (h.continuous.comp (continuous_foldLine z))) ‖h‖ fun x => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
          (h.norm_coe_le_norm _)

theorem oddReflection_apply (z : ℝ) (h : ℝ →ᵇ ℝ) (x : ℝ) :
    oddReflection z h x = Real.cos (π / (2 * z) * x) * h (foldLine z x) :=
  rfl

 
theorem oddReflection_of_mem (hz : 0 < z) (h : ℝ →ᵇ ℝ) {x : ℝ} (hx : x ∈ Icc (-z) z) :
    oddReflection z h x = endTest z h x := by
  rw [oddReflection_apply, foldLine_of_mem hz hx, endTest]

 
theorem oddReflection_odd (hz : 0 < z) (h : ℝ →ᵇ ℝ) {a : ℝ} (ha : |a| = z) (y : ℝ) :
    oddReflection z h (a + y) = -oddReflection z h (a - y) := by
  have h1 : π / (2 * z) * z = π / 2 := by field_simp
  rw [oddReflection_apply, oddReflection_apply, foldLine, foldLine]
  rcases (abs_eq hz.le).1 ha with rfl | rfl
  · rw [mul_add, mul_sub, h1, add_comm (π / 2), Real.cos_add_pi_div_two, Real.cos_pi_div_two_sub,
      Real.sin_add_pi_div_two, Real.sin_pi_div_two_sub, neg_mul]
  · rw [mul_add, mul_sub, mul_neg, h1, neg_add_eq_sub, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two, show -(π / 2) - π / (2 * z) * y = -(π / (2 * z) * y + π / 2) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_mul,
      neg_neg]

 
theorem oddReflection_sub_int (hz : 0 < z) (h : ℝ →ᵇ ℝ) (x : ℝ) (m : ℤ) :
    oddReflection z h (x - 2 * m * z) =
      if Even m then oddReflection z h x else -oddReflection z h (-x) := by
  have h1 : π / (2 * z) * (x - 2 * m * z) = π / (2 * z) * x - m * π := by field_simp
  rw [oddReflection_apply, oddReflection_apply, oddReflection_apply, foldLine, foldLine, foldLine,
    h1, Real.cos_sub_int_mul_pi, Real.sin_sub_int_mul_pi]
  split_ifs with hm
  · rw [hm.neg_one_zpow, one_mul, one_mul]
  · rw [(Int.not_even_iff_odd.1 hm).neg_one_zpow, neg_one_mul, neg_one_mul, mul_neg, Real.cos_neg,
      Real.sin_neg, neg_mul]

 
def oddNeg : Equiv.Perm ℤ :=
  Function.Involutive.toPerm (fun m => if Even m then m else -m) fun m => by
    by_cases hm : Even m
    · simp [hm]
    · simp [hm]

theorem oddNeg_apply (m : ℤ) : oddNeg m = if Even m then m else -m :=
  rfl



theorem integral_oddReflection (hz : 0 < z) (h : ℝ →ᵇ ℝ) :
    ∫ x, oddReflection z h x ∂(gaussianReal 0 1) =
      ∫ x in -z..z, exitDensity z x * endTest z h x := by
  have h0 : ∫ x, oddReflection z h x ∂(gaussianReal 0 1) =
      ∫ x, stdPDF x * oddReflection z h x :=
    integral_gaussianReal_eq_integral_smul one_ne_zero
  have h1 : Integrable fun x => stdPDF x * oddReflection z h x :=
    (integrable_gaussianPDFReal 0 1).mul_bdd (c := ‖oddReflection z h‖)
      (oddReflection z h).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => (oddReflection z h).norm_coe_le_norm x)
  have h2 := hasSum_integral_shift hz h1
  have h3 := hasSum_integral_exitDensity hz (continuous_endTest z h)
  rw [h0]
  refine h2.unique ((oddNeg.hasSum_iff.2 h3).congr_fun fun m => ?_)
  rw [Function.comp_apply, oddNeg_apply]
  have h4 (x : ℝ) (hx : x ∈ uIcc (-z) z) : x ∈ Icc (-z) z := by
    rwa [uIcc_of_le (by linarith)] at hx
  by_cases hm : Even m
  · rw [ite_eq_left hm, hm.neg_one_zpow, one_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [oddReflection_sub_int hz, ite_eq_left hm, oddReflection_of_mem hz h (h4 x hx)]
  · have hm' : Odd (-m) := (Int.not_even_iff_odd.1 hm).neg
    rw [ite_eq_right hm, hm'.neg_one_zpow, neg_one_mul]
    conv_rhs => rw [← neg_neg z, ← intervalIntegral.integral_comp_neg, neg_neg,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    have h5 : -x ∈ Icc (-z) z := by
      have h6 := h4 x hx
      exact ⟨by linarith [h6.2], by linarith [h6.1]⟩
    rw [oddReflection_sub_int hz, ite_eq_right hm, oddReflection_of_mem hz h h5, ← stdPDF_neg]
    push_cast
    ring_nf

end Extension

section Survival

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {z : ℝ}

theorem IsNormalizedBrownian.measurableSet_survive (hB : IsNormalizedBrownian B P) (z : ℝ) :
    MeasurableSet {ω | ∀ u ≤ 1, |B u ω| < z} := by
  have h1 : {ω | ∀ u ≤ 1, |B u ω| < z} = {ω | ∃ u ≤ 1, B u ω ∈ {x : ℝ | z ≤ |x|}}ᶜ := by
    ext ω
    simp
  rw [h1]
  exact (hB.past.le 1 _ (hB.measurableSet_visit (isClosed_le continuous_const continuous_abs)
    1)).compl




theorem IsNormalizedBrownian.setIntegral_oddReflection (hB : IsNormalizedBrownian B P) (hz : 0 < z)
    (h : ℝ →ᵇ ℝ) {A : Set Ω}
    (hK : IsClosed {x : ℝ | |x| = z})
    (hA : MeasurableSet[(hB.isStoppingTime_hitTime hK).measurableSpace] A)
    (hAz : A ⊆ {ω | ∃ u ≤ 1, |B u ω| = z}) : ∫ ω in A, oddReflection z h (B 1 ω) ∂P = 0 :=
  hB.setIntegral_eq_zero_of_odd hK (fun _ ha y => oddReflection_odd hz h ha y) hA hAz



theorem IsNormalizedBrownian.setIntegral_survive (hB : IsNormalizedBrownian B P) (hz : 0 < z)
    (h : ℝ →ᵇ ℝ) : ∫ ω in {ω | ∀ u ≤ 1, |B u ω| < z}, endTest z h (B 1 ω) ∂P =
      ∫ x in -z..z, exitDensity z x * endTest z h x := by
  have hK : IsClosed {x : ℝ | |x| = z} := isClosed_eq continuous_abs continuous_const
  have h1 := hB.setIntegral_oddReflection hz h hK (hB.measurableSet_visited_stop hK) subset_rfl
  have h2 : {ω | ∃ u ≤ 1, B u ω ∈ {x : ℝ | |x| = z}} = {ω | ∀ u ≤ 1, |B u ω| < z}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, not_forall, not_lt, exists_prop]
    constructor
    · rintro ⟨u, hu, h3⟩
      exact ⟨u, hu, h3.ge⟩
    · rintro ⟨u, hu, h3⟩
      obtain ⟨v, hv, h4⟩ := exists_abs_eq hz (hB.continuous ω) (hB.zero ω) h3
      exact ⟨v, hv.trans hu, h4⟩
  have h3 := integral_add_compl (hB.measurableSet_survive z) (hB.integrable_bcf
    (oddReflection z h) 1)
  have h4 : ∫ ω in {ω | ∀ u ≤ 1, |B u ω| < z}ᶜ, oddReflection z h (B 1 ω) ∂P = 0 := by
    rw [← h2]
    exact h1
  have h5 : ∫ ω, oddReflection z h (B 1 ω) ∂P = ∫ x, oddReflection z h x ∂(gaussianReal 0 1) :=
    (hB.isPreBrownian.hasLaw_eval 1).integral_comp
      (oddReflection z h).continuous.aestronglyMeasurable
  rw [h4, add_zero, h5, integral_oddReflection hz h] at h3
  rw [← h3]
  refine setIntegral_congr_fun (hB.measurableSet_survive z) fun ω hω => ?_
  exact (oddReflection_of_mem hz h (abs_le.1 (hω 1 le_rfl).le)).symm

end Survival

end CovarianceLoss.GaussianInterval
