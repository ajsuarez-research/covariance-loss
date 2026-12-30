import CovarianceLoss.GaussianInterval.SamplingCoverage
import CovarianceLoss.SparseBarriers.HitFrom
import CovarianceLoss.SparseBarriers.NormalComparison
import CovarianceLoss.SparseBarriers.StoppedMoments











namespace CovarianceLoss.SparseBarriers

open CovarianceLoss.GaussianInterval
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section Path

variable {K : Set ℝ} {b : ℝ≥0 → ℝ} {c : ℝ≥0} {x : ℝ}

 
theorem lt_of_lt_hitValue (hb : Continuous b) (hc : c ≤ 1) (hx : x ∈ K)
    (h : x < hitValue c K b) : x < b c := by
  by_contra h1
  obtain ⟨u, hu, h2, h3⟩ := hitFrom_le_of_mem_uIcc (K := K) hb le_rfl (le_hitFrom (K := K)
    (b := b) hc) hx (mem_uIcc_of_le (not_lt.1 h1) h.le)
  rw [hitValue, le_antisymm h3 hu.2, h2] at h
  exact lt_irrefl _ h




theorem visit_cases (hK : IsClosed K) (hb : Continuous b) (hc : c ≤ 1) (hx : x ∈ K)
    (hgap : ∀ y ∈ K, y < x → y ≤ x / 10) (h : ∃ v ≤ 1, x ≤ b v) :
    x ≤ hitValue c K b ∨ (∃ u ≤ c, x ≤ b u) ∨
      ∃ u ≤ 1 - c, 9 / 10 * x ≤ b (hitFrom c K b + u) - b (hitFrom c K b) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hU, h2, h3⟩ := hcon
  obtain ⟨v, hv, hxv⟩ := h
  have hcv : c < v := not_le.1 fun h4 => (h2 v h4).not_ge hxv
  rcases le_or_gt v (hitFrom c K b) with h4 | h4
  · obtain ⟨u, hu, h5, h6⟩ := hitFrom_le_of_mem_uIcc (K := K) hb le_rfl hcv.le hx
      (mem_uIcc_of_le (h2 c le_rfl).le hxv)
    rw [hitValue, le_antisymm h6 (hu.2.trans h4), h5] at hU
    exact lt_irrefl _ hU
  · have h5 := hgap _ (hitFrom_mem_of_lt hK hb (h4.trans_le hv)) hU
    have h6 : v - hitFrom c K b ≤ 1 - c := tsub_le_tsub hv (le_hitFrom hc)
    have h7 := h3 _ h6
    rw [add_tsub_cancel_of_le h4.le] at h7
    linarith



theorem exists_pos_le_dist (hK : IsClosed K) (hb : Continuous b) (hc : c ≤ 1)
    (h : hitFrom c K b = 1) (h1 : b 1 ∉ K) :
    ∃ δ > 0, ∀ t ∈ Icc c 1, ∀ y ∈ K, δ ≤ |b t - y| := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ _ y hy => absurd hy (notMem_empty y)⟩
  · obtain ⟨t₀, ht₀, h2⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hc)
      ((Metric.continuous_infDist_pt K).comp hb).continuousOn
    refine ⟨Metric.infDist (b t₀) K, (hK.notMem_iff_infDist_pos hne).1 ?_, fun t ht y hy => ?_⟩
    · rcases ht₀.2.lt_or_eq with h3 | h3
      · exact notMem_of_lt_hitFrom ht₀.1 (h3.trans_eq h.symm)
      · rwa [h3]
    · exact (h2 ht).trans (Metric.infDist_le_dist_of_mem hy)

end Path

section Brownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {K : Set ℝ} {x : ℝ}

theorem half_le_one : (1 / 2 : ℝ≥0) ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

theorem half_pos' : (0 : ℝ≥0) < 1 / 2 := by positivity

theorem real_lt_eval_one (hB : IsNormalizedBrownian B P) (x : ℝ) :
    P.real {ω | x < B 1 ω} = normalTail x := by
  rw [normalTail, ← (hB.isPreBrownian.hasLaw_eval 1).map_eq,
    map_measureReal_apply (hB.measurable 1) measurableSet_Ioi]
  rfl

theorem real_lt_eval_half (hB : IsNormalizedBrownian B P) (x : ℝ) :
    P.real {ω | x < B (1 / 2) ω} = normalTail (√2 * x) := by
  rw [← gaussianReal_half_Ioi, ← (hB.isPreBrownian.hasLaw_eval (1 / 2)).map_eq,
    map_measureReal_apply (hB.measurable _) measurableSet_Ioi]
  rfl

 
theorem ae_notMem_of_countable (hB : IsNormalizedBrownian B P) (hK : K.Countable) {t : ℝ≥0}
    (ht : t ≠ 0) : ∀ᵐ ω ∂P, B t ω ∉ K := by
  have := hB.isProbabilityMeasure
  have h : ∀ᵐ ω ∂P, ∀ y ∈ K, B t ω ≠ y := (ae_ball_iff hK).2 fun y _ => by
    have h1 := hB.real_eval_eq_zero ht y
    rw [measureReal_eq_zero_iff] at h1
    exact measure_eq_zero_iff_ae_notMem.1 h1
  filter_upwards [h] with ω hω hmem
  exact hω _ hmem rfl

 
theorem real_lt_hitValue_lt (hB : IsNormalizedBrownian B P) (hx0 : 0 < x) (hx : x ∈ K) :
    P.real {ω | x < hitValue (1 / 2) K fun t => B t ω} < normalTail x := by
  have := hB.isProbabilityMeasure
  calc P.real {ω | x < hitValue (1 / 2) K fun t => B t ω}
      ≤ P.real {ω | x < B (1 / 2) ω} :=
        measureReal_mono fun ω hω => lt_of_lt_hitValue (hB.continuous ω) half_le_one hx hω
    _ = normalTail (√2 * x) := real_lt_eval_half hB x
    _ < normalTail x := strictAnti_normalTail (by
        nlinarith [Real.lt_sqrt_of_sq_lt (show (1 : ℝ) ^ 2 < 2 by norm_num)])



theorem le_real_le_hitValue (hB : IsNormalizedBrownian B P) (hK : IsClosed K) (hx0 : 0 < x)
    (hx : x ∈ K) (hgap : ∀ y ∈ K, y < x → y ≤ x / 10) :
    2 * normalTail x - 2 * normalTail (√2 * x) - 2 * normalTail (√2 * (9 / 10 * x)) ≤
      P.real {ω | x ≤ hitValue (1 / 2) K fun t => B t ω} := by
  have := hB.isProbabilityMeasure
  have hsub : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by
    refine NNReal.eq ?_
    rw [NNReal.coe_sub half_le_one]
    push_cast
    norm_num
  have hT := isStoppingTime_hitFrom hB hK half_le_one
  have hS := hB.stop_shift hT
  have h1 : P.real {ω | ∃ u ≤ 1, x ≤ B u ω} = 2 * normalTail x := by
    rw [hB.real_exists_ge_one hx0, real_lt_eval_one hB]
  have h2 : P.real {ω | ∃ u ≤ 1 / 2, x ≤ B u ω} = 2 * normalTail (√2 * x) := by
    rw [hB.real_exists_ge half_pos'.ne' hx0, real_lt_eval_half hB]
  have h3 : P.real {ω | ∃ u ≤ 1 / 2, 9 / 10 * x ≤ B ((hitFrom (1 / 2) K fun t => B t ω) + u) ω -
      B (hitFrom (1 / 2) K fun t => B t ω) ω} = 2 * normalTail (√2 * (9 / 10 * x)) := by
    rw [hS.real_exists_ge half_pos'.ne' (by linarith), real_lt_eval_half hS]
  have h4 : P.real {ω | ∃ u ≤ 1, x ≤ B u ω} ≤
      P.real {ω | x ≤ hitValue (1 / 2) K fun t => B t ω} +
        (P.real {ω | ∃ u ≤ 1 / 2, x ≤ B u ω} +
          P.real {ω | ∃ u ≤ 1 / 2, 9 / 10 * x ≤ B ((hitFrom (1 / 2) K fun t => B t ω) + u) ω -
            B (hitFrom (1 / 2) K fun t => B t ω) ω}) := by
    refine (measureReal_mono fun ω hω => ?_).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
    have h5 := visit_cases hK (hB.continuous ω) half_le_one hx hgap hω
    rw [hsub] at h5
    exact h5
  rw [h1, h2, h3] at h4
  linarith



theorem mul_normalTail_le_real_le_hitValue (hB : IsNormalizedBrownian B P) (hK : IsClosed K)
    (hx0 : 0 < x) (hx : x ∈ K) (hgap : ∀ y ∈ K, y < x → y ≤ x / 10) :
    (2 - 2 * Real.exp (-(x ^ 2 / 2)) - 2 * Real.exp (-(31 / 100 * x ^ 2))) * normalTail x ≤
      P.real {ω | x ≤ hitValue (1 / 2) K fun t => B t ω} := by
  refine le_trans ?_ (le_real_le_hitValue hB hK hx0 hx hgap)
  linarith [normalTail_sqrt_two_mul_le hx0.le, normalTail_sqrt_two_mul_nine_tenths_le hx0.le]



theorem lt_real_le_hitValue (hB : IsNormalizedBrownian B P) (hK : IsClosed K) (hx3 : 3 ≤ x)
    (hx : x ∈ K) (hgap : ∀ y ∈ K, y < x → y ≤ x / 10) :
    normalTail x < P.real {ω | x ≤ hitValue (1 / 2) K fun t => B t ω} :=
  (lt_mul_of_one_lt_left (normalTail_pos x) (one_lt_two_sub_exp hx3)).trans_le
    (mul_normalTail_le_real_le_hitValue hB hK (by linarith) hx hgap)



structure IsolatedPair (K : Set ℝ) (x : ℝ) : Prop where
  three_le : 3 ≤ x
  mem : x ∈ K
  neg_mem : -x ∈ K
  gap : ∀ y ∈ K, |y| < x → |y| ≤ x / 10

theorem IsolatedPair.pos (h : IsolatedPair K x) : 0 < x := by linarith [h.three_le]

theorem IsolatedPair.gap_below (h : IsolatedPair K x) : ∀ y ∈ K, y < x → y ≤ x / 10 := by
  intro y hy hyx
  have h3 := h.three_le
  rcases lt_or_ge |y| x with h1 | h1
  · exact (le_abs_self y).trans (h.gap y hy h1)
  · rcases le_abs.1 h1 with h2 | h2 <;> linarith

theorem IsolatedPair.neg (h : IsolatedPair K x) : IsolatedPair (Neg.neg ⁻¹' K) x where
  three_le := h.three_le
  mem := h.neg_mem
  neg_mem := by
    rw [mem_preimage, neg_neg]
    exact h.mem
  gap y hy hyx := by
    rw [← abs_neg] at hyx ⊢
    exact h.gap _ hy hyx

 
theorem hitValue_neg (c : ℝ≥0) (K : Set ℝ) (b : ℝ≥0 → ℝ) :
    hitValue c (Neg.neg ⁻¹' K) (fun t => -b t) = -hitValue c K b := by
  have h1 : hitFrom c (Neg.neg ⁻¹' K) (fun t => -b t) = hitFrom c K b := by
    change Function.hittingBtwn (Neg.neg ∘ b) (Neg.neg ⁻¹' K) c 1 = Function.hittingBtwn b K c 1
    rw [Function.hittingBtwn_comp, ← preimage_comp, show (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id from
      funext neg_neg, preimage_id]
  rw [hitValue, hitValue, h1]

 
theorem real_hitValue_neg (hB : IsNormalizedBrownian B P) (hK : IsClosed K)
    (h : IsolatedPair K x) :
    P.real {ω | (hitValue (1 / 2) K fun t => B t ω) < -x} < normalTail x ∧
      normalTail x < P.real {ω | (hitValue (1 / 2) K fun t => B t ω) ≤ -x} := by
  have hK' : IsClosed (Neg.neg ⁻¹' K) := hK.preimage continuous_neg
  have h1 := real_lt_hitValue_lt hB.neg h.pos h.neg.mem
  have h2 := lt_real_le_hitValue hB.neg hK' h.neg.three_le h.neg.mem h.neg.gap_below
  have h3 (ω : Ω) : hitValue (1 / 2) (Neg.neg ⁻¹' K) (fun t => (-B) t ω) =
      -hitValue (1 / 2) K fun t => B t ω := hitValue_neg _ _ _
  simp only [h3, lt_neg, le_neg] at h1 h2
  exact ⟨h1, h2⟩

 
noncomputable def halfLaw (K : Set ℝ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Measure ℝ :=
  P.map fun ω => hitValue (1 / 2) K fun t => B t ω

theorem isProbabilityMeasure_halfLaw (hB : IsNormalizedBrownian B P) (hK : IsClosed K) :
    IsProbabilityMeasure (halfLaw K B P) := by
  have := hB.isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_hitValue hB hK half_le_one).aemeasurable).2 inferInstance

theorem halfLaw_real (hB : IsNormalizedBrownian B P) (hK : IsClosed K) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (halfLaw K B P).real A = P.real {ω | (hitValue (1 / 2) K fun t => B t ω) ∈ A} := by
  rw [halfLaw, map_measureReal_apply (measurable_hitValue hB hK half_le_one) hA]
  rfl

theorem normalTail_lt_half (hx3 : 3 ≤ x) : normalTail x ∈ Ioo (0 : ℝ) (1 / 2) := by
  refine ⟨normalTail_pos x, ?_⟩
  rw [normalTail_eq, ← stdCDF_zero]
  linarith [strictMono_stdCDF (show (0 : ℝ) < x by linarith), stdCDF_zero]



theorem lawQuantile_halfLaw (hB : IsNormalizedBrownian B P) (hK : IsClosed K)
    (h : IsolatedPair K x) :
    (lawQuantile (halfLaw K B P) (normalTail x) = -x ∧
      ContinuousAt (lawQuantile (halfLaw K B P)) (normalTail x)) ∧
    lawQuantile (halfLaw K B P) (1 - normalTail x) = x ∧
      ContinuousAt (lawQuantile (halfLaw K B P)) (1 - normalTail x) := by
  have := isProbabilityMeasure_halfLaw hB hK
  have := hB.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := real_hitValue_neg hB hK h
  have h3 := real_lt_hitValue_lt hB h.pos h.mem
  have h4 := lt_real_le_hitValue hB hK h.three_le h.mem h.gap_below
  have ht := normalTail_lt_half h.three_le
  have hm := measurable_hitValue hB hK half_le_one
  constructor
  · refine lawQuantile_eq_and_continuousAt _ ⟨ht.1, by linarith [ht.2]⟩ (fun t ht => ?_)
      fun t ht => ?_
    · rw [halfLaw_real hB hK measurableSet_Iic]
      refine lt_of_le_of_lt (measureReal_mono fun ω hω => ?_) h1
      exact lt_of_le_of_lt (mem_Iic.1 hω) ht
    · rw [halfLaw_real hB hK measurableSet_Iic]
      refine lt_of_lt_of_le h2 (measureReal_mono fun ω hω => ?_)
      exact mem_Iic.2 (le_trans hω ht.le)
  · refine lawQuantile_eq_and_continuousAt _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
      (fun t ht => ?_) fun t ht => ?_
    · rw [halfLaw_real hB hK measurableSet_Iic]
      have h5 : P.real {ω | x ≤ hitValue (1 / 2) K fun t => B t ω}ᶜ =
          1 - P.real {ω | x ≤ hitValue (1 / 2) K fun t => B t ω} :=
        probReal_compl_eq_one_sub (measurableSet_le measurable_const hm)
      refine lt_of_le_of_lt (measureReal_mono fun ω hω => ?_)
        (h5.trans_lt (by linarith) : P.real {ω | x ≤ hitValue (1 / 2) K fun t => B t ω}ᶜ < _)
      exact not_le.2 (lt_of_le_of_lt (mem_Iic.1 hω) ht)
    · rw [halfLaw_real hB hK measurableSet_Iic]
      have h5 : P.real {ω | x < hitValue (1 / 2) K fun t => B t ω}ᶜ =
          1 - P.real {ω | x < hitValue (1 / 2) K fun t => B t ω} :=
        probReal_compl_eq_one_sub (measurableSet_lt measurable_const hm)
      refine lt_of_lt_of_le
        (by linarith : _ < P.real {ω | x < hitValue (1 / 2) K fun t => B t ω}ᶜ)
        (measureReal_mono fun ω hω => ?_)
      exact mem_Iic.2 ((not_lt.1 hω).trans ht.le)

 
theorem integral_hitFrom_lt_one (hB : IsNormalizedBrownian B P) (hK : IsClosed K)
    (h : IsolatedPair K x) :
    ∫ ω, ((hitFrom (1 / 2) K fun t => B t ω : ℝ≥0) : ℝ) ∂P < 1 := by
  have := hB.isProbabilityMeasure
  have hT := measurable_hitFrom hB hK half_le_one
  have h0 (ω : Ω) : (0 : ℝ) ≤ 1 - (hitFrom (1 / 2) K fun t => B t ω : ℝ≥0) :=
    sub_nonneg.2 (by exact_mod_cast hitFrom_le_one _ _ _)
  have hi : Integrable (fun ω => ((hitFrom (1 / 2) K fun t => B t ω : ℝ≥0) : ℝ)) P :=
    Integrable.of_bound hT.coe_nnreal_real.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast hitFrom_le_one _ _ _)
  have h1 : ∫ ω, (1 - ((hitFrom (1 / 2) K fun t => B t ω : ℝ≥0) : ℝ)) ∂P =
      1 - ∫ ω, ((hitFrom (1 / 2) K fun t => B t ω : ℝ≥0) : ℝ) ∂P := by
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  rcases (integral_nonneg h0).lt_or_eq with h2 | h2
  · rw [h1] at h2
    linarith
  · exfalso
    have h3 := (integral_eq_zero_iff_of_nonneg h0 ((integrable_const _).sub hi)).1 h2.symm
    have h4 : P.real {ω | x ≤ hitValue (1 / 2) K fun t => B t ω} ≤ normalTail x := by
      rw [← real_lt_eval_one hB]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      have h5 := hB.real_eval_eq_zero one_ne_zero x
      rw [measureReal_eq_zero_iff] at h5
      filter_upwards [h3, measure_eq_zero_iff_ae_notMem.1 h5] with ω h6 h7 h8
      have h9 : (hitFrom (1 / 2) K fun t => B t ω) = 1 := by
        refine NNReal.eq ?_
        have h10 : (1 : ℝ) - (hitFrom (1 / 2) K fun t => B t ω : ℝ≥0) = 0 := h6
        rw [NNReal.coe_one]
        linarith
      have h8' : x ≤ hitValue (1 / 2) K fun t => B t ω := h8
      rw [hitValue, h9] at h8'
      exact lt_of_le_of_ne h8' fun h11 => h7 h11.symm
    exact absurd (lt_real_le_hitValue hB hK h.three_le h.mem h.gap_below) (not_lt.2 h4)

end Brownian

end CovarianceLoss.SparseBarriers
