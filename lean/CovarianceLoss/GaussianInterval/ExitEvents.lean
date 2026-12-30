import CovarianceLoss.GaussianInterval.ExitForm
import CovarianceLoss.GaussianInterval.StandardBrownian










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

 
noncomputable def exitTime (z : ℝ) (b : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨅ t ∈ {t : ℝ≥0 | |b t| = z}, (t : ℝ≥0∞)

 
theorem coe_stopTime_eq (z : ℝ) (b : ℝ≥0 → ℝ) : (stopTime z b : ℝ≥0∞) = min (exitTime z b) 1 :=
  coe_stopTime z b

variable {z : ℝ} {b : ℝ≥0 → ℝ}

 
theorem one_lt_exitTime_iff (hz : 0 < z) (hb : Continuous b) (h0 : b 0 = 0) :
    1 < exitTime z b ↔ ∀ u ≤ 1, |b u| < z := by
  constructor
  · intro h u hu
    by_contra h1
    obtain ⟨v, hv, hvz⟩ := exists_abs_eq hz hb h0 (not_lt.1 h1)
    have h2 : exitTime z b ≤ v := iInf₂_le v hvz
    have h3 : (v : ℝ≥0∞) ≤ 1 := by exact_mod_cast hv.trans hu
    exact absurd h (not_lt.2 (h2.trans h3))
  · intro h
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (isOpen_lt hb.abs continuous_const) 1 (h 1 le_rfl)
    have h2 : ((1 + ε.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ exitTime z b := by
      refine le_iInf₂ fun t ht => ENNReal.coe_le_coe.2 ?_
      by_contra h3
      have h4 : 1 < t := by
        by_contra h5
        exact absurd ht (h t (not_lt.1 h5)).ne
      have h6 : (t : ℝ) < 1 + ε := by
        have h7 : ((t : ℝ≥0) : ℝ) < ((1 + ε.toNNReal : ℝ≥0) : ℝ) :=
          NNReal.coe_lt_coe.2 (not_le.1 h3)
        rwa [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ hε.le] at h7
      have h8 : (1 : ℝ) < t := by exact_mod_cast h4
      have h9 : t ∈ Metric.ball (1 : ℝ≥0) ε := by
        rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_one, abs_of_pos (by linarith)]
        linarith
      exact absurd ht (h1 h9 : |b t| < z).ne
    refine lt_of_lt_of_le ?_ h2
    have h10 : (1 : ℝ≥0) < 1 + ε.toNNReal := lt_add_of_pos_right _ (Real.toNNReal_pos.2 hε)
    exact_mod_cast h10

 
theorem one_lt_exitTime_iff_stopValue (hz : 0 < z) (hb : Continuous b) (h0 : b 0 = 0) :
    1 < exitTime z b ↔ |stopValue z b| < z :=
  (one_lt_exitTime_iff hz hb h0).trans (abs_stopValue_lt_iff hz hb h0).symm

 
theorem stopValue_eq_of_one_lt (hz : 0 < z) (hb : Continuous b) (h0 : b 0 = 0)
    (h : 1 < exitTime z b) : stopValue z b = b 1 := by
  rw [stopValue, stopTime_eq_one ((one_lt_exitTime_iff hz hb h0).1 h)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

 
theorem ae_continuous_and_zero (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, (Continuous fun t => B t ω) ∧ B 0 ω = 0 := by
  obtain ⟨C, hC, h⟩ := exists_isNormalizedBrownian hB
  filter_upwards [h] with ω hω
  have h1 : (fun t => B t ω) = fun t => C t ω := funext fun t => (hω t).symm
  exact ⟨h1 ▸ hC.continuous ω, (hω 0).symm.trans (hC.zero ω)⟩

theorem aemeasurable_stopValue (hB : IsBrownianReal B P) (hz : 0 < z) :
    AEMeasurable (fun ω => stopValue z fun t => B t ω) P := by
  obtain ⟨C, hC, h⟩ := exists_isNormalizedBrownian hB
  refine ⟨_, hC.measurable_stopValue hz, ?_⟩
  filter_upwards [h] with ω hω
  rw [funext hω]

 
theorem real_exitTime_le_one (hB : IsBrownianReal B P) (hz : 0 < z) :
    P.real {ω | exitTime z (fun t => B t ω) ≤ 1} = 1 - interiorMass z := by
  have hs : MeasurableSet {x : ℝ | |x| = z} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  rw [← (isExitLaw_stopLaw hB hz).real_abs_eq hz, stopLaw,
    map_measureReal_apply_of_aemeasurable (aemeasurable_stopValue hB hz) hs]
  refine measureReal_congr ?_
  filter_upwards [ae_continuous_and_zero hB] with ω hω
  have h1 := one_lt_exitTime_iff_stopValue hz hω.1 hω.2
  have h2 := abs_stopValue_le hz hω.1 hω.2
  constructor
  · intro h3
    exact le_antisymm h2 (not_lt.1 fun h4 => absurd (h1.2 h4) (not_lt.2 h3))
  · intro h3
    exact not_lt.1 fun h4 => absurd (h1.1 h4) (not_lt.2 (ge_of_eq h3))

 
theorem real_one_lt_exitTime_and_abs_le (hB : IsBrownianReal B P) {r : ℝ} (hr : 0 ≤ r)
    (hrz : r < z) : P.real {ω | 1 < exitTime z (fun t => B t ω) ∧ |B 1 ω| ≤ r} =
      ∫ x in -r..r, exitDensity z x := by
  have hz : 0 < z := hr.trans_lt hrz
  rw [← (isExitLaw_stopLaw hB hz).real_Icc (by linarith) (by linarith) hrz hz, stopLaw,
    map_measureReal_apply_of_aemeasurable (aemeasurable_stopValue hB hz) measurableSet_Icc]
  refine measureReal_congr ?_
  filter_upwards [ae_continuous_and_zero hB] with ω hω
  have h1 := one_lt_exitTime_iff_stopValue hz hω.1 hω.2
  constructor
  · rintro ⟨h2, h3⟩
    rw [mem_preimage, stopValue_eq_of_one_lt hz hω.1 hω.2 h2]
    exact abs_le.1 h3
  · intro h2
    have h3 : |stopValue z fun t => B t ω| ≤ r := abs_le.2 h2
    have h4 := h1.2 (h3.trans_lt hrz)
    exact ⟨h4, by rwa [stopValue_eq_of_one_lt hz hω.1 hω.2 h4] at h3⟩

 
theorem real_one_lt_exitTime (hB : IsBrownianReal B P) (hz : 0 < z) :
    P.real {ω | 1 < exitTime z fun t => B t ω} = interiorMass z := by
  have hs : MeasurableSet {x : ℝ | |x| = z} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h3 := isExitLaw_stopLaw hB hz
  have := h3.isProbabilityMeasure
  have h4 : interiorMass z = (stopLaw z B P).real {x | |x| = z}ᶜ := by
    rw [probReal_compl_eq_one_sub hs, h3.real_abs_eq hz, sub_sub_cancel]
  rw [h4, stopLaw, map_measureReal_apply_of_aemeasurable (aemeasurable_stopValue hB hz) hs.compl]
  refine measureReal_congr ?_
  filter_upwards [ae_continuous_and_zero hB] with ω hω
  exact (one_lt_exitTime_iff_stopValue hz hω.1 hω.2).trans
    ⟨fun h => h.ne, fun h => lt_of_le_of_ne (abs_stopValue_le hz hω.1 hω.2) h⟩



theorem real_exitTime_le_one_and_abs_lt_pos (hB : IsBrownianReal B P) (hz : 0 < z) :
    0 < P.real {ω | exitTime z (fun t => B t ω) ≤ 1 ∧ |B 1 ω| < z} := by
  obtain ⟨C, hC, h⟩ := exists_isNormalizedBrownian hB
  have := hC.isProbabilityMeasure
  refine ENNReal.toReal_pos (ne_of_gt ((hC.measure_returnEvent_pos hz).trans_le ?_))
    (measure_ne_top _ _)
  refine measure_mono_ae ?_
  filter_upwards [h] with ω hω hr
  obtain ⟨-, h1, h2⟩ := hC.returnEvent_subset hz hr
  have h3 : (fun t => B t ω) = fun t => C t ω := funext fun t => (hω t).symm
  refine ⟨?_, by rwa [← hω 1]⟩
  rw [h3]
  exact not_lt.1 fun h4 => absurd h1
    ((one_lt_exitTime_iff_stopValue hz (hC.continuous ω) (hC.zero ω)).1 h4).ne

end CovarianceLoss.GaussianInterval
