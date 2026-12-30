import BrownianMotion.Gaussian.BrownianMotion
import CovarianceLoss.GaussianInterval.ExitQuantile









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

 
theorem coe_stopTime (z : ℝ) (b : ℝ≥0 → ℝ) :
    (stopTime z b : ℝ≥0∞) = min (⨅ t ∈ {t : ℝ≥0 | |b t| = z}, (t : ℝ≥0∞)) 1 := by
  refine le_antisymm (le_min (le_iInf₂ fun t ht => ?_) ?_) ?_
  · rcases le_total t 1 with h1 | h1
    · exact ENNReal.coe_le_coe.2 (Function.hittingBtwn_le_of_mem' zero_le h1 ht)
    · exact ENNReal.coe_le_coe.2 ((stopTime_le_one z b).trans h1)
  · exact_mod_cast stopTime_le_one z b
  · by_cases h : ∃ t ∈ Icc (0 : ℝ≥0) 1, b t ∈ {x | |x| = z}
    · have h1 : stopTime z b = sInf (Icc 0 1 ∩ {t | b t ∈ {x | |x| = z}}) :=
        Function.hittingBtwn_eq_sInf_of_exists h
      have h2 : (Icc (0 : ℝ≥0) 1 ∩ {t | b t ∈ {x | |x| = z}}).Nonempty := h
      rw [h1, ENNReal.coe_sInf h2]
      exact (min_le_left _ _).trans (biInf_mono fun s hs => hs.2)
    · have h1 : stopTime z b = 1 :=
        Function.hittingBtwn_eq_end_iff.2 fun h2 => absurd h2 h
      rw [h1]
      exact min_le_right _ _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {z : ℝ}



theorem exists_isNormalizedBrownian (hB : IsBrownianReal B P) :
    ∃ C : ℝ≥0 → Ω → ℝ, IsNormalizedBrownian C P ∧ ∀ᵐ ω ∂P, ∀ t, C t ω = B t ω := by
  have h := hB.toIsPreBrownianReal
  have h0 : ∀ᵐ ω ∂P, ∀ t, h.mk B t ω - h.mk B 0 ω = B t ω := by
    filter_upwards [hB.mk_ae_forall_eq, h.eval_zero_ae_eq_zero] with ω h1 h2 t
    rw [h1 t, h1 0, h2, sub_zero]
  refine ⟨fun t ω => h.mk B t ω - h.mk B 0 ω, ⟨?_, fun t => ?_, fun ω => ?_, fun ω => ?_⟩, h0⟩
  · exact h.congr fun t => by
      filter_upwards [h0] with ω hω using (hω t).symm
  · exact (h.measurable_mk t).sub (h.measurable_mk 0)
  · exact (h.continuous_mk ω).sub continuous_const
  · exact sub_self _

 
theorem stopLaw_congr {C : ℝ≥0 → Ω → ℝ} (h : ∀ᵐ ω ∂P, ∀ t, C t ω = B t ω) :
    stopLaw z C P = stopLaw z B P := by
  refine Measure.map_congr ?_
  filter_upwards [h] with ω hω
  rw [funext hω]

 
theorem isExitLaw_stopLaw (hB : IsBrownianReal B P) (hz : 0 < z) :
    IsExitLaw z (stopLaw z B P) := by
  obtain ⟨C, hC, h⟩ := exists_isNormalizedBrownian hB
  rw [← stopLaw_congr h]
  exact hC.isExitLaw hz

 
theorem integral_sq_stopLaw (hB : IsBrownianReal B P) (hz : 0 < z) :
    ∫ x, x ^ 2 ∂(stopLaw z B P) = ∫ ω, (stopTime z (fun t => B t ω) : ℝ) ∂P ∧
      ∫ ω, (stopTime z (fun t => B t ω) : ℝ) ∂P < 1 := by
  obtain ⟨C, hC, h⟩ := exists_isNormalizedBrownian hB
  have h1 : ∫ ω, (stopTime z (fun t => C t ω) : ℝ) ∂P =
      ∫ ω, (stopTime z (fun t => B t ω) : ℝ) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [h] with ω hω
    rw [funext hω]
  rw [← stopLaw_congr h, ← h1]
  exact hC.integral_sq_stopLaw hz



theorem lt_real_stopLaw (hB : IsBrownianReal B P) (hz : 0 < z) :
    (gaussianReal 0 1).real {x | z ≤ |x|} < (stopLaw z B P).real {x | |x| = z} := by
  obtain ⟨C, hC, h⟩ := exists_isNormalizedBrownian hB
  rw [← stopLaw_congr h]
  exact hC.lt_real_stopLaw hz

end CovarianceLoss.GaussianInterval
