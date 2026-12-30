import CovarianceLoss.GaussianInterval.BrownianReflection












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

section Crossing



def Crosses (z : ℝ) (b : ℝ≥0 → ℝ) : Prop :=
  (∀ u ≤ 1, |b u| < z) ∨
    (stopTime z b < 1 ∧ ∀ ε : ℝ≥0, ε ≠ 0 → ∃ u, stopTime z b < u ∧ u ≤ stopTime z b + ε ∧ z < |b u|)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {z : ℝ}

theorem isClosed_abs_eq (z : ℝ) : IsClosed {x : ℝ | |x| = z} :=
  isClosed_eq continuous_abs continuous_const



theorem IsNormalizedBrownian.ae_cross_after (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    ∀ᵐ ω ∂P, (stopTime z fun t => B t ω) < 1 → ∀ ε : ℝ≥0, ε ≠ 0 →
      ∃ u, (stopTime z fun t => B t ω) < u ∧ u ≤ (stopTime z fun t => B t ω) + ε ∧
        z < |B u ω| := by
  have h1 := (hB.stop_shift (hB.isStoppingTime_hitTime (isClosed_abs_eq z))).ae_forall_exists_sign
  filter_upwards [h1] with ω hω hτ ε hε
  set T : ℝ≥0 := stopTime z fun t => B t ω with hT
  obtain ⟨⟨u, hu, h2⟩, v, hv, h3⟩ := hω ε hε
  change 0 < B (T + u) ω - B T ω at h2
  change B (T + v) ω - B T ω < 0 at h3
  have h4 : |B T ω| = z := by
    have h5 := (stopTime_le_iff hz (hB.continuous ω) (hB.zero ω) hτ).1 le_rfl
    exact abs_stopValue_eq hz (hB.continuous ω) (hB.zero ω)
      (h5.imp fun w hw => ⟨hw.1.trans (stopTime_le_one z _), hw.2⟩)
  have hpos {w : ℝ≥0} (h : B (T + w) ω ≠ B T ω) : T < T + w := by
    refine lt_add_of_pos_right T (pos_of_ne_zero fun h0 => h ?_)
    rw [h0, add_zero]
  rcases abs_eq hz.le |>.1 h4 with h5 | h5
  · refine ⟨T + u, hpos (by intro h; rw [h, sub_self] at h2; exact lt_irrefl _ h2), by gcongr, ?_⟩
    refine lt_of_lt_of_le ?_ (le_abs_self (B (T + u) ω))
    linarith
  · refine ⟨T + v, hpos (by intro h; rw [h, sub_self] at h3; exact lt_irrefl _ h3), by gcongr, ?_⟩
    refine lt_of_lt_of_le ?_ (neg_le_abs (B (T + v) ω))
    linarith

 
theorem IsNormalizedBrownian.ae_crosses (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    ∀ᵐ ω ∂P, Crosses z fun t => B t ω := by
  have h2 (a : ℝ) : ∀ᵐ ω ∂P, B 1 ω ≠ a := by
    have := hB.isProbabilityMeasure
    have h5 := hB.real_eval_eq_zero one_ne_zero a
    rw [measureReal_eq_zero_iff] at h5
    exact measure_eq_zero_iff_ae_notMem.1 h5
  filter_upwards [hB.ae_cross_after hz, h2 z, h2 (-z)] with ω h1 h3 h4
  by_cases h5 : (stopTime z fun t => B t ω) < 1
  · exact Or.inr ⟨h5, h1 h5⟩
  · refine Or.inl fun u hu => ?_
    have h6 : (stopTime z fun t => B t ω) = 1 :=
      le_antisymm (stopTime_le_one z _) (not_lt.1 h5)
    by_contra h7
    have h8 := abs_stopValue_eq hz (hB.continuous ω) (hB.zero ω) ⟨u, hu, not_lt.1 h7⟩
    rw [stopValue, h6] at h8
    rcases (abs_eq hz.le).1 h8 with h9 | h9
    · exact h3 h9
    · exact h4 h9

 
theorem IsNormalizedBrownian.measure_max_eq_zero (hB : IsNormalizedBrownian B P) (hz : 0 < z) :
    P {ω | (∀ u ≤ 1, |B u ω| ≤ z) ∧ ∃ u ≤ 1, |B u ω| = z} = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hB.ae_crosses hz] with ω hω h
  rcases hω with h1 | ⟨h1, h2⟩
  · obtain ⟨u, hu, h3⟩ := h.2
    exact absurd h3 (h1 u hu).ne
  · obtain ⟨u, -, h4, h5⟩ := h2 (1 - stopTime z fun t => B t ω) (tsub_pos_of_lt h1).ne'
    rw [add_tsub_cancel_of_le h1.le] at h4
    exact absurd h5 (not_lt.2 (h.1 u h4))

end Crossing

end CovarianceLoss.GaussianInterval
