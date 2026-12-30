import CovarianceLoss.ClippedQuantile

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {c : ℝ}

theorem clipped_interior {A : Set ℝ} (ha : MeasurableSet A) (hs : A ⊆ Ioo (-c) c) :
    (clippedNormal c : Measure ℝ) A = ENNReal.ofReal (∫ x in A, stdPDF x) := by
  have he : clip c ⁻¹' A = A := by
    ext y
    constructor
    · intro hy
      have hh := hs hy
      obtain ⟨h₁, h₂⟩ := (show -c < clip c y ∧ clip c y < c from hh)
      rw [clip, lt_max_iff, lt_self_iff_false, false_or] at h₁
      rw [clip, max_eq_right h₁.le] at h₂
      have hm : y < c := (min_lt_iff.mp h₂).resolve_right (lt_irrefl c)
      rwa [mem_preimage, clip, max_eq_right h₁.le, min_eq_left hm.le] at hy
    · intro hy
      obtain ⟨hl, hu⟩ := hs hy
      rwa [mem_preimage, clip, min_eq_left hu.le, max_eq_right hl.le]
  rw [clippedNormal, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (lipschitz_clip c).continuous.measurable ha, he,
    Measure.coe_toProbabilityMeasure, gaussianReal_apply_eq_integral 0 one_ne_zero]
  rfl

theorem clipped_boundary (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    let ν := (clippedNormal c : Measure ℝ)
    ν.real (Iic (c-ε)) ≤ stdCDF (c-ε) ∧ stdCDF (c-ε) < stdCDF c ∧
    (ν.real (Iic (c-ε)) = stdCDF (c-ε) ↔ ε ≤ 2*c) ∧
    (ν.real (Iic (c-ε)) = 0 ↔ 2*c < ε) ∧ ν.real (Iic c) = 1 := by
  intro ν
  have hh := sub_lt_self c he
  refine ⟨clipped_cdf_le hc.le hh, strictMono_stdCDF hh, ?_, ?_, clipped_cdf_above hc.le le_rfl⟩
  · constructor
    · intro h
      by_contra! hε
      have ht : ν.real (Iic (c-ε)) = 0 := clipped_cdf_below hc.le (by linarith)
      exact (stdCDF_pos _).ne (ht.symm.trans h)
    exact fun hε => clipped_cdf_middle (by linarith) hh
  · constructor
    · intro h
      by_contra! hε
      have ht : ν.real (Iic (c-ε)) = stdCDF (c-ε) := clipped_cdf_middle (by linarith) hh
      exact (stdCDF_pos _).ne (h.symm.trans ht)
    exact fun hε => clipped_cdf_below hc.le (by linarith)

theorem clipped_plateaus (hc : 0 < c) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (lawQuantile (clippedNormal c) p = c ↔ stdCDF c ≤ p) ∧
    (lawQuantile (clippedNormal c) p = -c ↔ p ≤ 1 - stdCDF c) := by
  rw [(clipped_quantile hc.le hp).1, ← stdCDF_neg c]
  have ht : stdCDF c ≤ p ↔ c ≤ normalQuantile p := by
    simpa only [stdCDF_normalQuantile hp.1 hp.2] using
      (strictMono_stdCDF.le_iff_le (a := c) (b := normalQuantile p))
  have hl : p ≤ stdCDF (-c) ↔ normalQuantile p ≤ -c := by
    simpa only [stdCDF_normalQuantile hp.1 hp.2] using
      (strictMono_stdCDF.le_iff_le (a := normalQuantile p) (b := -c))
  rw [ht, hl, clip, max_eq_left_iff, min_le_iff, or_iff_left (not_le.mpr (neg_lt_self hc))]
  rw [le_antisymm_iff, max_le_iff, le_max_iff, le_min_iff]
  simp [neg_le_self hc.le, not_le.mpr (neg_lt_self hc)]

end CovarianceLoss.GaussianInterval.Clipped
