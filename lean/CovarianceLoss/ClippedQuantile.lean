import CovarianceLoss.ClippedCLT
import CovarianceLoss.GaussianInterval.SamplingCoverage

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {c p x u u₀ : ℝ}

theorem clip_neg (hc : 0 ≤ c) (x : ℝ) : clip c (-x) = -clip c x := by
  rw [clip, clip]
  rcases le_total x (-c) with h | h
  · rw [min_eq_left (by linarith : x ≤ c), max_eq_left h, min_eq_right (by linarith : c ≤ -x),
      max_eq_right (neg_le_self hc), neg_neg]
  rcases le_total x c with hx | hx
  · rw [min_eq_left hx, max_eq_right h, min_eq_left (by linarith : -x ≤ c),
      max_eq_right (by linarith : -c ≤ -x)]
  rw [min_eq_right hx, max_eq_right (neg_le_self hc), min_eq_left (by linarith : -x ≤ c),
    max_eq_left (by linarith : -x ≤ -c)]

theorem clipped_cdf_below (hc : 0 ≤ c) (hx : x < -c) :
    (clippedNormal c : Measure ℝ).real (Iic x) = 0 := by
  have he : clip c ⁻¹' Iic x = ∅ := by
    ext y
    simp only [mem_preimage, mem_Iic, notMem_empty, iff_false, not_le]
    exact hx.trans_le (clip_mem hc y).1
  rw [measureReal_def, clippedNormal, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (lipschitz_clip c).continuous.measurable measurableSet_Iic, he]
  simp

theorem clipped_cdf_middle (hl : -c ≤ x) (hu : x < c) :
    (clippedNormal c : Measure ℝ).real (Iic x) = stdCDF x := by
  have he : clip c ⁻¹' Iic x = Iic x := by
    ext y
    simp only [mem_preimage, mem_Iic, clip, max_le_iff, hl, true_and, min_le_iff,
      not_le.mpr hu, or_false]
  rw [measureReal_def, clippedNormal, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (lipschitz_clip c).continuous.measurable measurableSet_Iic, he,
    stdCDF, cdf_eq_real]
  rfl

theorem clipped_cdf_above (hc : 0 ≤ c) (hx : c ≤ x) :
    (clippedNormal c : Measure ℝ).real (Iic x) = 1 := by
  have he : clip c ⁻¹' Iic x = univ := eq_univ_of_forall fun y => (clip_mem hc y).2.trans hx
  rw [measureReal_def, clippedNormal, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (lipschitz_clip c).continuous.measurable measurableSet_Iic, he]
  simp

theorem clipped_cdf_le (hc : 0 ≤ c) (hx : x < c) :
    (clippedNormal c : Measure ℝ).real (Iic x) ≤ stdCDF x := by
  rcases lt_or_ge x (-c) with h | h
  · rw [clipped_cdf_below hc h]
    exact (stdCDF_pos x).le
  exact (clipped_cdf_middle h hx).le

theorem clipped_quantile (hc : 0 ≤ c) (hp : p ∈ Ioo (0 : ℝ) 1) :
    lawQuantile (clippedNormal c) p = clip c (normalQuantile p) ∧
      ContinuousAt (lawQuantile (clippedNormal c)) p := by
  refine lawQuantile_eq_and_continuousAt _ hp ?_ ?_
  · intro y hy
    rcases lt_or_ge y (-c) with h | h
    · rw [clipped_cdf_below hc h]
      exact hp.1
    have hm := (lt_max_iff.mp hy).resolve_left (not_lt.mpr h)
    rw [clipped_cdf_middle h (lt_min_iff.mp hm).2, ← stdCDF_normalQuantile hp.1 hp.2]
    exact strictMono_stdCDF (lt_min_iff.mp hm).1
  intro y hy
  rcases le_or_gt c y with h | h
  · rw [clipped_cdf_above hc h]
    exact hp.2
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hy
  have h₃ := (min_lt_iff.mp h₂).resolve_right (not_lt.mpr h.le)
  rw [clipped_cdf_middle h₁.le h, ← stdCDF_normalQuantile hp.1 hp.2]
  exact strictMono_stdCDF h₃

theorem clipped_endpoints (hc : 0 ≤ c) (hu : u ∈ Ioo (0 : ℝ) 1) :
    lawQuantile (clippedNormal c) ((1 - u) / 2) = -min (centralQuantile u) c ∧
    lawQuantile (clippedNormal c) ((1 + u) / 2) = min (centralQuantile u) c := by
  have hl : (1 - u) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hh : (1 + u) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hc' : clip c (centralQuantile u) = min (centralQuantile u) c :=
    max_eq_right (le_min (by linarith [centralQuantile_pos hu]) (neg_le_self hc))
  rw [(clipped_quantile hc hl).1, (clipped_quantile hc hh).1,
    show (1 - u) / 2 = 1 - (1 + u) / 2 by ring, normalQuantile_one_sub hh.1 hh.2,
    clip_neg hc]
  exact ⟨congrArg Neg.neg hc', hc'⟩

theorem clipped_coverage (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).real (Icc (lawQuantile (clippedNormal (centralQuantile u₀)) ((1-u)/2))
      (lawQuantile (clippedNormal (centralQuantile u₀)) ((1+u)/2))) = min u u₀ := by
  obtain ⟨hl,hr⟩ := clipped_endpoints (centralQuantile_pos hu₀).le hu
  have h := gaussianReal_real_Icc_centered 0 one_ne_zero
    (le_min (centralQuantile_pos hu).le (centralQuantile_pos hu₀).le)
  rw [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, div_one] at h
  rw [hl, hr, h, strictMono_stdCDF.monotone.map_min]
  have h₁ := two_mul_stdCDF_centralQuantile hu
  have h₂ := two_mul_stdCDF_centralQuantile hu₀
  rcases le_total u u₀ with h | h
  · rw [min_eq_left h, min_eq_left (by linarith : stdCDF (centralQuantile u) ≤ stdCDF (centralQuantile u₀))]
    exact h₁
  rw [min_eq_right h, min_eq_right (by linarith : stdCDF (centralQuantile u₀) ≤ stdCDF (centralQuantile u))]
  exact h₂

theorem clipped_atoms (hc : 0 < c) :
    (clippedNormal c : Measure ℝ).real {-c} = 1 - stdCDF c ∧
    (clippedNormal c : Measure ℝ).real {c} = 1 - stdCDF c := by
  have hl : clip c ⁻¹' {-c} = Iic (-c) := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_Iic, clip, max_eq_left_iff, min_le_iff,
      not_le.mpr (neg_lt_self hc), or_false]
  have hr : clip c ⁻¹' {c} = Ici c := by
    ext y
    change max (-c) (min y c) = c ↔ c ≤ y
    rw [le_antisymm_iff, max_le_iff, le_max_iff, le_min_iff]
    simp [neg_le_self hc.le, not_le.mpr (neg_lt_self hc)]
  rw [measureReal_def, measureReal_def, clippedNormal, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (lipschitz_clip c).continuous.measurable (measurableSet_singleton _),
    Measure.map_apply (lipschitz_clip c).continuous.measurable (measurableSet_singleton _), hl, hr,
    Measure.coe_toProbabilityMeasure]
  constructor
  · exact (show (gaussianReal 0 1).real (Iic (-c)) = stdCDF (-c) by
      rw [stdCDF, cdf_eq_real]).trans (stdCDF_neg c)
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  change (gaussianReal 0 1).real (Ici c) = _
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,
    measureReal_congr Iio_ae_eq_Iic, stdCDF, cdf_eq_real]

theorem clipped_nominal {α α₀ : ℝ} (h₀ : α₀ ∈ Ioo (0 : ℝ) 1) (h : α ∈ Ioo (0 : ℝ) 1) :
    let ν := clippedNormal (centralQuantile (1 - α₀))
    ν.val.real {-centralQuantile (1 - α₀)} = α₀ / 2 ∧
    ν.val.real {centralQuantile (1 - α₀)} = α₀ / 2 ∧
    gaussianReal 0 1 (Icc (lawQuantile ν (α / 2)) (lawQuantile ν (1 - α / 2))) =
      ENNReal.ofReal (min (1 - α) (1 - α₀)) := by
  have h₁ : 1 - α₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h₀.2], by linarith [h₀.1]⟩
  have h₂ : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
  obtain ⟨hl, hr⟩ := clipped_atoms (centralQuantile_pos h₁)
  have he : 1 - stdCDF (centralQuantile (1 - α₀)) = α₀ / 2 := by
    linarith [two_mul_stdCDF_centralQuantile h₁]
  refine ⟨hl.trans he, hr.trans he, ?_⟩
  have hcov := clipped_coverage h₁ h₂
  rw [show (1 - (1 - α)) / 2 = α / 2 by ring,
    show (1 + (1 - α)) / 2 = 1 - α / 2 by ring] at hcov
  rw [← hcov, ofReal_measureReal (measure_ne_top _ _)]

end CovarianceLoss.GaussianInterval.Clipped
