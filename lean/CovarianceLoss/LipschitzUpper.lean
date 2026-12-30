import CovarianceLoss.BoundedLipschitz
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [BorelSpace E] [MetricSpace E] in
theorem integrableOn_upper_mass (f : E → ℝ) :
    IntegrableOn (fun t => μ.real {x | t ≤ f x}) (Ioc (0 : ℝ) 2) := by
  apply Measure.integrableOn_of_bounded (M := μ.real univ) measure_Ioc_lt_top.ne
  · exact (Measurable.ennreal_toReal (Antitone.measurable
      (show Antitone fun t => μ {x | t ≤ f x} from
        fun _ _ h => measure_mono fun _ hx => h.trans hx))).aestronglyMeasurable
  · refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)

theorem integral_unit_lipschitz_le {ε : ℝ} (he : 0 < ε)
    (h : levyProkhorovEDist μ ν < ENNReal.ofReal ε)
    {f : E → ℝ} (hb : ∀ x, |f x| ≤ 1) (hf : LipschitzWith 1 f) :
    (∫ x, f x ∂μ) ≤ (∫ x, f x ∂ν) + 3 * ε := by
  let g (x : E) := f x + 1
  let k (x : E) := min (g x + ε) 2
  have hg (x) : g x ∈ Icc (0 : ℝ) 2 := by
    obtain ⟨hl, hr⟩ := abs_le.mp (hb x)
    exact ⟨by unfold g; linarith, by unfold g; linarith⟩
  have hk (x) : k x ∈ Icc (0 : ℝ) 2 :=
    ⟨le_min (add_nonneg (hg x).1 he.le) (by norm_num), min_le_right _ _⟩
  have hcomp (t : ℝ) :
      μ.real {x | t ≤ g x} ≤ ν.real {x | t ≤ k x} + ε := by
    have hm : MeasurableSet {x | t ≤ g x} :=
      measurableSet_le measurable_const (hf.continuous.measurable.add_const _)
    have ha := left_measure_le_of_levyProkhorovEDist_lt h hm
    rw [ENNReal.toReal_ofReal he.le] at ha
    have hs : thickening ε {x | t ≤ g x} ⊆ {x | t ≤ k x} := by
      intro x hx
      obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp hx
      have hxy := hf.dist_le_mul y x
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm y x] at hxy
      refine le_min (le_trans hy ?_) (le_trans hy (hg y).2)
      unfold g
      linarith [(le_abs_self _).trans hxy]
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top ν _, ENNReal.ofReal_ne_top⟩) (ha.trans (add_le_add_left (measure_mono hs) _))
    rw [ENNReal.toReal_add (measure_ne_top ν _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal he.le] at ht
    exact ht
  have hi (ρ : Measure E) [IsProbabilityMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound hf.continuous.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hg' (ρ : Measure E) [IsProbabilityMeasure ρ] : Integrable g ρ := (hi ρ).add (integrable_const _)
  have hk' : Integrable k ν := by
    have hkc : Continuous k := ((hf.continuous.add continuous_const).add continuous_const).min
      continuous_const
    refine Integrable.of_bound hkc.aestronglyMeasurable 2 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hk x).1]
    exact (hk x).2
  have hbound := setIntegral_mono (integrableOn_upper_mass μ g)
    ((integrableOn_upper_mass ν k).add (integrableOn_const (C := ε) measure_Ioc_lt_top.ne)) hcomp
  rw [← (hg' μ).integral_eq_integral_Ioc_meas_le (ae_of_all _ fun x => (hg x).1)
    (ae_of_all _ fun x => (hg x).2)] at hbound
  change _ ≤ ∫ t in Ioc (0 : ℝ) 2, ν.real {x | t ≤ k x} + ε at hbound
  rw [integral_add (integrableOn_upper_mass ν k) (integrable_const _),
    ← hk'.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun x => (hk x).1)
      (ae_of_all _ fun x => (hk x).2), setIntegral_const, Real.volume_real_Ioc, smul_eq_mul] at hbound
  have hu := integral_mono hk' ((hg' ν).add (integrable_const ε))
    (show k ≤ g + fun _ => ε from fun x => min_le_left _ _)
  change _ ≤ ∫ x, g x + ε ∂ν at hu
  rw [integral_add (hg' ν) (integrable_const _), integral_const, probReal_univ, one_smul] at hu
  have heq (ρ : Measure E) [IsProbabilityMeasure ρ] :
      (∫ x, g x ∂ρ) = (∫ x, f x ∂ρ) + 1 := by
    unfold g
    rw [integral_add (hi ρ) (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [heq] at hbound hu
  norm_num at hbound
  linarith

theorem boundedLipschitz_le_three_levy :
    boundedLipschitz μ ν ≤ 3 * levyProkhorovEDist μ ν := by
  have hfin := levyProkhorovEDist_ne_top μ ν
  refine iSup_le fun f => iSup_le fun hb => iSup_le fun hf => ?_
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (by norm_num) hfin),
    ENNReal.toReal_mul]
  norm_num
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := (levyProkhorovEDist μ ν).toReal + δ / 3
  have he : 0 < ε := by unfold ε; positivity
  have h : levyProkhorovEDist μ ν < ENNReal.ofReal ε :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr (lt_add_of_pos_right _ (by positivity))
  have h₁ := integral_unit_lipschitz_le μ ν he h hb hf
  rw [levyProkhorovEDist_comm] at h
  have h₂ := integral_unit_lipschitz_le ν μ he h hb hf
  unfold ε at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem boundedLipschitz_ne_top : boundedLipschitz μ ν ≠ ∞ :=
  ne_of_lt ((boundedLipschitz_le_three_levy μ ν).trans_lt
    (ENNReal.mul_ne_top (by norm_num) (levyProkhorovEDist_ne_top μ ν)).lt_top)

end CovarianceLoss.GaussianInterval
