import CovarianceLoss.LipschitzUpper

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [BorelSpace E] in
theorem boundedLipschitz_comm :
    boundedLipschitz μ ν = boundedLipschitz ν μ := by
  unfold boundedLipschitz
  refine iSup_congr fun f => iSup_congr fun _ => iSup_congr fun _ => ?_
  rw [abs_sub_comm]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [BorelSpace E] in
theorem boundedLipschitz_triangle (ρ : Measure E) :
    boundedLipschitz μ ρ ≤ boundedLipschitz μ ν + boundedLipschitz ν ρ := by
  refine iSup_le fun f => iSup_le fun hb => iSup_le fun hf => ?_
  refine le_trans ?_ (add_le_add (boundedLipschitz_test μ ν hb hf) (boundedLipschitz_test ν ρ hb hf))
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

theorem measure_le_thickening_add_of_boundedLipschitz {ε : ℝ} (he : 0 < ε)
    (h : (boundedLipschitz μ ν).toReal ≤ ε ^ 2) {s : Set E} (hs : MeasurableSet s) :
    μ.real s ≤ ν.real (thickening ε s) + ε := by
  by_cases h₁ : 1 ≤ ε
  · exact measureReal_le_one.trans (h₁.trans (le_add_of_nonneg_left measureReal_nonneg))
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [measureReal_empty]
    positivity
  let f (x : E) := max (ε - infDist x s) 0
  have hf (x) : f x ∈ Icc 0 ε :=
    ⟨le_max_right _ _, max_le (sub_le_self _ infDist_nonneg) he.le⟩
  have hl : LipschitzWith 1 f := by
    refine LipschitzWith.max_const (f := fun x => ε - infDist x s) ?_ 0
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, sub_sub_sub_cancel_left, ← Real.dist_eq, dist_comm]
    exact (lipschitz_infDist_pt s).dist_le_mul x y
  have hb (x) : |f x| ≤ 1 := by
    rw [abs_of_nonneg (hf x).1]
    exact (hf x).2.trans (le_of_not_ge h₁)
  have hi (ρ : Measure E) [IsProbabilityMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound hl.continuous.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hμ : μ.real s * ε ≤ ∫ x, f x ∂μ := by
    rw [← smul_eq_mul, ← integral_indicator_const ε hs]
    refine integral_mono ((integrable_const ε).indicator hs) (hi μ) fun x => ?_
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      simp [f, infDist_zero_of_mem hx, he.le]
    rw [indicator_of_notMem hx]
    exact (hf x).1
  have hν : (∫ x, f x ∂ν) ≤ ν.real (thickening ε s) * ε := by
    have hm : MeasurableSet (thickening ε s) := isOpen_thickening.measurableSet
    rw [← smul_eq_mul, ← integral_indicator_const ε hm]
    refine integral_mono (hi ν) ((integrable_const ε).indicator hm) fun x => ?_
    by_cases hx : x ∈ thickening ε s
    · rw [indicator_of_mem hx]
      exact (hf x).2
    rw [indicator_of_notMem hx]
    have hd := not_lt.mp (mt (mem_thickening_iff_infDist_lt hne).mpr hx)
    exact max_le (sub_nonpos.mpr hd) le_rfl
  have hδ := (ENNReal.ofReal_le_iff_le_toReal (boundedLipschitz_ne_top μ ν)).mp
    (boundedLipschitz_test μ ν hb hl)
  apply le_of_mul_le_mul_right _ he
  linarith [(le_abs_self _).trans (hδ.trans h)]

theorem levy_le_sqrt_boundedLipschitz :
    levyProkhorovEDist μ ν ≤ ENNReal.ofReal (Real.sqrt (boundedLipschitz μ ν).toReal) := by
  apply levyProkhorovEDist_le_of_forall
  intro ε B hε hfin hB
  have he := ENNReal.toReal_pos (lt_of_le_of_lt bot_le hε).ne' hfin.ne
  have hs := (Real.sqrt_lt ENNReal.toReal_nonneg he.le).mp
    ((ENNReal.ofReal_lt_iff_lt_toReal (Real.sqrt_nonneg _) hfin.ne).mp hε)
  constructor
  · rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness),
      ENNReal.toReal_add (measure_ne_top _ _) hfin.ne]
    exact measure_le_thickening_add_of_boundedLipschitz μ ν he hs.le hB
  · rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness),
      ENNReal.toReal_add (measure_ne_top _ _) hfin.ne]
    rw [boundedLipschitz_comm] at hs
    exact measure_le_thickening_add_of_boundedLipschitz ν μ he hs.le hB

end CovarianceLoss.GaussianInterval
