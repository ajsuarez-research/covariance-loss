import CovarianceLoss.AffineMoments

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CovarianceLoss.Dirichlet

variable {E : Type*} [MeasurableSpace E]

theorem cell_combine (A : Set E) (w : ℝ) (hw : 0 < w ∧ w < 1)
    (m r : ProbabilityMeasure E) :
    cell A (combine w m r) = w * cell A m + (1 - w) * cell A r := by
  have hr : (retained w).toReal = w := by
    rw [retained, min_eq_left (ENNReal.ofReal_lt_one.mpr hw.2).le, ENNReal.toReal_ofReal hw.1.le]
  have h₁ : retained w ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (retained_le w)
  have h₂ : 1 - retained w ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  change ((1 - retained w) • (r : Measure E) + retained w • (m : Measure E)).real A = _
  rw [measureReal_add_apply (by rw [smul_apply]; exact ENNReal.mul_ne_top h₂ (measure_ne_top _ _))
    (by rw [smul_apply]; exact ENNReal.mul_ne_top h₁ (measure_ne_top _ _)),
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_sub_of_le (retained_le w) ENNReal.one_ne_top, hr, ENNReal.toReal_one, add_comm]
  rfl

theorem affineTest_cells {ι : Type*} [Fintype ι] (A : ι → Set E)
    (hA : ∀ i, MeasurableSet (A i)) (L : StrongDual ℝ (ι → ℝ)) :
    AffineTest (fun p ↦ L (fun i ↦ cell (A i) p)) ‖L‖ := by
  constructor
  · exact L.continuous.measurable.comp (measurable_pi_iff.mpr fun i ↦ measurable_cell (hA i))
  · intro p
    have hb : ‖(fun i ↦ cell (A i) p)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro i
      simpa only [pow_one] using cell_pow_bound (A i) p 1
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg L)).trans
      (mul_one ‖L‖).le)
  · intro w hw m r
    have he : (fun i ↦ cell (A i) (combine w m r)) =
        w • (fun i ↦ cell (A i) m) + (1 - w) • (fun i ↦ cell (A i) r) :=
      funext fun i ↦ cell_combine (A i) w hw m r
    rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

variable {μ ν : Measure (ProbabilityMeasure E)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem finite_cells_eq_of_affine {ι : Type*} [Fintype ι] (A : ι → Set E)
    (hA : ∀ i, MeasurableSet (A i))
    (h : ∀ (f : ProbabilityMeasure E → ℝ) (B : ℝ), AffineTest f B → μ.map f = ν.map f) :
    μ.map (fun p i ↦ cell (A i) p) = ν.map (fun p i ↦ cell (A i) p) := by
  have hm : Measurable (fun p i ↦ cell (A i) p) :=
    measurable_pi_iff.mpr fun i ↦ measurable_cell (hA i)
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable hm, Measure.map_map L.continuous.measurable hm]
  exact congrArg (fun ρ ↦ charFun ρ 1) (h _ _ (affineTest_cells A hA L))

variable [StandardBorelSpace E] [Nonempty E]

omit [IsFiniteMeasure ν] in
theorem law_eq_of_finite_cells
    (h : ∀ (I : Finset ℚ) (A : I → Set E), (∀ i, MeasurableSet (A i)) →
      μ.map (fun p i ↦ cell (A i) p) = ν.map (fun p i ↦ cell (A i) p)) :
    μ = ν := by
  let := probabilityMeasure_standardBorel E
  have he := measurableEmbedding_embeddingReal E
  let F := rationalCDF ∘ pushProbability he.measurable
  have hm : Measurable F := measurable_rationalCDF.comp (measurable_pushProbability he.measurable)
  have hi : Function.Injective F := rationalCDF_leftInverse.injective.comp
    (pushProbability_leftInverse he.measurable he.measurable_invFun he.leftInverse_invFun).injective
  apply (hm.measurableEmbedding hi).map_injective
  let P := fun I : Finset ℚ ↦ (μ.map F).map I.restrict
  apply IsProjectiveLimit.unique (P := P) (fun _ ↦ rfl)
  intro I
  change (ν.map F).map I.restrict = (μ.map F).map I.restrict
  let A := fun i : I ↦ embeddingReal E ⁻¹' Set.Iic (i.val : ℝ)
  have hA : ∀ i, MeasurableSet (A i) := fun _ ↦ he.measurable measurableSet_Iic
  have hx : I.restrict ∘ F = fun p i ↦ cell (A i) p := by
    funext p i
    change cdf ((p : Measure E).map (embeddingReal E)) (i.val : ℝ) = _
    rw [cdf_eq_real, Measure.real, Measure.map_apply he.measurable measurableSet_Iic]
    rfl
  rw [Measure.map_map I.measurable_restrict hm, Measure.map_map I.measurable_restrict hm, hx]
  exact (h I A hA).symm

theorem updateLaw_eq_stickLaw {s : ℝ} (hs : 0 < s) (q p v : Measure E)
    [IsProbabilityMeasure q] [IsProbabilityMeasure p] [IsProbabilityMeasure v]
    (hv : ENNReal.ofReal (s + 1) • v = ENNReal.ofReal s • q + p) :
    updateLaw s hs q p = stickLaw (s + 1) (by positivity) v := by
  apply law_eq_of_finite_cells
  intro I A hA
  apply finite_cells_eq_of_affine A hA
  exact fun _ _ hf ↦ hf.updateLaw_map hs q p v hv

theorem oneStep_snd_harmonic {H J : Type*} [MeasurableSpace H] [MeasurableSpace J]
    {s : ℝ} (hs : 0 < s) (q : Kernel H E) [IsMarkovKernel q]
    (K : Kernel (H × E) E) [IsMarkovKernel K]
    {T : H × E → J} (hT : Measurable T) (q' : Kernel J E) [IsMarkovKernel q']
    (hu : ∀ h x, ENNReal.ofReal (s + 1) • q' (T (h, x)) =
      ENNReal.ofReal s • q h + K (h, x)) :
    (oneStep q K s hs).snd = q ⊗ₖ (stickKernel (s + 1) (by positivity) q').comap T hT :=
  oneStep_snd_of_updateLaw q K hs hT q' (by positivity)
    fun h x ↦ updateLaw_eq_stickLaw hs _ _ _ (hu h x)

end CovarianceLoss.Dirichlet
