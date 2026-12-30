import CovarianceLoss.MomentSeries
import CovarianceLoss.StickUpdate
import Mathlib.Probability.Moments.Basic

open MeasureTheory ProbabilityTheory Filter

namespace CovarianceLoss.Dirichlet

variable {E T : Type*} [MeasurableSpace E] [MeasurableSpace T]
  {s B : ℝ} {f : ProbabilityMeasure E → ℝ}

structure AffineTest (f : ProbabilityMeasure E → ℝ) (B : ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ p, ‖f p‖ ≤ B
  affine : ∀ (w : ℝ), 0 < w ∧ w < 1 → ∀ m r,
    f (combine w m r) = w * f m + (1 - w) * f r

theorem AffineTest.integrable_pow (hf : AffineTest f B) {μ : Measure T} [IsFiniteMeasure μ]
    {g : T → ProbabilityMeasure E} (hg : Measurable g) (n : ℕ) :
    Integrable (fun t ↦ f (g t) ^ n) μ := by
  refine Integrable.of_bound ((hf.measurable.comp hg).pow_const n).aestronglyMeasurable
    (B ^ n) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hf.bound _) n

theorem AffineTest.mixed_moments (hf : AffineTest f B) (hs : 0 < s)
    (μ : Measure (ProbabilityMeasure E)) [IsProbabilityMeasure μ]
    (ν : Measure T) [IsProbabilityMeasure ν] {g : T → ProbabilityMeasure E} (hg : Measurable g)
    (ρ : Measure (ProbabilityMeasure E))
    (hlaw : ∀ n : ℕ, moment f n ρ = ∫ t, ∫ p, ∫ w, f (combine w p (g t)) ^ n
      ∂betaMeasure s 1 ∂μ ∂ν) :
    Mixes s (fun n ↦ moment f n μ) (fun n ↦ moment (f ∘ g) n ν) (fun n ↦ moment f n ρ) := by
  intro n
  dsimp only
  rw [hlaw n]
  have he (t : T) (p : ProbabilityMeasure E) :
      (∫ w, f (combine w p (g t)) ^ n ∂betaMeasure s 1) =
        ∑ i ∈ Finset.range (n + 1), mixCoeff s n i * f p ^ i * f (g t) ^ (n - i) := by
    rw [← mixMoment_sum hs]
    apply integral_congr_ae
    filter_upwards [beta_open_interval s 1] with w hw
    rw [hf.affine w hw]
  have hi (t : T) (i : ℕ) :
      Integrable (fun p ↦ mixCoeff s n i * f p ^ i * f (g t) ^ (n - i)) μ :=
    ((hf.integrable_pow measurable_id i).const_mul _).mul_const _
  have ht (t : T) :
      (∫ p, ∫ w, f (combine w p (g t)) ^ n ∂betaMeasure s 1 ∂μ) =
        ∑ i ∈ Finset.range (n + 1), mixCoeff s n i * moment f i μ * f (g t) ^ (n - i) := by
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ ↦ hi t i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_mul_const, integral_const_mul]
    rfl
  simp_rw [ht]
  rw [integral_finsetSum _ (fun i _ ↦ (hf.integrable_pow hg (n-i)).const_mul _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]
  rfl

theorem AffineTest.stickLaw_mixes (hf : AffineTest f B) (hs : 0 < s)
    (q : Measure E) [IsProbabilityMeasure q] :
    Mixes s (fun n ↦ moment f n (stickLaw s hs q)) (fun n ↦ moment (f ∘ atom) n q)
      (fun n ↦ moment f n (stickLaw s hs q)) := by
  apply hf.mixed_moments hs _ q measurable_atom
  intro n
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  let μ := stickLaw s hs q
  let W := betaMeasure s 1
  let g := fun z : ℝ × E × ProbabilityMeasure E ↦ refresh ((z.1, z.2.1), z.2.2)
  have hg : Measurable g := measurable_refresh.comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have he : (W.prod (q.prod μ)).map g = μ := by
    rw [← Measure.prodAssoc_prod, Measure.map_map hg MeasurableEquiv.prodAssoc.measurable]
    exact stickLaw_refresh hs q
  have hi := hf.integrable_pow (μ := W.prod (q.prod μ)) hg n
  have hm : Measurable (fun p ↦ f p ^ n) := hf.measurable.pow_const n
  change (∫ p, f p ^ n ∂μ) = _
  conv_lhs => rw [← he]
  rw [integral_map hg.aemeasurable hm.aestronglyMeasurable, integral_prod_symm _ hi,
    integral_prod _ hi.integral_prod_right]
  rfl

theorem AffineTest.updateLaw_mixes (hf : AffineTest f B) (hs : 0 < s)
    (q p : Measure E) [IsProbabilityMeasure q] [IsProbabilityMeasure p] :
    Mixes s (fun n ↦ moment f n (stickLaw s hs q))
      (fun n ↦ moment f n (stickLaw 1 zero_lt_one p))
      (fun n ↦ moment f n (updateLaw s hs q p)) := by
  apply hf.mixed_moments hs _ (stickLaw 1 zero_lt_one p) measurable_id
  intro n
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  let ν := stickLaw 1 zero_lt_one p
  let μ := stickLaw s hs q
  let W := betaMeasure s 1
  have hi := hf.integrable_pow (μ := ν.prod (W.prod μ)) measurable_blend n
  have hm : Measurable (fun p ↦ f p ^ n) := hf.measurable.pow_const n
  change (∫ p, f p ^ n ∂(ν.prod (W.prod μ)).map blend) = _
  rw [integral_map measurable_blend.aemeasurable hm.aestronglyMeasurable, integral_prod _ hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun r ↦ ?_
  have hr : Measurable (fun t ↦ blend (r, t)) := measurable_blend.comp measurable_prodMk_left
  dsimp only
  rw [integral_prod_symm _ (hf.integrable_pow (μ := W.prod μ) hr n)]
  rfl

instance updateLaw_probability (s : ℝ) (hs : 0 < s) (q p : Measure E)
    [IsProbabilityMeasure q] [IsProbabilityMeasure p] :
    IsProbabilityMeasure (updateLaw s hs q p) := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  refine ⟨?_⟩
  rw [updateLaw, Measure.map_apply measurable_blend MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem AffineTest.updateLaw_moments (hf : AffineTest f B) (hs : 0 < s)
    (q p v : Measure E) [IsProbabilityMeasure q] [IsProbabilityMeasure p]
    [IsProbabilityMeasure v]
    (hv : ENNReal.ofReal (s + 1) • v = ENNReal.ofReal s • q + p) (n : ℕ) :
    moment f n (updateLaw s hs q p) = moment f n (stickLaw (s + 1) (by positivity) v) := by
  have hs' : 0 < s + 1 := by positivity
  refine congrFun (mixes_unique_update hs (hf.stickLaw_mixes hs q)
    (hf.stickLaw_mixes zero_lt_one p) (hf.stickLaw_mixes hs' v)
    (hf.updateLaw_mixes hs q p) ?_ ?_ ?_) n
  · simp [moment]
  · simp [moment]
  · intro j
    have hi := (hf.integrable_pow (μ := q) measurable_atom j).smul_measure
      (c := ENNReal.ofReal s) ENNReal.ofReal_ne_top
    have he := congrArg (fun μ ↦ ∫ x, f (atom x) ^ j ∂μ) hv
    rw [integral_add_measure hi (hf.integrable_pow measurable_atom j),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hs.le,
      ENNReal.toReal_ofReal hs'.le] at he
    exact he

theorem AffineTest.updateLaw_map (hf : AffineTest f B) (hs : 0 < s)
    (q p v : Measure E) [IsProbabilityMeasure q] [IsProbabilityMeasure p]
    [IsProbabilityMeasure v]
    (hv : ENNReal.ofReal (s + 1) • v = ENNReal.ofReal s • q + p) :
    (updateLaw s hs q p).map f = (stickLaw (s + 1) (by positivity) v).map f := by
  have hb (μ : Measure (ProbabilityMeasure E)) : ∀ᵐ x ∂μ.map f, ‖x‖ ≤ B := by
    rw [ae_map_iff hf.measurable.aemeasurable (p := fun x ↦ ‖x‖ ≤ B)
      (measurableSet_le measurable_id.norm measurable_const)]
    exact Eventually.of_forall hf.bound
  refine bounded_measure_ext (hb _) (hb _) fun n ↦ ?_
  have hm : StronglyMeasurable (fun x : ℝ ↦ x ^ n) := by fun_prop
  rw [integral_map hf.measurable.aemeasurable hm.aestronglyMeasurable,
    integral_map hf.measurable.aemeasurable hm.aestronglyMeasurable]
  exact hf.updateLaw_moments hs q p v hv n

end CovarianceLoss.Dirichlet
