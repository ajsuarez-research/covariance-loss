import CovarianceLoss.ProbabilityState
import CovarianceLoss.BetaMoment
import Probability.Prefix

open MeasureTheory ProbabilityTheory Filter Topology Function
open scoped ENNReal

namespace CovarianceLoss.Dirichlet

variable {E : Type*} [MeasurableSpace E]

noncomputable def retained (x : ℝ) : ℝ≥0∞ := min (ENNReal.ofReal x) 1

theorem retained_le (x : ℝ) : retained x ≤ 1 := min_le_right _ _

theorem measurable_retained : Measurable retained :=
  measurable_id.ennreal_ofReal.min measurable_const

def shiftDraws (ω : ℕ → ℝ × E) (k : ℕ) := Agreement.Probability.leftShift ω k

theorem measurable_shiftDraws : Measurable (shiftDraws (E := E)) :=
  Agreement.Probability.measurable_leftShift

noncomputable def stickWeight (ω : ℕ → ℝ × E) (k : ℕ) : ℝ≥0∞ :=
  (∏ j ∈ Finset.range k, retained (ω j).1) * (1 - retained (ω k).1)

theorem measurable_stickWeight (k : ℕ) : Measurable (fun ω : ℕ → ℝ × E ↦ stickWeight ω k) := by
  unfold stickWeight
  refine Measurable.mul (Finset.measurable_prod _ (fun i _ ↦ ?_)) ?_
  · exact measurable_retained.comp (measurable_pi_apply i).fst
  · exact measurable_const.sub (measurable_retained.comp (measurable_pi_apply k).fst)

omit [MeasurableSpace E] in
theorem stickWeight_succ (ω : ℕ → ℝ × E) (k : ℕ) :
    stickWeight ω (k + 1) = retained (ω 0).1 * stickWeight (shiftDraws ω) k := by
  simp only [stickWeight, shiftDraws, Agreement.Probability.leftShift, Finset.prod_range_succ']
  ac_rfl

noncomputable def rawStick (ω : ℕ → ℝ × E) : Measure E :=
  Measure.sum (fun k ↦ stickWeight ω k • Measure.dirac (ω k).2)

theorem rawStick_apply (ω : ℕ → ℝ × E) {A : Set E} (hA : MeasurableSet A) :
    rawStick ω A = ∑' k, stickWeight ω k * Measure.dirac (ω k).2 A := by
  simp only [rawStick, Measure.sum_apply _ hA, smul_apply, smul_eq_mul]

theorem measurable_rawStick : Measurable (rawStick (E := E)) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [rawStick_apply _ hA]
  exact Measurable.tsum fun k ↦ (measurable_stickWeight k).mul
    ((Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (measurable_pi_apply k).snd))

theorem weighted_series_step (w x : ℕ → ℝ≥0∞) (r : ℝ≥0∞)
    (h : ∀ k, w (k + 1) = r * x k) : ∑' k, w k = w 0 + r * ∑' k, x k := by
  rw [ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1), ← ENNReal.tsum_mul_left,
    ENNReal.tsum_eq_iSup_nat, add_comm, ENNReal.iSup_add]
  exact iSup_congr fun n ↦ by
    rw [Finset.sum_range_succ']
    simp only [h]

theorem rawStick_step_apply (ω : ℕ → ℝ × E) {A : Set E} (hA : MeasurableSet A) :
    rawStick ω A = (1 - retained (ω 0).1) * Measure.dirac (ω 0).2 A +
      retained (ω 0).1 * rawStick (shiftDraws ω) A := by
  have h0 : stickWeight ω 0 = 1 - retained (ω 0).1 := by simp [stickWeight]
  rw [rawStick_apply _ hA, rawStick_apply _ hA, ← h0]
  apply weighted_series_step
  intro k
  rw [stickWeight_succ, mul_assoc]
  rfl

theorem rawStick_step (ω : ℕ → ℝ × E) :
    rawStick ω = (1 - retained (ω 0).1) • Measure.dirac (ω 0).2 +
      retained (ω 0).1 • rawStick (shiftDraws ω) := by
  apply Measure.ext
  intro A hA
  simp only [add_apply, smul_apply, smul_eq_mul]
  exact rawStick_step_apply ω hA

theorem rawStick_le_one (ω : ℕ → ℝ × E) : rawStick ω Set.univ ≤ 1 := by
  rw [rawStick_apply _ MeasurableSet.univ]
  simp only [measure_univ, mul_one]
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [stickWeight_succ, ← Finset.mul_sum]
    have he : stickWeight ω 0 = 1 - retained (ω 0).1 := by simp [stickWeight]
    rw [he]
    refine (add_le_add_left (mul_le_mul_right (ih (shiftDraws ω)) _) _).trans ?_
    rw [mul_one, add_tsub_cancel_of_le (retained_le _)]

theorem rawStick_mass (ω : ℕ → ℝ × E) :
    rawStick ω Set.univ = 1 - retained (ω 0).1 +
      retained (ω 0).1 * rawStick (shiftDraws ω) Set.univ := by
  rw [rawStick_step_apply _ MeasurableSet.univ, measure_univ, mul_one]

theorem rawStick_mass_mono (ω : ℕ → ℝ × E) :
    rawStick (shiftDraws ω) Set.univ ≤ rawStick ω Set.univ := by
  let t := rawStick (shiftDraws ω) Set.univ
  let r := retained (ω 0).1
  rw [rawStick_mass ω]
  change t ≤ 1 - r + r * t
  calc
    t = (1 - r) * t + r * t := by rw [← add_mul, tsub_add_cancel_of_le (retained_le _), one_mul]
    _ ≤ _ := by
      have hb : t ≤ 1 := rawStick_le_one _
      have hu := mul_le_mul_right hb (1 - r)
      rw [mul_one] at hu
      exact add_le_add_left hu _

theorem rawStick_mass_one {P : Measure (ℕ → ℝ × E)} [IsProbabilityMeasure P]
    (hs : P.map shiftDraws = P) (hw : ∀ᵐ ω ∂P, (ω 0).1 < 1) :
    ∀ᵐ ω ∂P, rawStick ω Set.univ = 1 := by
  let m := fun ω : ℕ → ℝ × E ↦ rawStick ω Set.univ
  have hm : Measurable m :=
    (Measure.measurable_coe MeasurableSet.univ).comp measurable_rawStick
  have he : (∫⁻ ω, m (shiftDraws ω) ∂P) = ∫⁻ ω, m ω ∂P := by
    rw [← lintegral_map hm measurable_shiftDraws, hs]
  have hl : (∫⁻ ω, m (shiftDraws ω) ∂P) ≠ ∞ := by
    rw [he]
    apply ne_top_of_le_ne_top _ (lintegral_mono (g := fun _ ↦ 1) (fun ω ↦ rawStick_le_one ω))
    simp
  have hae : (fun ω ↦ m (shiftDraws ω)) =ᵐ[P] m :=
    ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall rawStick_mass_mono) hl
      hm.aemeasurable he.ge
  filter_upwards [hae, hw] with ω hω hwω
  have ht := rawStick_mass ω
  change rawStick (shiftDraws ω) Set.univ = rawStick ω Set.univ at hω
  rw [hω] at ht
  let r := retained (ω 0).1
  have hr : r < 1 := lt_of_le_of_lt (min_le_left _ _) (ENNReal.ofReal_lt_one.mpr hwω)
  have hfin : r ≠ ∞ := (hr.trans ENNReal.one_lt_top).ne
  have hmfin : m ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (rawStick_le_one ω)
  change m ω = 1 - r + r * m ω at ht
  have h := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    (ENNReal.mul_ne_top hfin hmfin), ENNReal.toReal_sub_of_le hr.le ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_mul] at h
  have hr' : r.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).2 hr
  apply le_antisymm (rawStick_le_one _)
  apply (ENNReal.toReal_le_toReal ENNReal.one_ne_top hmfin).mp
  rw [ENNReal.toReal_one]
  nlinarith

open scoped Classical in
noncomputable def stick (ω : ℕ → ℝ × E) : ProbabilityMeasure E :=
  ⟨if rawStick ω Set.univ = 1 then rawStick ω else Measure.dirac (ω 0).2, by
    split
    · exact ⟨by assumption⟩
    · infer_instance⟩

theorem measurable_stick : Measurable (stick (E := E)) := by
  classical
  have hm := (Measure.measurable_coe MeasurableSet.univ).comp (measurable_rawStick (E := E))
  exact (Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_rawStick
    (Measure.measurable_dirac.comp (measurable_pi_apply 0).snd)).subtype_mk

theorem stick_eq {ω : ℕ → ℝ × E} (h : rawStick ω Set.univ = 1) :
    (stick ω : Measure E) = rawStick ω := by
  simp [stick, h]

noncomputable def combine (r : ℝ) (q p : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨(1 - retained r) • (p : Measure E) + retained r • (q : Measure E), by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact tsub_add_cancel_of_le (retained_le r)⟩

theorem measurable_combine {Ω : Type*} [MeasurableSpace Ω] {r : Ω → ℝ}
    {q p : Ω → ProbabilityMeasure E} (hr : Measurable r) (hq : Measurable q)
    (hp : Measurable p) : Measurable fun x ↦ combine (r x) (q x) (p x) := by
  have h : Measurable fun x ↦ (1 - retained (r x)) • (p x : Measure E) +
      retained (r x) • (q x : Measure E) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hm := measurable_retained.comp hr
    exact ((measurable_const.sub hm).mul ((Measure.measurable_coe hA).comp
      (measurable_subtypeVal.comp hp))).add (hm.mul ((Measure.measurable_coe hA).comp
        (measurable_subtypeVal.comp hq)))
  exact h.subtype_mk

noncomputable def atom (x : E) : ProbabilityMeasure E := ⟨Measure.dirac x, inferInstance⟩

theorem measurable_atom : Measurable (atom (E := E)) := Measure.measurable_dirac.subtype_mk

theorem stick_recursion {P : Measure (ℕ → ℝ × E)} [IsProbabilityMeasure P]
    (hs : P.map shiftDraws = P) (hw : ∀ᵐ ω ∂P, (ω 0).1 < 1) :
    ∀ᵐ ω ∂P, stick ω = combine (ω 0).1 (stick (shiftDraws ω)) (atom (ω 0).2) := by
  have he := rawStick_mass_one hs hw
  have he' : ∀ᵐ ω ∂P.map shiftDraws, rawStick ω Set.univ = 1 := by rwa [hs]
  filter_upwards [he, ae_of_ae_map measurable_shiftDraws.aemeasurable he'] with ω hω hω'
  apply Subtype.ext
  change (stick ω : Measure E) = (1 - retained (ω 0).1) • Measure.dirac (ω 0).2 +
    retained (ω 0).1 • (stick (shiftDraws ω) : Measure E)
  rw [stick_eq hω, stick_eq hω', rawStick_step ω]

end CovarianceLoss.Dirichlet
