import CovarianceLoss.GaussianInterval.LocalCLT
import CovarianceLoss.GaussianInterval.LocalExpansion
import CovarianceLoss.GaussianInterval.PosteriorLaw
import CovarianceLoss.GaussianInterval.SubsequentialLimit










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E]

 
noncomputable def coverageProb (P : Measure E) (f : E → ℝ) (κ : ∀ n, Kernel (Fin n → E) ℝ) (n : ℕ)
    (h α : ℝ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin n => localTilt P (score P f) n h)
    {x | ∫ y, f y ∂(localTilt P (score P f) n h) ∈ equalTailed (κ n x) α}




def LocalCoverage (P : Measure E) (f : E → ℝ) (κ : ∀ n, Kernel (Fin n → E) ℝ) (D : Set ℝ) : Prop :=
  ∀ h : ℝ, ∀ α ∈ D,
    ENNReal.ofReal (1 - α) ≤ liminf (fun n => coverageProb P f κ n h α) atTop

 
noncomputable def empiricalErrorLaw (κ : ∀ n, Kernel (Fin n → E) ℝ) (f : E → ℝ) (n : ℕ)
    (x : Fin n → E) : Measure ℝ :=
  (κ n x).map fun y => √n * (y - empMean f n x)

theorem equalTailed_subset (ν : Measure ℝ) [IsProbabilityMeasure ν] {α β : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) (h : α ≤ β) :
    equalTailed ν β ⊆ equalTailed ν α :=
  Icc_subset_Icc (lawQuantile_mono ν (by linarith [hα.1]) (by linarith) (by linarith [hβ.2]))
    (lawQuantile_mono ν (by linarith [hβ.2]) (by linarith) (by linarith [hα.1]))



theorem LocalCoverage.of_dense {P : Measure E} {f : E → ℝ} {κ : ∀ n, Kernel (Fin n → E) ℝ}
    [∀ n, IsMarkovKernel (κ n)] {D : Set ℝ} (hD : D ⊆ Ioo 0 1) (hdense : Ioo 0 1 ⊆ closure D)
    (hcov : LocalCoverage P f κ D) : LocalCoverage P f κ (Ioo 0 1) := by
  intro h α hα
  refine le_of_forall_lt fun c hc => ?_
  have hc1 : c ≠ ∞ := (hc.trans ENNReal.ofReal_lt_top).ne
  have hc2 : c.toReal < 1 - α := (ENNReal.lt_ofReal_iff_toReal_lt hc1).mp hc
  obtain ⟨β, hβD, hβ⟩ : ∃ β ∈ D, β ∈ Ioo α (1 - c.toReal) := by
    have hmid : (α + (1 - c.toReal)) / 2 ∈ closure D := by
      refine hdense ⟨by linarith [hα.1], ?_⟩
      have h0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
      linarith [hα.2]
    obtain ⟨β, hβ1, hβ2⟩ := mem_closure_iff.mp hmid (Ioo α (1 - c.toReal)) isOpen_Ioo
      ⟨by linarith, by linarith⟩
    exact ⟨β, hβ2, hβ1⟩
  have h1 : c < ENNReal.ofReal (1 - β) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hc1).mpr (by linarith [hβ.2])
  refine h1.trans_le ((hcov h β hβD).trans (liminf_le_liminf (Eventually.of_forall fun n => ?_)))
  exact measure_mono fun x hx => equalTailed_subset (κ n x) hα (hD hβD) hβ.1.le hx

theorem le_tsub_one_iff {a ε : ℝ≥0∞} (hε : 0 < ε) : ε ≤ a - 1 ↔ 1 + ε ≤ a := by
  constructor
  · intro h
    have h1 : 1 ≤ a := by
      by_contra h2
      rw [tsub_eq_zero_of_le (not_le.mp h2).le] at h
      exact absurd h (not_le.mpr hε)
    exact (ENNReal.le_sub_iff_add_le_left ENNReal.one_ne_top h1).mp h
  · intro h
    exact (ENNReal.le_sub_iff_add_le_left ENNReal.one_ne_top (le_self_add.trans h)).mpr h

section Forward

variable {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ} {B : ℝ}
  {κ : ∀ n, Kernel (Fin n → E) ℝ} [∀ n, IsMarkovKernel (κ n)] {K : ℝ≥0}

 
noncomputable def standardizedLaw (v : ℝ) (κ : ∀ n, Kernel (Fin n → E) ℝ)
    [∀ n, IsMarkovKernel (κ n)]
    (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K) (n : ℕ)
    (x : Fin n → E) : fourthMomentBall (((√v)⁻¹ ^ 4).toNNReal * K) :=
  ⟨((κ n x).map fun y => √n / √v * (y - ∫ z, z ∂(κ n x))).toProbabilityMeasure, by
    change ∫⁻ y, ENNReal.ofReal (y ^ 4)
      ∂((κ n x).map fun y => √n / √v * (y - ∫ z, z ∂(κ n x))) ≤ _
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    have he : ∀ y : ℝ, ENNReal.ofReal ((√n / √v * (y - ∫ z, z ∂(κ n x))) ^ 4) =
        ENNReal.ofReal ((√v)⁻¹ ^ 4) *
          ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) := fun y => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    simp only [he]
    rw [lintegral_const_mul _ (by fun_prop), ENNReal.coe_mul]
    exact mul_le_mul_right (hK n x) _⟩

variable (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K)

theorem coe_standardizedLaw (v : ℝ) (n : ℕ) (x : Fin n → E) :
    ((standardizedLaw v κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ) =
      (κ n x).map fun y => √n / √v * (y - ∫ z, z ∂(κ n x)) := rfl

theorem measurable_standardizedLaw (v : ℝ) (n : ℕ) : Measurable (standardizedLaw v κ hK n) :=
  Measurable.subtype_mk (measurable_rescale (κ n) (√n / √v) (measurable_kernel_mean (κ n)))

 
theorem integral_standardizedLaw (v : ℝ) (n : ℕ) (x : Fin n → E) :
    ∫ y, y ∂((standardizedLaw v κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ) = 0 := by
  have hi := integrable_id_of_mem_ball (standardizedLaw v κ hK n x)
  rw [coe_standardizedLaw] at hi ⊢
  rw [integral_map (by fun_prop) (by fun_prop)]
  rcases eq_or_ne (√(n : ℝ) / √v) 0 with h0 | h0
  · simp [h0]
  · have hi' : Integrable (fun y => √(n : ℝ) / √v * (y - ∫ z, z ∂(κ n x))) (κ n x) :=
      hi.comp_measurable (by fun_prop)
    have hy : Integrable (fun y : ℝ => y) (κ n x) := by
      have h1 := (hi'.const_mul (√(n : ℝ) / √v)⁻¹).add (integrable_const (∫ z, z ∂(κ n x)))
      refine h1.congr (ae_of_all _ fun y => ?_)
      simp only [Pi.add_apply]
      rw [inv_mul_cancel_left₀ h0]
      ring
    rw [integral_const_mul, integral_sub hy (integrable_const _)]
    simp

omit [IsProbabilityMeasure P] in
include hK in
 
theorem second_moment_ne_top (hv : 0 < Var[f; P]) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(κ n x) ≠ ∞ := by
  have ha : 0 < √(n : ℝ) / √Var[f; P] :=
    div_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn)) (Real.sqrt_pos.mpr hv)
  refine lintegral_sq_ne_top_of_rescale _ ha (∫ z, z ∂(κ n x)) ?_
  have h1 := lintegral_sq_le_of_mem_ball (standardizedLaw Var[f; P] κ hK n x)
  rw [coe_standardizedLaw] at h1
  exact (h1.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.coe_lt_top⟩)).ne

omit [IsProbabilityMeasure P] in
 
theorem halfWidthSq_standardizedLaw (hv : 0 < Var[f; P]) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    halfWidthSq ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ) =
      ENNReal.ofReal (reportedWidth (κ n x) Var[f; P] n) := by
  rw [coe_standardizedLaw]
  exact halfWidthSq_rescale_eq_reportedWidth (κ n x) hv hn _ (second_moment_ne_top hK hv hn x)

omit [IsProbabilityMeasure P] in
 
theorem map_standardizedLaw {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    (((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ).map fun y =>
      (√n / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P) - scoreSum (score P f) n x) + y) =
      (κ n x).map fun y => √n / √Var[f; P] * (y - empMean f n x) := by
  rw [coe_standardizedLaw, scoreSum_score hn, ← mul_sub,
    ← map_rescale (κ n x) (√n / √Var[f; P]) (∫ z, z ∂(κ n x)) (empMean f n x)]
  congr 1
  funext y
  ring

omit [IsProbabilityMeasure P] in
 
theorem wassersteinTwo_empiricalErrorLaw (hv : 0 < Var[f; P]) (n : ℕ) (x : Fin n → E) :
    wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal) =
      ENNReal.ofReal √Var[f; P] * wassersteinTwo
        ((κ n x).map fun y => √n / √Var[f; P] * (y - empMean f n x)) (gaussianReal 0 1) := by
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.mpr hv
  rw [← wassersteinTwo_map_const_mul _ _ hs, gaussianReal_map_const_mul,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  · rw [empiricalErrorLaw]
    congr 1
    funext y
    simp only [Function.comp_apply]
    field_simp
  · congr 1
    · simp
    · ext
      simp [Real.sq_sqrt hv.le, hv.le]

 
theorem coverage_event_eq (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) {n : ℕ}
    (hpos : 0 < n) {h : ℝ} (hn : h ^ 2 * (2 * B / √Var[f; P]) ^ 2 ≤ n) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    {x | ∫ y, f y ∂(localTilt P (score P f) n h) ∈ equalTailed (κ n x) (1 - u)} =
      {x | |√n / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P) +
        lawMidpoint ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ) u -
          h| ≤ lawHalfWidth ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) :
            Measure ℝ) u} := by
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.mpr hv
  have hn0 : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
  have ha : 0 < √(n : ℝ) / √Var[f; P] := div_pos hn0 hs
  ext x
  simp only [mem_ofPred_eq]
  rw [mem_equalTailed_iff, integral_localTilt hf hB hv hn,
    coe_standardizedLaw, lawMidpoint_rescale _ ha _ hu, lawHalfWidth_rescale _ ha _ hu]
  have he : √(n : ℝ) / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P) +
      √(n : ℝ) / √Var[f; P] * (lawMidpoint (κ n x) u - ∫ z, z ∂(κ n x)) - h =
      √(n : ℝ) / √Var[f; P] *
        (lawMidpoint (κ n x) u - (∫ y, f y ∂P + h * √Var[f; P] * (√(n : ℝ))⁻¹)) := by
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos ha, mul_le_mul_iff_right₀ ha]

 
theorem measurableSet_coverage (P : Measure E) (f : E → ℝ) (n : ℕ) (h u : ℝ) :
    MeasurableSet {x | |√n / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P) +
        lawMidpoint ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ) u -
          h| ≤ lawHalfWidth ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) :
            Measure ℝ) u} := by
  have hY : Measurable fun x => √n / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P) :=
    ((measurable_kernel_mean (κ n)).sub_const _).const_mul _
  have hp : Measurable fun x =>
      (((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ)), (u : ℝ)) :=
    (measurable_subtypeVal.comp (measurable_standardizedLaw hK _ n)).prodMk measurable_const
  have h1 : Measurable fun x => lawMidpoint
      ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ) u :=
    Measurable.comp
      (g := fun x : ProbabilityMeasure ℝ × ℝ => lawMidpoint (x.1 : Measure ℝ) x.2)
      (f := fun x => (((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ)), (u : ℝ)))
      measurable_lawMidpoint hp
  have h2 : Measurable fun x => lawHalfWidth
      ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ) u :=
    Measurable.comp
      (g := fun x : ProbabilityMeasure ℝ × ℝ => lawHalfWidth (x.1 : Measure ℝ) x.2)
      (f := fun x => (((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ)), (u : ℝ)))
      measurable_lawHalfWidth hp
  exact measurableSet_le (continuous_abs.measurable.comp ((hY.add h1).sub_const h)) h2

include hK in



theorem vanishes_of_localCoverage (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P])
    {D : Set ℝ} (hD : D ⊆ Ioo 0 1) (hdense : Ioo 0 1 ⊆ closure D) (hcov : LocalCoverage P f κ D)
    (hwidth : VanishesInProbability P fun n x =>
      ENNReal.ofReal (reportedWidth (κ n x) Var[f; P] n - 1)) :
    VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal) := by
  have hg := isBoundedScore_score hf hB hv
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.mpr hv
  have hall := hcov.of_dense hD hdense
  have hμm := measurable_standardizedLaw (κ := κ) hK Var[f; P]
  have hYm : ∀ n, Measurable fun x : Fin n → E =>
      √(n : ℝ) / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P) := fun n =>
    ((measurable_kernel_mean (κ n)).sub_const _).const_mul _
  have hmain := fun ε hε => tendsto_wassersteinTwo_of_coverage
    (P := fun n => Measure.pi fun _ : Fin n => P) (T := fun n => scoreSum (score P f) n)
    (Y := fun n x => √(n : ℝ) / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P))
    (μ := standardizedLaw Var[f; P] κ hK)
    (L := fun h n => likelihood (score P f) (h * (√n)⁻¹) n)
    (fun n => measurable_scoreSum hg.measurable n) hYm hμm
    (fun h n => measurable_likelihood hg.measurable _ n) (fun n x => by simp [likelihood])
    hg.tendsto_scoreSum
    (fun h => by
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
        (h ^ 2 * (2 * B / √Var[f; P]) ^ 2)] with n hn
      exact (hg.lintegral_likelihood (local_scale_le hn) n).le)
    (fun h ε hε => hg.tendsto_measure_likelihood_add_le h hε)
    (fun n => ae_of_all _ fun x => integral_standardizedLaw hK _ n x)
    (fun h u hu => by
      have h1 := hall h (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [sub_sub_cancel] at h1
      refine h1.trans (le_of_eq (liminf_congr ?_))
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
        (h ^ 2 * (2 * B / √Var[f; P]) ^ 2), eventually_gt_atTop 0] with n hn hpos
      rw [coverageProb, coverage_event_eq hK hf hB hv hpos hn hu]
      simp only [localTilt]
      rw [hg.pi_scoreTilt (local_scale_le hn), withDensity_apply _
        (measurableSet_coverage hK P f n h u)])
    (fun ε hε => by
      have h1 := hwidth ε (by exact_mod_cast hε)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hpos
      have hm : MeasurableSet {x : Fin n → E | 1 + (ε : ℝ≥0∞) ≤ halfWidthSq
          ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ)} :=
        measurableSet_le measurable_const
          ((continuous_halfWidthSq (K := ((√Var[f; P])⁻¹ ^ 4).toNNReal * K)).measurable.comp
            (hμm n))
      rw [← measure_samplePrefix P hm]
      congr 1
      ext ω
      simp only [mem_ofPred_eq]
      rw [halfWidthSq_standardizedLaw hK hv hpos, ENNReal.ofReal_sub _ zero_le_one,
        ENNReal.ofReal_one, le_tsub_one_iff (by exact_mod_cast hε)])
    (ε := ε) hε
  intro ε hε
  have hσ0 : ENNReal.ofReal √Var[f; P] ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hε' : 0 < ε / ENNReal.ofReal √Var[f; P] :=
    ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hmain _ hε')
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hpos
  rw [← map_samplePrefix P n]
  refine le_trans (measure_mono fun ω hω => ?_) (Measure.le_map_apply
    (measurable_samplePrefix n).aemeasurable _)
  have hω' : ε ≤ wassersteinTwo (empiricalErrorLaw κ f n (samplePrefix n ω))
    (gaussianReal 0 Var[f; P].toNNReal) := hω
  rw [wassersteinTwo_empiricalErrorLaw hv, ← map_standardizedLaw hK hpos] at hω'
  rw [mem_preimage, mem_ofPred_eq]
  exact ENNReal.div_le_of_le_mul' hω'

end Forward

end CovarianceLoss.GaussianInterval
