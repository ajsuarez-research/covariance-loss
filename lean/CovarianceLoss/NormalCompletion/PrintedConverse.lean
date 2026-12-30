import CovarianceLoss.GaussianInterval.TiltedConverse
import CovarianceLoss.GaussianInterval.UrnLimit
import CovarianceLoss.NormalCompletion.FilledIntervals
import CovarianceLoss.NormalCompletion.HistoryLimit
















namespace CovarianceLoss.NormalCompletion

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

section Limit

variable {K : ℝ≥0} {𝒳 : ℕ → Type*} [∀ k, MeasurableSpace (𝒳 k)] {P : ∀ k, Measure (𝒳 k)}
  [∀ k, IsProbabilityMeasure (P k)] {T Y : ∀ k, 𝒳 k → ℝ} {μ : ∀ k, 𝒳 k → fourthMomentBall K}
  {ρ : ProbabilityMeasure (ℝ × ℝ × fourthMomentBall K)}



theorem ae_mem_completable (hT : ∀ k, Measurable (T k)) (hY : ∀ k, Measurable (Y k))
    (hμ : ∀ k, Measurable (μ k))
    (hlim : Tendsto (fun k => ((P k).map fun x => (T k x, Y k x, μ k x)).toProbabilityMeasure)
      atTop (𝓝 ρ))
    (h : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun k => P k {x |
      ε ≤ completableDist ((μ k x : ProbabilityMeasure ℝ) : Measure ℝ)}) atTop (𝓝 0)) :
    ∀ᵐ z ∂(ρ : Measure (ℝ × ℝ × fourthMomentBall K)),
      (z.2.2 : ProbabilityMeasure ℝ) ∈ completable := by
  have h1 := ae_le_of_tendsto_measure hT hY hμ hlim (continuous_completableDist (K := K)) (c := 0)
    (by simpa only [zero_add] using h)
  filter_upwards [h1] with z hz
  exact mem_completable_of_completableDist_eq_zero (nonpos_iff_eq_zero.1 hz)

end Limit

section Model

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {g : E → ℝ}
  {B : ℝ} {K : ℝ≥0} {Y : ∀ n, (Fin n → E) → ℝ} {μ : ∀ n, (Fin n → E) → fourthMomentBall K}
  {ns : ℕ → ℕ} {ρ : ProbabilityMeasure (ℝ × ℝ × fourthMomentBall K)}




theorem limit_identification_of_completableDist (hg : IsBoundedScore P g B)
    (hY : ∀ n, Measurable (Y n)) (hμ : ∀ n, Measurable (μ n)) (hns : Tendsto ns atTop atTop)
    (hlim : Tendsto (fun k => ((Measure.pi fun _ : Fin (ns k) => P).map fun x =>
      (scoreSum g (ns k) x, Y (ns k) x, μ (ns k) x)).toProbabilityMeasure) atTop (𝓝 ρ))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1)
    (hcov : ∀ h, ∀ u ∈ Ioo u₀ 1, ENNReal.ofReal u ≤
      liminf (fun n => (Measure.pi fun _ : Fin n => localTilt P g n h) {x |
        |Y n x + lawMidpoint ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) u - h| ≤
          lawHalfWidth ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ) u}) atTop)
    (hG : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {x |
      ε ≤ completableDist ((μ n x : ProbabilityMeasure ℝ) : Measure ℝ)}) atTop (𝓝 0)) :
    ∀ᵐ z ∂(ρ : Measure (ℝ × ℝ × fourthMomentBall K)),
      z.2.1 = z.1 ∧ ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) = gaussianReal 0 1 := by
  refine random_law_of_mem_completable hu₀ measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd))
    (hg.map_fst_joint_limit hY hμ hns hlim) (fun h => ?_)
    (ae_mem_completable (P := fun k => Measure.pi fun _ : Fin (ns k) => P)
      (T := fun k => scoreSum g (ns k)) (Y := fun k => Y (ns k)) (μ := fun k => μ (ns k))
      (fun _ => measurable_scoreSum hg.measurable _) (fun _ => hY _) (fun _ => hμ _) hlim
      fun ε hε => (hG ε hε).comp hns)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hu₀.1.le)
    (hg.ae_limsup_coverage_le hY hμ hns hlim), ae_restrict_mem measurableSet_Ioo] with u hu1 hu2
  exact (hcov h u hu2).trans
    ((hns.liminf_le_liminf_comp).trans (le_trans liminf_le_limsup (hu1 h)))

end Model

section Rule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {f : E → ℝ} {B : ℝ} {P : Measure E} [IsProbabilityMeasure P]

omit [StandardBorelSpace E] [Nonempty E] in
theorem score_eq_affine (P : Measure E) (f : E → ℝ) : score P f =
    fun y => -((√Var[f; P])⁻¹ * ∫ y, f y ∂P) + (√Var[f; P])⁻¹ * f y := by
  funext y
  rw [score]
  ring

omit [IsProbabilityMeasure P] in


theorem centredErrorLaw_score (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ)
    (x : Fin n → E) : centredErrorLaw (R.terminalLaw (score P f)) n x =
      (R.terminalLaw f n x).map fun y =>
        √n / √Var[f; P] * (y - ∫ z, z ∂(R.terminalLaw f n x)) := by
  have hi : Integrable (fun z : ℝ => z) (R.terminalLaw f n x) := by
    rw [R.terminalLaw_apply hf]
    refine (integrable_map_measure (by fun_prop)
      (measurable_pathTerminal_right _ hf x).aemeasurable).2 ?_
    exact ((((R.harmonicSteps n).harmonicPath (by positivity) hf hB x).memLp_terminal
      ((R.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hf hB x) 1).integrable le_rfl)
  have : IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf n
  rw [centredErrorLaw, score_eq_affine, R.terminalLaw_affine ha hf hB,
    integral_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
  refine congrArg (fun F => (R.terminalLaw f n x).map F) (funext fun y => ?_)
  simp only [Function.comp_apply, integral_const, probReal_univ, one_smul]
  ring

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure P] in
 
theorem variance_score (Q : Measure E) [IsProbabilityMeasure Q] (hf : Measurable f)
    (hv : 0 < Var[f; P]) : Var[score P f; Q] = Var[f; Q] / Var[f; P] := by
  rw [score_eq_affine, variance_const_add (hf.const_mul _).aestronglyMeasurable,
    variance_const_mul, inv_pow, Real.sq_sqrt hv.le]
  ring





theorem vanishes_of_high_level_coverage (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {D : Set ℝ} {α₀ : ℝ} (hD : D ⊆ Ioo 0 1) (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1)
    (hdense : Ioo 0 α₀ ⊆ closure D)
    (hceil : VanishesInProbability P fun n x =>
      ENNReal.ofReal (Var[f; R.opinion n x] - Var[f; P]))
    (hcov : LocalCoverage P f (R.terminalLaw f) D) :
    VanishesInProbability P fun n x => wassersteinTwo
      (empiricalErrorLaw (R.terminalLaw f) f n x) (gaussianReal 0 Var[f; P].toNNReal) := by
  have hκ : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have hK := fourth_moment_le_of_terminalBounds (R.terminalBounds ha hf hB)
  have hg := isBoundedScore_score hf hB hv
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.mpr hv
  have hall := hcov.of_dense_below hD hα₀.2.le hdense
  have hu₀ : 1 - α₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα₀.2], by linarith [hα₀.1]⟩
  have hμm := measurable_standardizedLaw (κ := R.terminalLaw f) hK Var[f; P]
  have hYm : ∀ n, Measurable fun x : Fin n → E =>
      √(n : ℝ) / √Var[f; P] * (∫ z, z ∂(R.terminalLaw f n x) - ∫ y, f y ∂P) := fun n =>
    ((measurable_kernel_mean (R.terminalLaw f n)).sub_const _).const_mul _
  have hcov' : ∀ h, ∀ u ∈ Ioo (1 - α₀) 1, ENNReal.ofReal u ≤
      liminf (fun n => (Measure.pi fun _ : Fin n => localTilt P (score P f) n h) {x |
        |√(n : ℝ) / √Var[f; P] * (∫ z, z ∂(R.terminalLaw f n x) - ∫ y, f y ∂P) + lawMidpoint
          ((standardizedLaw Var[f; P] (R.terminalLaw f) hK n x : ProbabilityMeasure ℝ) :
            Measure ℝ) u - h| ≤ lawHalfWidth ((standardizedLaw Var[f; P] (R.terminalLaw f) hK n x :
              ProbabilityMeasure ℝ) : Measure ℝ) u}) atTop := by
    intro h u hu
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu₀.1.trans hu.1, hu.2⟩
    have h1 := hall h (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [sub_sub_cancel] at h1
    refine h1.trans (le_of_eq (liminf_congr ?_))
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (h ^ 2 * (2 * B / √Var[f; P]) ^ 2), eventually_gt_atTop 0] with n hn hpos
    rw [coverageProb, coverage_event_eq hK hf hB hv hpos hn hu']
  have hceil' : VanishesInProbability P fun n x =>
      ENNReal.ofReal (Var[score P f; R.opinion n x] - 1) := by
    refine (hceil.const_mul (c := ENNReal.ofReal (Var[f; P])⁻¹) ENNReal.ofReal_ne_top).mono
      (Eventually.of_forall fun n x => le_of_eq ?_)
    rw [variance_score _ hf hv, ← ENNReal.ofReal_mul (inv_nonneg.2 hv.le)]
    congr 1
    field_simp
  have hG : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {x |
      ε ≤ completableDist ((standardizedLaw Var[f; P] (R.terminalLaw f) hK n x :
        ProbabilityMeasure ℝ) : Measure ℝ)}) atTop (𝓝 0) := by
    refine (vanishesInProbability_iff fun n =>
      (continuous_completableDist.measurable.comp (hμm n))).1 ?_
    refine (vanishes_completableDist R ha hg.measurable hg.bound hceil').mono
      (Eventually.of_forall fun n x => le_of_eq ?_)
    simp only [Function.comp_apply]
    rw [centredErrorLaw_score R ha hf hB, coe_standardizedLaw]
  have htight := isTightMeasureSet_of_high_level_cover (P := fun n => Measure.pi fun _ : Fin n => P)
    (Y := fun n x => √(n : ℝ) / √Var[f; P] * (∫ z, z ∂(R.terminalLaw f n x) - ∫ y, f y ∂P))
    (μ := standardizedLaw Var[f; P] (R.terminalLaw f) hK) hu₀ hYm fun u hu => by
      have h0 : ∀ n, localTilt P (score P f) n 0 = P := fun n => by simp [localTilt, scoreTilt]
      simpa only [h0] using hcov' 0 u hu
  have hmain := fun ε hε => tendsto_wassersteinTwo_of_joint_limits
    (P := fun n => Measure.pi fun _ : Fin n => P) (T := fun n => scoreSum (score P f) n)
    (Y := fun n x => √(n : ℝ) / √Var[f; P] * (∫ z, z ∂(R.terminalLaw f n x) - ∫ y, f y ∂P))
    (μ := standardizedLaw Var[f; P] (R.terminalLaw f) hK)
    (fun n => measurable_scoreSum hg.measurable n) hYm hμm hg.tendsto_scoreSum htight
    (fun ns hns ρ hρ => limit_identification_of_completableDist hg hYm hμm hns hρ hu₀ hcov' hG)
    (ε := ε) hε
  intro ε hε
  have hε' : 0 < ε / ENNReal.ofReal √Var[f; P] := ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hmain _ hε')
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hpos
  rw [← map_samplePrefix P n]
  refine le_trans (measure_mono fun ω hω => ?_) (Measure.le_map_apply
    (measurable_samplePrefix n).aemeasurable _)
  have hω' : ε ≤ wassersteinTwo (empiricalErrorLaw (R.terminalLaw f) f n (samplePrefix n ω))
    (gaussianReal 0 Var[f; P].toNNReal) := hω
  rw [wassersteinTwo_empiricalErrorLaw hv, ← map_standardizedLaw hK hpos] at hω'
  rw [mem_preimage, mem_ofPred_eq]
  exact ENNReal.div_le_of_le_mul' hω'

end Rule

end CovarianceLoss.NormalCompletion
