import CovarianceLoss.GaussianInterval.CellCoverage
import CovarianceLoss.GaussianInterval.ExitFunctional
import CovarianceLoss.GaussianInterval.SingleLevel
import CovarianceLoss.PrintedForms.IntervalLimits












namespace CovarianceLoss.PrintedForms

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal NNReal Topology BoundedContinuousFunction

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] {a : ℝ} {g : E → ℝ} {z : ℝ}



theorem measurableSet_switched (R : HarmonicRule E a) (hg : Measurable g) (n : ℕ) :
    MeasurableSet[MeasurableSpace.comap (samplePrefix (E := E) n) inferInstance]
      (samplePrefix n ⁻¹' stoppedBy (exitEvent (R.predictiveMean g) z) n) :=
  ⟨_, measurableSet_stoppedBy (measurableSet_exitEvent (R.measurable_predictiveMean hg) z) n, rfl⟩

variable [Nonempty E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a)





theorem tendsto_wassersteinTwo_of_distinct (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1) (hz : 0 < z)
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsNormalizedBrownian W P) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    (x : ∀ i, Fin (l i) → E) (hx : ∀ i, Function.Injective (x i))
    (h0 : Tendsto (fun i => (urnExitRule Q₀ ha hg z).predictiveMean g (l i) (x i)) atTop (𝓝 0)) :
    Tendsto (fun i => wassersteinTwo
      (centredErrorLaw ((urnExitRule Q₀ ha hg z).terminalLaw g) (l i) (x i)) (stopLaw z W P)) atTop
        (𝓝 0) := by
  have h1 : Tendsto (fun i => (⟨l i, x i⟩ : Σ n, Fin n → E)) atTop
      (distinctHistories ((urnExitRule Q₀ ha hg z).predictiveMean g)) := by
    rw [distinctHistories, tendsto_inf, tendsto_inf, tendsto_comap_iff, tendsto_comap_iff,
      tendsto_principal]
    exact ⟨⟨hl, h0⟩, Eventually.of_forall hx⟩
  have h2 := (tendsto_wassersteinTwo_of_embeddedUrn Q₀ ha hg hg1 hz hW).comp h1
  simpa only [Function.comp_def] using h2

variable {P : Measure E} [IsProbabilityMeasure P] [NullSingletonClass P]



theorem tendsto_integral_predictiveMean_sub (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    (hP : ∫ x, g x ∂P = 0) (h : ℝ) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f (√n * ((urnExitRule Q₀ ha hg z).predictiveMean g n x -
        ∫ y, g y ∂(localTilt P (score P g) n h)))
          ∂(Measure.pi fun _ : Fin n => localTilt P (score P g) n h)) atTop
      (𝓝 (∫ y, f y ∂(gaussianReal 0 1))) := by
  have hB : ∀ x, |g x| ≤ 1 := fun x => by
    rw [← sq_le_one_iff_abs_le_one, hg1 x]
  have hσ : 0 < Var[g; P] := by
    rw [variance_eq_integral hg.aemeasurable, hP]
    simp only [sub_zero, hg1, integral_const, probReal_univ, one_smul, zero_lt_one]
  let T := fun (n : ℕ) (x : Fin n → E) =>
    √n * ((urnExitRule Q₀ ha hg z).predictiveMean g n x - ∫ y, g y ∂(localTilt P (score P g) n h))
  have hT (n : ℕ) : Measurable (T n) :=
    (((urnExitRule Q₀ ha hg z).measurable_predictiveMean hg n).sub_const _).const_mul _
  have hS := isBoundedScore_score (P := P) hg hB hσ
  have h1 := tendsto_integral_of_Icc (Q := fun n =>
    (Measure.pi fun _ : Fin n => localTilt P (score P g) n h).map (T n))
    (G := gaussianReal 0 1) ?_ (fun s u => ?_) f
  · refine h1.congr fun n => ?_
    rw [integral_map (hT n).aemeasurable f.continuous.aestronglyMeasurable]
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (h ^ 2 * (2 * 1 / √Var[g; P]) ^ 2)] with n hn
    have := hS.isProbabilityMeasure_localTilt hn
    exact (Measure.isProbabilityMeasure_map_iff (hT n).aemeasurable).2 inferInstance
  · have h2 := tendsto_measure_sub_urnExitRule (P := P) Q₀ ha hg (z := z) hg1 hP h (-u) (-s)
    have h3 : gaussianReal 0 1 (Icc (-u) (-s)) = gaussianReal 0 1 (Icc s u) := by
      have h4 := gaussianReal_map_neg (μ := 0) (v := 1)
      rw [neg_zero] at h4
      nth_rw 1 [← h4]
      rw [Measure.map_apply measurable_neg measurableSet_Icc]
      congr 1
      ext y
      simp only [mem_preimage, mem_Icc, neg_le_neg_iff]
      exact and_comm
    rw [h3] at h2
    refine h2.congr fun n => ?_
    rw [Measure.map_apply (hT n) measurableSet_Icc]
    congr 1
    ext x
    have h5 : ∫ y, y ∂((urnExitRule Q₀ ha hg z).terminalLaw g n x) =
        (urnExitRule Q₀ ha hg z).predictiveMean g n x :=
      (urnExitRule Q₀ ha hg z).integral_terminalLaw ha hg hB n x
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, T, h5]
    constructor
    · rintro ⟨h6, h7⟩
      constructor <;> nlinarith
    · rintro ⟨h6, h7⟩
      constructor <;> nlinarith

end CovarianceLoss.PrintedForms
