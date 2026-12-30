import CovarianceLoss.BoundedLipschitz
import CovarianceLoss.DistributionLimit.LevelPath
















namespace CovarianceLoss.UniformLoss

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.DistributionLimit CovarianceLoss.GaussianInterval

open scoped ENNReal



def PathsWithin {Ω A T : Type*} [MeasurableSpace Ω] [MeasurableSpace A] (P : Measure Ω)
    (Y : Ω → T → ℝ) (μ : Measure A) (X : A → T → ℝ) (ε : ℝ) : Prop :=
  ∃ π : Measure (Ω × A), IsProbabilityMeasure π ∧ π.fst = P ∧ π.snd = μ ∧
    π {z | ∃ t, ε < |X z.2 t - Y z.1 t|} ≤ ENNReal.ofReal ε

namespace PathsWithin

variable {Ω A T : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω}
  {Y : Ω → T → ℝ} {μ : Measure A} {X : A → T → ℝ} {ε : ℝ}

 
theorem abs_integral_sub_le (h : PathsWithin P Y μ X ε) (hε : 0 ≤ ε) (hX : Measurable X)
    (hY : Measurable Y) {H : (T → ℝ) → ℝ} (hH : IsPathFunctional H) :
    |∫ a, H (X a) ∂μ - ∫ ω, H (Y ω) ∂P| ≤ 3 * ε := by
  obtain ⟨π, hπ, h1, h2, h3⟩ := h
  set S : Set (Ω × A) := {z | ∃ t, ε < |X z.2 t - Y z.1 t|} with hS
  have hm1 : Measurable fun z : Ω × A => H (X z.2) := hH.measurable.comp (hX.comp measurable_snd)
  have hm2 : Measurable fun z : Ω × A => H (Y z.1) := hH.measurable.comp (hY.comp measurable_fst)
  have hi1 : Integrable (fun z : Ω × A => H (X z.2)) π :=
    Integrable.of_bound hm1.aestronglyMeasurable 1 (ae_of_all _ fun z => hH.abs_le _)
  have hi2 : Integrable (fun z : Ω × A => H (Y z.1)) π :=
    Integrable.of_bound hm2.aestronglyMeasurable 1 (ae_of_all _ fun z => hH.abs_le _)
  have h4 : ∫ a, H (X a) ∂μ = ∫ z, H (X z.2) ∂π := by
    rw [← h2]
    exact integral_map measurable_snd.aemeasurable (hH.measurable.comp hX).aestronglyMeasurable
  have h5 : ∫ ω, H (Y ω) ∂P = ∫ z, H (Y z.1) ∂π := by
    rw [← h1]
    exact integral_map measurable_fst.aemeasurable (hH.measurable.comp hY).aestronglyMeasurable
  have hS' : MeasurableSet (toMeasurable π S) := measurableSet_toMeasurable π S
  have hi3 : Integrable (fun z => ε + (toMeasurable π S).indicator (fun _ => (2 : ℝ)) z) π :=
    (integrable_const ε).add ((integrable_const 2).indicator hS')
  have h6 (z : Ω × A) : |H (X z.2) - H (Y z.1)| ≤
      ε + (toMeasurable π S).indicator (fun _ => (2 : ℝ)) z := by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem (subset_toMeasurable π S hz)]
      have h7 := hH.abs_le (X z.2)
      have h8 := hH.abs_le (Y z.1)
      rw [abs_le] at h7 h8 ⊢
      constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]
    · have h7 : |H (X z.2) - H (Y z.1)| ≤ ε :=
        hH.lipschitz _ _ ε fun t => not_lt.1 fun ht => hz ⟨t, ht⟩
      exact h7.trans (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => zero_le_two) z))
  have h7 : π.real (toMeasurable π S) ≤ ε := by
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hε h3
  rw [h4, h5, ← integral_sub hi1 hi2]
  calc |∫ z, (H (X z.2) - H (Y z.1)) ∂π| ≤ ∫ z, |H (X z.2) - H (Y z.1)| ∂π :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, (ε + (toMeasurable π S).indicator (fun _ => (2 : ℝ)) z) ∂π :=
        integral_mono (hi1.sub hi2).abs hi3 h6
    _ = ε + π.real (toMeasurable π S) * 2 := by
        rw [integral_add (integrable_const ε) ((integrable_const 2).indicator hS'),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hS', smul_eq_mul]
    _ ≤ 3 * ε := by linarith

 
theorem isPathFunctional_eval {g : ℝ → ℝ} (hg : ∀ r, |g r| ≤ 1) (hl : LipschitzWith 1 g) (t : T) :
    IsPathFunctional fun p : T → ℝ => g (p t) where
  measurable := hl.continuous.measurable.comp (measurable_pi_apply t)
  abs_le _ := hg _
  lipschitz p p' δ hp := by
    have h1 := hl.dist_le_mul (p t) (p' t)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
    exact h1.trans (hp t)

 
theorem boundedLipschitz_le (h : PathsWithin P Y μ X ε) (hε : 0 ≤ ε) (hX : Measurable X)
    (hY : Measurable Y) (t : T) :
    boundedLipschitz (μ.map fun a => X a t) (P.map fun ω => Y ω t) ≤ ENNReal.ofReal (3 * ε) := by
  have hXt : Measurable fun a => X a t := measurable_pi_iff.1 hX t
  have hYt : Measurable fun ω => Y ω t := measurable_pi_iff.1 hY t
  refine iSup_le fun g => iSup_le fun hg => iSup_le fun hl => ENNReal.ofReal_le_ofReal ?_
  have hgm : Measurable g := hl.continuous.measurable
  have h1 := integral_map (μ := μ) hXt.aemeasurable (f := g) hgm.aestronglyMeasurable
  have h2 := integral_map (μ := P) hYt.aemeasurable (f := g) hgm.aestronglyMeasurable
  have h3 := h.abs_integral_sub_le hε hX hY (isPathFunctional_eval hg hl t)
  rw [h1, h2]
  exact h3

end PathsWithin

end CovarianceLoss.UniformLoss
