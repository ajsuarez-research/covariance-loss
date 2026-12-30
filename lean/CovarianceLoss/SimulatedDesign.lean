import CovarianceLoss.PredictableScore
import CovarianceLoss.ScoreCorrection

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open scoped RealInnerProductSpace Real

namespace CovarianceLoss.HilbertCoupling.RandomDesign

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem applied_measurable {m : MeasurableSpace Ω} {V : Ω → H →L[ℝ] H} {x : Ω → H}
    (hV : StronglyMeasurable[m] V) (hx : StronglyMeasurable[m] x) :
    StronglyMeasurable[m] (fun ω ↦ V ω (x ω)) := by
  have h : Continuous (fun p : (H →L[ℝ] H) × H ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact h.comp_stronglyMeasurable (hV.prodMk hx)

theorem scale_measurable {m : MeasurableSpace Ω} {V W : Ω → H →L[ℝ] H}
    {x : Ω → H} {w : Ω → ℝ} (u : H) (hV : StronglyMeasurable[m] V)
    (hW : StronglyMeasurable[m] W) (hx : StronglyMeasurable[m] x)
    (hw : StronglyMeasurable[m] w) :
    StronglyMeasurable[m] (fun ω ↦ scoreScale (V ω) (W ω) (x ω) u (w ω)) := by
  have h : StronglyMeasurable[m] (fun ω ↦ ⟪x ω, V ω (x ω)⟫) :=
    hx.inner (applied_measurable hV hx)
  have h' : StronglyMeasurable[m] (fun ω ↦ ⟪u, W ω (x ω)⟫) :=
    stronglyMeasurable_const.inner (applied_measurable hW hx)
  exact (Real.continuous_sqrt.comp_stronglyMeasurable
    (hw.mul ((stronglyMeasurable_const (b := (1 : ℝ))).add (hw.mul h)))).mul h'

theorem simulated_design {ℱ : Filtration ℕ m₀} {G : ℕ → MeasurableSpace Ω}
    (hg : ∀ j, ℱ j ≤ G j) (hg' : ∀ j, G j ≤ m₀)
    {β x : ℕ → Ω → H} {A V : ℕ → Ω → H →L[ℝ] H} {w d r : ℕ → Ω → ℝ}
    (hβ : StronglyAdapted ℱ β) (hV : StronglyAdapted ℱ V)
    (hnew : ∀ j, StronglyMeasurable[G j] (V (j + 1)))
    (hx : ∀ j, StronglyMeasurable[G j] (x j)) (hw : ∀ j, StronglyMeasurable[G j] (w j))
    {β₀ : H} {V₀ : H →L[ℝ] H} (hβ₀ : ∀ ω, β 0 ω = β₀) (hV₀ : ∀ ω, V 0 ω = V₀)
    (hA : ∀ j ω, A (j + 1) ω = A j ω + w j ω • rankOne ℝ (x j ω) (x j ω))
    (hAV : ∀ j ω, A j ω * V j ω = 1) (hVA : ∀ j ω, V j ω * A j ω = 1)
    (hp : ∀ j ω, (V j ω).IsPositive) (hw' : ∀ j ω, 0 < w j ω)
    (hd : ∀ j ω, 0 < d j ω)
    (hstep : ∀ j ω, β (j + 1) ω = β j ω +
      correction (V j ω) (x j ω) (w j ω) (d j ω) • V (j + 1) ω (r j ω • x j ω))
    (he : ∀ j, MemLp (fun ω ↦ r j ω / √(d j ω)) 2 μ)
    (h₁ : ∀ j, μ[(fun ω ↦ r j ω / √(d j ω)) | G j] =ᵐ[μ] 0)
    (h₂ : ∀ j, μ[(fun ω ↦ (r j ω / √(d j ω)) ^ 2) | G j] =ᵐ[μ] 1)
    (u : H) {n N : ℕ} (hn : n ≤ N) :
    (∀ j, MemLp (fun ω ↦ ⟪u, β j ω⟫) 2 μ) ∧
    (∀ j, Integrable (fun ω ↦ ⟪u, V j ω u⟫) μ) ∧
    (∀ j, μ[(fun ω ↦ ⟪u, β (j + 1) ω⟫ - ⟪u, β j ω⟫) | G j] =ᵐ[μ] 0) ∧
    (∀ j, μ[(fun ω ↦ (⟪u, β (j + 1) ω⟫ - ⟪u, β j ω⟫) ^ 2) | G j] =ᵐ[μ]
      fun ω ↦ ⟪u, V j ω u⟫ - ⟪u, V (j + 1) ω u⟫) ∧
    μ[(fun ω ↦ ⟪u, β N ω⟫) | ℱ n] =ᵐ[μ] (fun ω ↦ ⟪u, β n ω⟫) ∧
    Var[(fun ω ↦ ⟪u, β N ω⟫); μ | ℱ n] =ᵐ[μ]
      (fun ω ↦ ⟪u, V n ω u⟫) - μ[(fun ω ↦ ⟪u, V N ω u⟫) | ℱ n] := by
  let Y := fun j ω ↦ ⟪u, β j ω⟫
  let D := fun j ω ↦ ⟪u, V j ω u⟫
  let b := fun j ω ↦ scoreScale (V j ω) (V (j + 1) ω) (x j ω) u (w j ω)
  refine predictable_score hg hg' (Y := Y) (A := D) (b := b)
    (e := fun j ω ↦ r j ω / √(d j ω)) (C := ⟪u, V₀ u⟫)
    (fun j ↦ stronglyMeasurable_const.inner (hβ j))
    (fun j ↦ stronglyMeasurable_const.inner (applied_measurable (hV j) stronglyMeasurable_const))
    (fun j ↦ stronglyMeasurable_const.inner (applied_measurable (hnew j) stronglyMeasurable_const))
    (fun j ↦ scale_measurable u ((hV j).mono (hg j)) (hnew j) (hx j) (hw j))
    ?_ (fun j ω ↦ (hp j ω).inner_nonneg_right u) ?_ ?_ ?_ he h₁ h₂ hn
  · rw [show Y 0 = (fun _ ↦ ⟪u, β₀⟫) by funext ω; simp only [Y, hβ₀]]
    exact memLp_const _
  · intro ω
    simp only [D, hV₀, le_refl]
  · intro j
    funext ω
    simp only [Y, Pi.sub_apply, Pi.mul_apply, hstep, inner_add_right, add_sub_cancel_left]
    exact normalized_step _ _ _ _ (hd j ω) _ _
  · intro j ω
    exact scoreScale_sq (hp j ω) (hAV j ω) _ _ (hw' j ω)
      (by rw [← hA]; exact hVA (j + 1) ω)

end CovarianceLoss.HilbertCoupling.RandomDesign
