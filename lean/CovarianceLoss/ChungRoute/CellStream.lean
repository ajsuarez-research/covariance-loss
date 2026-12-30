import CovarianceLoss.ChungRoute.OffsetGain
import CovarianceLoss.CellStreams.LocalState





















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E] {b c B : ℝ} {S₀ : Measure E} [IsProbabilityMeasure S₀]
  {f : E → ℝ}



theorem integral_localState_eq_recursion (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (z : ℕ → E) (m : ℕ) :
    ∫ x, f x ∂localState b c S₀ z m =
      recursion (fun i => c / (b + i + 1)) (∫ x, f x ∂S₀) (fun i => f (z i)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [integral_localState_succ hb hc0 hc1 hf.stronglyMeasurable
      (fun x => by rw [Real.norm_eq_abs]; exact hB x) m, ih, recursion_succ, smul_eq_mul,
      smul_eq_mul]

variable (P : Measure E) [IsProbabilityMeasure P]




theorem tendstoInDistribution_localState_of_chung (hb : 0 < b) (hc : 1 / 2 < c) (hc1 : c ≤ 1)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    TendstoInDistribution (fun (m : ℕ) (y : ℕ → E) =>
        √m * (∫ x, f x ∂localState b c S₀ y m - ∫ z, f z ∂P)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => P)
        (gaussianReal 0 (c ^ 2 * Var[f; P] / (2 * c - 1)).toNNReal) := by
  have hc0 : 0 ≤ c := by linarith
  have h1 := ChungLimit.tendstoInDistribution_recursion_of_chung P hb.le hc (by linarith) hf hB
    (StepWeights.abs_integral_le_of_bound (q := S₀) hB)
  simp only [integral_localState_eq_recursion hb hc0 hc1 hf hB]
  exact h1



theorem tendsto_second_moment_localState_of_chung (hb : 0 < b) (hc : 1 / 2 < c) (hc1 : c ≤ 1)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    Tendsto (fun m : ℕ => (m : ℝ) * ∫ y, (∫ x, f x ∂localState b c S₀ y m - ∫ z, f z ∂P) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
      (𝓝 (c ^ 2 * Var[f; P] / (2 * c - 1))) := by
  have hc0 : 0 ≤ c := by linarith
  have h1 := ChungLimit.tendsto_second_moment_recursion_of_chung P hb.le hc (by linarith) hf hB
    (StepWeights.abs_integral_le_of_bound (q := S₀) hB)
  simp only [integral_localState_eq_recursion hb hc0 hc1 hf hB]
  exact h1

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}



theorem inner_integral_localState_sub (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (h : H) (y : ℕ → E) (m : ℕ) :
    ⟪h, ∫ x, Φ x ∂localState b c S₀ y m - ∫ z, Φ z ∂P⟫ =
      ∫ x, ⟪h, Φ x⟫ ∂localState b c S₀ y m - ∫ z, ⟪h, Φ z⟫ ∂P := by
  have hp := isProbabilityMeasure_localState (z := y) (S₀ := S₀) hb hc0 hc1 m
  have hi (μ : Measure E) [IsFiniteMeasure μ] : Integrable Φ μ :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  rw [inner_sub_right, integral_inner (hi _) h, integral_inner (hi _) h]




theorem tendstoInDistribution_inner_localState_of_chung (hb : 0 < b) (hc : 1 / 2 < c)
    (hc1 : c ≤ 1) (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (h : H) :
    TendstoInDistribution (fun (m : ℕ) (y : ℕ → E) =>
        √m * ⟪h, ∫ x, Φ x ∂localState b c S₀ y m - ∫ z, Φ z ∂P⟫) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => P)
        (gaussianReal 0 (c ^ 2 * Var[fun x => ⟪h, Φ x⟫; P] / (2 * c - 1)).toNNReal) := by
  have hc0 : 0 ≤ c := by linarith
  have hf : Measurable fun x => ⟪h, Φ x⟫ :=
    ((continuous_const.inner continuous_id).comp_stronglyMeasurable hΦ).measurable
  have hfB (x : E) : |⟪h, Φ x⟫| ≤ ‖h‖ * B :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))
  have h1 := tendstoInDistribution_localState_of_chung (S₀ := S₀) P hb hc hc1 hf hfB
  simp only [inner_integral_localState_sub P hb hc0 hc1 hΦ hB]
  exact h1

end Projection

end CovarianceLoss.CellStreams
