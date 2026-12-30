import CovarianceLoss.BetaMoment
import CovarianceLoss.RandomMeasureMoment

open MeasureTheory ProbabilityTheory Filter

namespace CovarianceLoss.HilbertCoupling

variable {Ω E H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q] {s : ℝ}
  {M : Kernel Ω E} [IsMarkovKernel M]

def BetaMarginals (μ : Measure Ω) (M : Kernel Ω E) (q : Measure E) (s : ℝ) : Prop :=
  ∀ A, MeasurableSet A → μ.map (fun ω ↦ (M ω).real A) =
    if q.real A = 0 then Measure.dirac 0 else
    if q.real A = 1 then Measure.dirac 1 else betaMeasure (s * q.real A) (s * (1 - q.real A))

theorem rectangles_of_beta (hs : 0 < s) (h : BetaMarginals μ M q s) :
    RectangleMoments μ M q s := by
  apply rectangles_of_squares
  intro A hA
  have hm : Measurable (fun ω ↦ (M ω).real A) := (M.measurable_coe hA).ennreal_toReal
  have hf : StronglyMeasurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, h A hA]
  split
  · next h₀ => simp [h₀]
  split
  · next h₁ =>
      rw [integral_dirac, h₁]
      field_simp
  · next h₀ h₁ =>
      have hp := lt_of_le_of_ne (measureReal_nonneg (μ := q) (s := A)) (Ne.symm h₀)
      have hq := lt_of_le_of_ne (measureReal_le_one (μ := q) (s := A)) h₁
      rw [beta_second_moment (mul_pos hs hp) (mul_pos hs (sub_pos.2 hq)),
        show s * q.real A + s * (1 - q.real A) = s by ring]
      field_simp

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

theorem variance_of_beta (hs : 0 < s) (h : BetaMarginals μ M q s)
    (hm : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    (∫ ω, ‖(∫ x, Φ x ∂M ω) - ∫ x, Φ x ∂q‖ ^ 2 ∂μ) = featureVariance q Φ / (s + 1) :=
  variance_of_rectangles hs (rectangles_of_beta hs h) hm hi

theorem remaining_variance_one (h : BetaMarginals μ M q 1)
    (hm : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    (∫ ω, featureVariance (M ω) Φ ∂μ) = featureVariance q Φ / 2 := by
  rw [remaining_variance one_pos (rectangles_of_beta one_pos h) hm hi]
  ring

theorem residual_row_cost (hs : 0 < s) (h : BetaMarginals μ M q 1)
    (hm : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    (∫ w : ℝ, (1 - w) ^ 2 ∂betaMeasure s 1) *
        (∫ ω, ∫ y, ‖Φ y - (∫ x, Φ x ∂M ω)‖ ^ 2 ∂M ω ∂μ) =
      featureVariance q Φ / ((s + 1) * (s + 2)) := by
  have he := mixture_of_rectangles one_pos (rectangles_of_beta one_pos h)
  have hiM : MemLp Φ 2 (M ∘ₘ μ) := by rwa [he]
  have hr : (∫ ω, ∫ y, ‖Φ y - (∫ x, Φ x ∂M ω)‖ ^ 2 ∂M ω ∂μ) =
      ∫ ω, featureVariance (M ω) Φ ∂μ := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_integrable_of_integrable_comp hiM.norm.integrable_sq] with ω hω
    exact (featureVariance_eq ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hω)).symm
  rw [hr, remaining_variance_one h hm hi, beta_residual_weight hs]
  ring

theorem scaled_beta_variance {a : ℝ} (ha : 0 < a) (n : ℕ) (h : BetaMarginals μ M q (a + n))
    (hm : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    (∫ ω, ‖Real.sqrt n • ((∫ x, Φ x ∂M ω) - ∫ x, Φ x ∂q)‖ ^ 2 ∂μ) =
      n / (a + n + 1) * featureVariance q Φ := by
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n),
    integral_const_mul, variance_of_beta (by positivity) h hm hi]
  ring

theorem beta_scale_le {a : ℝ} (ha : 0 < a) (n : ℕ) (h : BetaMarginals μ M q (a + n))
    (hm : StronglyMeasurable Φ) {B : ℝ} (hb : 0 ≤ B) (hbound : ∀ᵐ x ∂q, ‖Φ x‖ ≤ B) :
    Real.sqrt (∫ ω, ‖Real.sqrt n • ((∫ x, Φ x ∂M ω) - ∫ x, Φ x ∂q)‖ ^ 2 ∂μ) ≤ B := by
  have hi : MemLp Φ 2 q := MemLp.of_bound hm.aestronglyMeasurable B hbound
  rw [scaled_beta_variance ha n h hm hi, Real.sqrt_le_left hb]
  have hv : featureVariance q Φ ≤ B ^ 2 := by
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    have hu : (∫ x, ‖Φ x‖ ^ 2 ∂q) ≤ ∫ _ : E, B ^ 2 ∂q := by
      apply integral_mono_ae hi.norm.integrable_sq (integrable_const _)
      filter_upwards [hbound] with x hₓ
      exact pow_le_pow_left₀ (norm_nonneg _) hₓ 2
    simpa using hu
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (n : ℝ) / (a + n + 1))).trans ?_
  exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (by positivity)).2 (by linarith))

end CovarianceLoss.HilbertCoupling
