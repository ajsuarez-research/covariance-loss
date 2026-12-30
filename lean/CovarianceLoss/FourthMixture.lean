import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
open scoped RealInnerProductSpace

namespace CovarianceLoss.Dirichlet

variable {E H : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {X : E → H} {B : ℝ}

omit [CompleteSpace H] [IsProbabilityMeasure P] [MeasurableSpace E] in
theorem mixture_fourth_expansion (x y : H) (a b : ℝ) :
    ‖a • x + b • y‖ ^ 4 =
      a ^ 4 * ‖x‖ ^ 4 + b ^ 4 * ‖y‖ ^ 4 +
      (2 * a ^ 2 * b ^ 2 * ‖y‖ ^ 2) * ‖x‖ ^ 2 + (4 * a ^ 2 * b ^ 2) * ⟪y, x⟫ ^ 2 +
      (4 * a ^ 3 * b) * ⟪y, ‖x‖ ^ 2 • x⟫ + (4 * a * b ^ 3 * ‖y‖ ^ 2) * ⟪y, x⟫ := by
  rw [show ‖a • x + b • y‖ ^ 4 = (‖a • x + b • y‖ ^ 2) ^ 2 by ring,
    norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm x y]
  ring

omit [CompleteSpace H] in
theorem integrable_norm_sq_smul (hm : StronglyMeasurable X) (hb : ∀ x, ‖X x‖ ≤ B) :
    Integrable (fun x ↦ ‖X x‖ ^ 2 • X x) P := by
  refine Integrable.of_bound ((hm.norm.pow 2).smul hm).aestronglyMeasurable (B ^ 2 * B)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2) (hb x)
    (norm_nonneg _) (sq_nonneg _)

theorem mixture_fourth_integral (hm : StronglyMeasurable X) (hb : ∀ x, ‖X x‖ ≤ B)
    (hc : ∫ x, X x ∂P = 0) (y : H) (a b : ℝ) :
    (∫ x, ‖a • X x + b • y‖ ^ 4 ∂P) =
      a ^ 4 * (∫ x, ‖X x‖ ^ 4 ∂P) + b ^ 4 * ‖y‖ ^ 4 +
      (2 * a ^ 2 * b ^ 2 * ‖y‖ ^ 2) * (∫ x, ‖X x‖ ^ 2 ∂P) +
      (4 * a ^ 2 * b ^ 2) * (∫ x, ⟪y, X x⟫ ^ 2 ∂P) +
      (4 * a ^ 3 * b) * ⟪y, ∫ x, ‖X x‖ ^ 2 • X x ∂P⟫ := by
  have h₁ : Integrable X P := Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
  have h₂ (k : ℕ) (hk : k ≠ 0) : Integrable (fun x ↦ ‖X x‖ ^ k) P :=
    (MemLp.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)).integrable_norm_pow hk
  have h₃ : Integrable (fun x ↦ ⟪y, X x⟫ ^ 2) P := by
    have hm' : StronglyMeasurable (fun x ↦ ⟪y, X x⟫) := stronglyMeasurable_const.inner hm
    have hp : MemLp (fun x ↦ ⟪y, X x⟫) 2 P :=
      MemLp.of_bound hm'.aestronglyMeasurable (‖y‖ * B) (ae_of_all _ fun x ↦
        (norm_inner_le_norm y (X x)).trans (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)))
    exact hp.integrable_sq
  have h₄ := integrable_norm_sq_smul (P := P) hm hb
  simp_rw [mixture_fourth_expansion]
  rw [integral_add, integral_add, integral_add, integral_add, integral_add,
    integral_const, probReal_univ, one_smul]
  · simp only [integral_const_mul, integral_inner h₄ y, integral_inner h₁ y, hc,
      inner_zero_right, mul_zero, add_zero]
  · exact (h₂ 4 (by decide)).const_mul _
  · exact integrable_const _
  · exact ((h₂ 4 (by decide)).const_mul _).add (integrable_const _)
  · exact (h₂ 2 (by decide)).const_mul _
  · exact (((h₂ 4 (by decide)).const_mul _).add (integrable_const _)).add
      ((h₂ 2 (by decide)).const_mul _)
  · exact h₃.const_mul _
  · exact ((((h₂ 4 (by decide)).const_mul _).add (integrable_const _)).add
      ((h₂ 2 (by decide)).const_mul _)).add (h₃.const_mul _)
  · exact (h₄.const_inner y).const_mul _
  · exact (((((h₂ 4 (by decide)).const_mul _).add (integrable_const _)).add
      ((h₂ 2 (by decide)).const_mul _)).add (h₃.const_mul _)).add
      ((h₄.const_inner y).const_mul _)
  · exact (h₁.const_inner y).const_mul _

theorem independent_fourth_integral {S : Type*} [MeasurableSpace S]
    {Q : Measure S} [IsProbabilityMeasure Q] {Y : S → H} {C : ℝ}
    (hm : StronglyMeasurable X) (hb : ∀ x, ‖X x‖ ≤ B) (hc : ∫ x, X x ∂P = 0)
    (hn : StronglyMeasurable Y) (hd : ∀ y, ‖Y y‖ ≤ C) (hy : ∫ y, Y y ∂Q = 0)
    (a b : ℝ) :
    (∫ y, ∫ x, ‖a • X x + b • Y y‖ ^ 4 ∂P ∂Q) =
      a ^ 4 * (∫ x, ‖X x‖ ^ 4 ∂P) + b ^ 4 * (∫ y, ‖Y y‖ ^ 4 ∂Q) +
      a ^ 2 * b ^ 2 * (2 * (∫ x, ‖X x‖ ^ 2 ∂P) * (∫ y, ‖Y y‖ ^ 2 ∂Q) +
        4 * ∫ y, ∫ x, ⟪Y y, X x⟫ ^ 2 ∂P ∂Q) := by
  let d := ∫ x, ‖X x‖ ^ 2 • X x ∂P
  let v := ∫ x, ‖X x‖ ^ 2 ∂P
  let w := ∫ x, ‖X x‖ ^ 4 ∂P
  have hY : Integrable Y Q := Integrable.of_bound hn.aestronglyMeasurable C (ae_of_all _ hd)
  have hYp (k : ℕ) (hk : k ≠ 0) : Integrable (fun y ↦ ‖Y y‖ ^ k) Q :=
    (MemLp.of_bound hn.aestronglyMeasurable C (ae_of_all _ hd)).integrable_norm_pow hk
  have hm' : StronglyMeasurable (fun z : S × E ↦ ⟪Y z.1, X z.2⟫) :=
    (hn.comp_measurable measurable_fst).inner (hm.comp_measurable measurable_snd)
  have hi : MemLp (fun z : S × E ↦ ⟪Y z.1, X z.2⟫) 2 (Q.prod P) := by
    refine MemLp.of_bound hm'.aestronglyMeasurable (C * B) (ae_of_all _ fun z ↦ ?_)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hd z.1) (hb z.2) (norm_nonneg _) ((norm_nonneg _).trans (hd z.1)))
  have hj : Integrable (fun y ↦ ∫ x, ⟪Y y, X x⟫ ^ 2 ∂P) Q :=
    hi.integrable_sq.integral_prod_left
  have he (y : S) :
      (∫ x, ‖a • X x + b • Y y‖ ^ 4 ∂P) =
      a ^ 4 * w + b ^ 4 * ‖Y y‖ ^ 4 + (2 * a ^ 2 * b ^ 2 * v) * ‖Y y‖ ^ 2 +
      (4 * a ^ 2 * b ^ 2) * (∫ x, ⟪Y y, X x⟫ ^ 2 ∂P) +
      (4 * a ^ 3 * b) * ⟪d, Y y⟫ := by
    rw [mixture_fourth_integral hm hb hc, real_inner_comm (Y y) d]
    unfold d v w
    ring
  simp_rw [he]
  have h₁ := integrable_const (μ := Q) (a ^ 4 * w)
  have h₂ := (hYp 4 (by decide)).const_mul (b ^ 4)
  have h₃ := (hYp 2 (by decide)).const_mul (2 * a ^ 2 * b ^ 2 * v)
  have h₄ := hj.const_mul (4 * a ^ 2 * b ^ 2)
  have h₅ := (hY.const_inner (𝕜 := ℝ) d).const_mul (4 * a ^ 3 * b)
  rw [integral_add, integral_add, integral_add, integral_add, integral_const, probReal_univ, one_smul]
  · simp only [integral_const_mul, integral_inner hY d, hy, inner_zero_right, mul_zero, add_zero]
    unfold v w
    ring
  · exact h₁
  · exact h₂
  · exact h₁.add h₂
  · exact h₃
  · exact (h₁.add h₂).add h₃
  · exact h₄
  · exact ((h₁.add h₂).add h₃).add h₄
  · exact h₅

end CovarianceLoss.Dirichlet
