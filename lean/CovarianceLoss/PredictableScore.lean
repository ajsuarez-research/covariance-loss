import CovarianceLoss.InformationDrop

open MeasureTheory ProbabilityTheory Filter

namespace CovarianceLoss.HilbertCoupling.RandomDesign

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem scaled_moments {m : MeasurableSpace Ω} (hm : m ≤ m₀) {b e : Ω → ℝ}
    (hb : StronglyMeasurable[m] b) {C : ℝ} (hC : ∀ ω, |b ω| ≤ C)
    (he : MemLp e 2 μ) (h₁ : μ[e | m] =ᵐ[μ] 0) (h₂ : μ[e ^ 2 | m] =ᵐ[μ] 1) :
    MemLp (b * e) 2 μ ∧ μ[b * e | m] =ᵐ[μ] 0 ∧ μ[(b * e) ^ 2 | m] =ᵐ[μ] b ^ 2 := by
  have hbe : MemLp (b * e) 2 μ := by
    refine (he.const_mul C).mono (((hb.mono hm).aestronglyMeasurable).mul
      he.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hC ω).trans (le_abs_self C)) (abs_nonneg _)
  refine ⟨hbe, ?_, ?_⟩
  · refine (condExp_mul_of_stronglyMeasurable_left hb (hbe.integrable (by norm_num))
      (he.integrable (by norm_num))).trans ?_
    filter_upwards [h₁] with ω hω
    simp only [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]
  · have hsq : Integrable ((b * e) ^ 2) μ := hbe.integrable_sq
    rw [mul_pow] at hsq ⊢
    refine (condExp_mul_of_stronglyMeasurable_left (hb.pow 2) hsq he.integrable_sq).trans ?_
    filter_upwards [h₂] with ω hω
    simp only [Pi.mul_apply, hω, Pi.one_apply, mul_one]

theorem predictable_score {ℱ : Filtration ℕ m₀} {G : ℕ → MeasurableSpace Ω}
    (hg : ∀ j, ℱ j ≤ G j) (hg' : ∀ j, G j ≤ m₀)
    {Y A b e : ℕ → Ω → ℝ} (hy : StronglyAdapted ℱ Y) (ha : StronglyAdapted ℱ A)
    (hm : ∀ j, StronglyMeasurable[G j] (A (j + 1)))
    (hb : ∀ j, StronglyMeasurable[G j] (b j))
    (h₀ : MemLp (Y 0) 2 μ) (hnon : ∀ j ω, 0 ≤ A j ω) {C : ℝ} (hC : ∀ ω, A 0 ω ≤ C)
    (hstep : ∀ j, Y (j + 1) - Y j = b j * e j)
    (hdrop : ∀ j ω, b j ω ^ 2 = A j ω - A (j + 1) ω)
    (he : ∀ j, MemLp (e j) 2 μ)
    (h₁ : ∀ j, μ[e j | G j] =ᵐ[μ] 0) (h₂ : ∀ j, μ[e j ^ 2 | G j] =ᵐ[μ] 1)
    {n N : ℕ} (hn : n ≤ N) :
    (∀ j, MemLp (Y j) 2 μ) ∧ (∀ j, Integrable (A j) μ) ∧
    (∀ j, μ[Y (j + 1) - Y j | G j] =ᵐ[μ] 0) ∧
    (∀ j, μ[(Y (j + 1) - Y j) ^ 2 | G j] =ᵐ[μ] A j - A (j + 1)) ∧
    μ[Y N | ℱ n] =ᵐ[μ] Y n ∧ Var[Y N; μ | ℱ n] =ᵐ[μ] A n - μ[A N | ℱ n] := by
  have hbound (j : ℕ) (ω : Ω) : A j ω ≤ C := by
    induction j with
    | zero => exact hC ω
    | succ j ih => linarith [hdrop j ω, sq_nonneg (b j ω)]
  have hscale (j : ℕ) (ω : Ω) : |b j ω| ≤ Real.sqrt C := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, hdrop]
    exact (sub_le_self _ (hnon (j + 1) ω)).trans (hbound j ω)
  have h (j : ℕ) := scaled_moments (hg' j) (hb j) (hscale j) (he j) (h₁ j) (h₂ j)
  have hi (j : ℕ) : MemLp (Y j) 2 μ := by
    induction j with
    | zero => exact h₀
    | succ j ih =>
      rw [show Y (j + 1) = b j * e j + Y j from sub_eq_iff_eq_add.mp (hstep j)]
      exact (h j).1.add ih
  have ia (j : ℕ) : Integrable (A j) μ := by
    refine Integrable.of_bound ((ha j).mono (ℱ.le j)).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hnon j ω)]
    exact hbound j ω
  have hv (j : ℕ) : μ[(Y (j + 1) - Y j) ^ 2 | G j] =ᵐ[μ] A j - A (j + 1) := by
    rw [hstep]
    exact (h j).2.2.trans (EventuallyEq.of_eq (funext (hdrop j)))
  have hz (j : ℕ) : μ[Y (j + 1) - Y j | G j] =ᵐ[μ] 0 := by
    rw [hstep]
    exact (h j).2.1
  exact ⟨hi, ia, hz, hv, telescope hg hg' hy ha hm hi ia hz hv hn⟩

end CovarianceLoss.HilbertCoupling.RandomDesign
