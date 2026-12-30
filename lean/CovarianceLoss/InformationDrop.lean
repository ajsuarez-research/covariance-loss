import Mathlib.Probability.CondVar
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Filter

namespace CovarianceLoss.HilbertCoupling.RandomDesign

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem one_step {m : MeasurableSpace Ω} (hm : m ≤ m₀) {X Y A B : Ω → ℝ}
    (hx : StronglyMeasurable[m] X) (hb : StronglyMeasurable[m] B)
    (ix : Integrable X μ) (iy : MemLp Y 2 μ) (ib : Integrable B μ)
    (h₁ : μ[Y - X | m] =ᵐ[μ] 0) (h₂ : μ[(Y - X) ^ 2 | m] =ᵐ[μ] A - B) :
    μ[Y | m] =ᵐ[μ] X ∧ μ[Y ^ 2 + B | m] =ᵐ[μ] X ^ 2 + A := by
  have hmean : μ[Y | m] =ᵐ[μ] X := by
    have hs := condExp_sub (iy.integrable (by norm_num)) ix m
    rw [condExp_of_stronglyMeasurable hm hx ix] at hs
    filter_upwards [hs.symm.trans h₁] with ω hω
    exact sub_eq_zero.mp hω
  have hvar : Var[Y; μ | m] =ᵐ[μ] A - B := by
    refine EventuallyEq.trans (condExp_congr_ae ?_) h₂
    filter_upwards [hmean] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply, hω]
  have hv := (condVar_ae_eq_condExp_sq_sub_sq_condExp hm iy).symm.trans hvar
  have hi : Integrable (Y ^ 2) μ := iy.integrable_sq
  have ha := condExp_add hi ib m
  rw [condExp_of_stronglyMeasurable hm hb ib] at ha
  refine ⟨hmean, ha.trans ?_⟩
  filter_upwards [hv, hmean] with ω he he'
  simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, he'] at he ⊢
  linarith

variable {ℱ : Filtration ℕ m₀} {G : ℕ → MeasurableSpace Ω}

theorem iterate_conditioning (hg : ∀ j, ℱ j ≤ G j) (hg' : ∀ j, G j ≤ m₀)
    {Y : ℕ → Ω → ℝ} (hi : ∀ j, Integrable (Y j) μ) (hy : StronglyAdapted ℱ Y)
    (ht : ∀ j, μ[Y (j + 1) | G j] =ᵐ[μ] Y j) {n N : ℕ} (hn : n ≤ N) :
    μ[Y N | ℱ n] =ᵐ[μ] Y n := by
  induction N, hn using Nat.le_induction with
  | base => exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le n) (hy n) (hi n))
  | succ j hj ih =>
    have hle := (ℱ.mono hj).trans (hg j)
    exact (condExp_condExp_of_le hle (hg' j)).symm.trans ((condExp_congr_ae (ht j)).trans ih)

theorem telescope (hg : ∀ j, ℱ j ≤ G j) (hg' : ∀ j, G j ≤ m₀)
    {Y A : ℕ → Ω → ℝ} (hy : StronglyAdapted ℱ Y) (ha : StronglyAdapted ℱ A)
    (hm : ∀ j, StronglyMeasurable[G j] (A (j + 1)))
    (iy : ∀ j, MemLp (Y j) 2 μ) (ia : ∀ j, Integrable (A j) μ)
    (h₁ : ∀ j, μ[Y (j + 1) - Y j | G j] =ᵐ[μ] 0)
    (h₂ : ∀ j, μ[(Y (j + 1) - Y j) ^ 2 | G j] =ᵐ[μ] A j - A (j + 1))
    {n N : ℕ} (hn : n ≤ N) :
    μ[Y N | ℱ n] =ᵐ[μ] Y n ∧ Var[Y N; μ | ℱ n] =ᵐ[μ] A n - μ[A N | ℱ n] := by
  have isq (i : ℕ) : Integrable (Y i ^ 2) μ := (iy i).integrable_sq
  have iY (i : ℕ) := (iy i).integrable (by norm_num)
  have h (j : ℕ) := one_step (hg' j) ((hy j).mono (hg j)) (hm j)
    (iY j) (iy (j + 1)) (ia (j + 1)) (h₁ j) (h₂ j)
  have hmean := iterate_conditioning hg hg' iY hy (fun j ↦ (h j).1) hn
  have hsq := iterate_conditioning hg hg' (Y := fun j ↦ Y j ^ 2 + A j)
    (fun j ↦ (isq j).add (ia j)) (fun j ↦ ((hy j).pow 2).add (ha j)) (fun j ↦ (h j).2) hn
  have he := (condExp_add (isq N) (ia N) (ℱ n)).symm.trans hsq
  refine ⟨hmean, (condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le n) (iy N)).trans ?_⟩
  filter_upwards [he, hmean] with ω hω hm'
  simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, hm'] at hω ⊢
  linarith

end CovarianceLoss.HilbertCoupling.RandomDesign
