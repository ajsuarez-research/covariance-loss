import CovarianceLoss.FeatureCovariance
import Mathlib.Probability.CondVar

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open scoped RealInnerProductSpace Real

namespace CovarianceLoss.HilbertCoupling.RandomDesign

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem condExp_polarized (m : MeasurableSpace Ω) {X Y Z T : Ω → ℝ}
    (ix : Integrable X μ) (iy : Integrable Y μ) (iz : Integrable Z μ)
    (hh : ∀ ω, X ω - Y ω - Z ω = 2 * T ω) :
    μ[X | m] - μ[Y | m] - μ[Z | m] =ᵐ[μ] (2 : ℝ) • μ[T | m] := by
  have h := (condExp_sub (ix.sub iy) iz m).symm
  rw [show X - Y - Z = (2 : ℝ) • T from funext hh] at h
  refine EventuallyEq.trans ?_ (h.trans (condExp_smul (2 : ℝ) T m))
  filter_upwards [condExp_sub ix iy m] with ω hω
  simp only [Pi.sub_apply] at hω ⊢
  rw [hω]

theorem covariance_drop (m : MeasurableSpace Ω) {X : Ω → H}
    {V W : Ω → H →L[ℝ] H} (hp : ∀ ω, (V ω).IsPositive) (hq : ∀ ω, (W ω).IsPositive)
    (ix : ∀ u : H, MemLp (fun ω ↦ ⟪u, X ω⟫) 2 μ)
    (iw : ∀ u : H, Integrable (fun ω ↦ ⟪u, W ω u⟫) μ)
    (hdiag : ∀ u : H, μ[(fun ω ↦ ⟪u, X ω⟫ ^ 2) | m] =ᵐ[μ]
      (fun ω ↦ ⟪u, V ω u⟫) - μ[(fun ω ↦ ⟪u, W ω u⟫) | m]) (u v : H) :
    μ[(fun ω ↦ ⟪u, X ω⟫ * ⟪v, X ω⟫) | m] =ᵐ[μ]
      (fun ω ↦ ⟪u, V ω v⟫) - μ[(fun ω ↦ ⟪u, W ω v⟫) | m] := by
  have p (A : H →L[ℝ] H) (h : A.IsPositive) :
      ⟪u + v, A (u + v)⟫ - ⟪u, A u⟫ - ⟪v, A v⟫ = 2 * ⟪u, A v⟫ := by
    rw [real_inner_comm (A (u + v)) (u + v), real_inner_comm (A u) u, real_inner_comm (A v) v,
      ← h.isSymmetric.apply_clm]
    linarith [real_polarize A h u v]
  have hX := condExp_polarized (μ := μ) m (T := fun ω ↦ ⟪u, X ω⟫ * ⟪v, X ω⟫)
    (ix (u + v)).integrable_sq (ix u).integrable_sq (ix v).integrable_sq
    (fun ω ↦ by simp only [inner_add_left]; ring)
  have hW := condExp_polarized m (T := fun ω ↦ ⟪u, W ω v⟫)
    (iw (u + v)) (iw u) (iw v) (fun ω ↦ p _ (hq ω))
  filter_upwards [hX, hW, hdiag (u + v), hdiag u, hdiag v] with ω h1 h2 h3 h4 h5
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 ⊢
  linarith [p _ (hp ω)]

end CovarianceLoss.HilbertCoupling.RandomDesign
