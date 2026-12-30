import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Order.CountableDenseLinearOrder

namespace Agreement.Probability

theorem exists_lt_re_spectrum {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} {r : ℝ} (h : ∀ z ∈ spectrum ℂ A, r < z.re) :
    ∃ ρ : ℝ, r < ρ ∧ ∀ z ∈ spectrum ℂ A, ρ < z.re := by
  classical
  have hfin := (Matrix.finite_spectrum A).image Complex.re
  obtain ⟨ρ, hr, hρ⟩ := Order.exists_between_finsets ({r} : Finset ℝ) hfin.toFinset (by
    intro x hx y hy
    rw [Finset.mem_singleton] at hx
    subst x
    obtain ⟨z, hz, rfl⟩ := hfin.mem_toFinset.mp hy
    exact h z hz)
  exact ⟨ρ, hr r (by simp), fun z hz ↦ hρ z.re (hfin.mem_toFinset.mpr ⟨z, hz, rfl⟩)⟩

end Agreement.Probability
