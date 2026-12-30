import CovarianceLoss.ClippedHeat

open Set Filter Topology
open scoped Real

namespace CovarianceLoss.GaussianInterval.Clipped

inductive Axis
  | time
  | space

def HasPartial (d : Axis) (f g : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ, t < 1 → match d with
    | .time => HasDerivAt (fun s => f s x) (g t x) t
    | .space => HasDerivAt (f t) (g t x) x

def HasPartials : List Axis → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop
  | [], f, g => f = g
  | d :: ds, f, g => ∃ h, HasPartial d f h ∧ HasPartials ds h g

noncomputable def inverseScale (t : ℝ) : ℝ := (√(1-t))⁻¹

noncomputable def argument (b t x : ℝ) : ℝ := (x+b) / √(1-t)

inductive GaussianTerm (b : ℝ) : (ℝ → ℝ → ℝ) → Prop
  | density : GaussianTerm b (fun t x => stdPDF (argument b t x))
  | scale {f} (k : ℝ) (hf : GaussianTerm b f) : GaussianTerm b (fun t x => k * f t x)
  | shift {f} (hf : GaussianTerm b f) :
      GaussianTerm b (fun t x => argument b t x * f t x)
  | inv {f} (hf : GaussianTerm b f) :
      GaussianTerm b (fun t x => inverseScale t * f t x)
  | add {f g} (hf : GaussianTerm b f) (hg : GaussianTerm b g) :
      GaussianTerm b (fun t x => f t x + g t x)

theorem stdPDF_moment_bound (k : ℕ) (y : ℝ) :
    |y| ^ k * |stdPDF y| ≤ (k.factorial : ℝ) * (√(2 * π))⁻¹ * Real.exp (1 / 2) := by
  have h : |y| ^ k ≤ (k.factorial : ℝ) * Real.exp |y| := by
    have h := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) k
    rw [div_le_iff₀ (by positivity), mul_comm (Real.exp _)] at h
    exact h
  refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans ?_
  rw [abs_of_pos (stdPDF_pos _), stdPDF_eq, mul_mul_mul_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (|y| - 1), sq_abs y])

theorem inverseScale_bound {ε t : ℝ} (he : 0 < ε) (ht : t ≤ 1 - ε) :
    |inverseScale t| ≤ (√ε)⁻¹ := by
  unfold inverseScale
  rw [abs_of_nonneg (by positivity)]
  exact inv_anti₀ (Real.sqrt_pos.mpr he) (Real.sqrt_le_sqrt (by linarith))

variable {b : ℝ} {f g : ℝ → ℝ → ℝ}

theorem GaussianTerm.weighted_bound (hf : GaussianTerm b f) {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, ∀ t x : ℝ, t ≤ 1 - ε → |argument b t x| ^ k * |f t x| ≤ C := by
  induction hf generalizing k with
  | density => exact ⟨_, fun _ _ _ => stdPDF_moment_bound k _⟩
  | scale r _ ih =>
    obtain ⟨C,hC⟩ := ih k
    refine ⟨|r| * C, fun t x ht => ?_⟩
    rw [abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC t x ht) (abs_nonneg _)
  | shift _ ih =>
    obtain ⟨C,hC⟩ := ih (k+1)
    refine ⟨C, fun t x ht => ?_⟩
    rw [abs_mul, ← mul_assoc, ← pow_succ]
    exact hC t x ht
  | inv _ ih =>
    obtain ⟨C,hC⟩ := ih k
    refine ⟨(√ε)⁻¹ * C, fun t x ht => ?_⟩
    rw [abs_mul, mul_left_comm]
    exact mul_le_mul (inverseScale_bound he ht) (hC t x ht) (by positivity) (by positivity)
  | add _ _ ih ig =>
    obtain ⟨C,hC⟩ := ih k
    obtain ⟨D,hD⟩ := ig k
    refine ⟨C+D, fun t x ht => ?_⟩
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (hC t x ht) (hD t x ht)

end CovarianceLoss.GaussianInterval.Clipped
