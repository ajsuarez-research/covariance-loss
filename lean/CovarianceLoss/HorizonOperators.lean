import CovarianceLoss.CovarianceTail

open MeasureTheory
open scoped RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : ℕ → H →L[ℝ] H} {s v : ℝ}

theorem prefix_deficit_bounds (hs : 0 < s) (hp : ∀ i, (A i).IsPositive)
    (ht : ∀ i, TraceNormLE (A i) v) (k : ℕ) :
    let F := ∑ i ∈ Finset.range k, ((s + i + 1) * (s + i + 2))⁻¹ • A i
    F.IsPositive ∧ TraceNormLE F (v / (s + 1) - v / (s + k + 1)) ∧
    ∀ x y, ⟪F x, y⟫ = ∑ i ∈ Finset.range k, ⟪A i x, y⟫ / ((s + i + 1) * (s + i + 2)) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero, sub_self]
    refine ⟨ContinuousLinearMap.isPositive_zero, ?_, by simp⟩
    intro d u w _ _
    simp
  | succ k ih =>
    obtain ⟨hpos, hnorm, he⟩ := ih
    have hw : 0 ≤ ((s + k + 1) * (s + k + 2))⁻¹ := by positivity
    simp only [Finset.sum_range_succ, Nat.cast_succ]
    refine ⟨hpos.add ((hp k).smul_of_nonneg hw), ?_, fun x y ↦ ?_⟩
    · convert hnorm.add ((ht k).smul hw) using 1
      rw [← add_assoc s (k : ℝ), show s + k + 1 + 1 = s + k + 2 by ring]
      field_simp
      ring
    · change ⟪(∑ i ∈ Finset.range k, ((s + i + 1) * (s + i + 2))⁻¹ • A i) x +
        ((s + k + 1) * (s + k + 2))⁻¹ • A k x, y⟫ = _
      rw [inner_add_left, he, real_inner_smul_left, div_eq_inv_mul]

theorem finite_covariance_factors {C G F : H →L[ℝ] H}
    (hC : C.IsPositive) (hG : G.IsPositive) (hF : F.IsPositive)
    {a : ℝ} (ha : 0 < a) (n k : ℕ) (hk : 0 < k)
    (h : ∀ u, (a + n + k) / (a + n + k + 1) * ⟪G u, u⟫ =
      ⟪C u, u⟫ / (a + n + 1) - ⟪C u, u⟫ / (a + n + k + 1) - ⟪F u, u⟫) :
    let T := (a + n + 1)⁻¹ • C - ((a + n + k + 1) / k) • F
    ((a + n + k) / k) • G = T ∧
      (((n + k : ℕ) : ℝ) / k) • G = (((n + k : ℕ) : ℝ) / (a + n + k)) • T := by
  intro T
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he (u : H) : ((a + n + k) / k) * ⟪G u, u⟫ =
      (a + n + 1)⁻¹ * ⟪C u, u⟫ - ((a + n + k + 1) / k) * ⟪F u, u⟫ := by
    linear_combination (norm := (field_simp; ring)) ((a + n + k + 1) / k) * h u
  have h₁ : ((a + n + k) / k) • G = T := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro w
    change ⟪((a + n + k) / k) • G u, w⟫ =
      ⟪(a + n + 1)⁻¹ • C u - ((a + n + k + 1) / k) • F u, w⟫
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_polarize _ hG, real_polarize _ hC, real_polarize _ hF]
    linear_combination (he (u + w) - he u - he w) / 2
  refine ⟨h₁, ?_⟩
  rw [← h₁, smul_smul, ← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]

end CovarianceLoss.HilbertCoupling
