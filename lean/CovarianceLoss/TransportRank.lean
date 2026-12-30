import CovarianceLoss.FeatureCovariance

open MeasureTheory Filter Topology Module
open CovarianceLoss.HilbertCoupling
open scoped RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rank_two_of_symmetric_split {T A D : H →L[ℝ] H} {c : ℝ}
    (hs : c • T = A + D)
    (hA : ∀ x y, ⟪A x, y⟫ = ⟪A y, x⟫) (hD : ∀ x y, ⟪D x, y⟫ = ⟪D y, x⟫)
    (had : A ∘L D = 0) (ha : A ≠ 0) (hd : D ≠ 0) :
    2 ≤ Module.rank ℝ (LinearMap.range T.toLinearMap) := by
  obtain ⟨u, hu⟩ : ∃ u, A u ≠ 0 := by
    by_contra! h
    exact ha (ContinuousLinearMap.ext h)
  obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  have h0 (x : H) : A (D x) = 0 := DFunLike.congr_fun had x
  have h1 (x : H) : c • T x = A x + D x := DFunLike.congr_fun hs x
  have h2 : A (c • T u) ≠ 0 := by
    rw [h1, map_add, h0, add_zero]
    intro h
    exact hu (inner_self_eq_zero.mp ((hA u (A u)).trans (by rw [h, inner_zero_left])))
  have h3 : c • T (D v) ≠ 0 := by
    rw [h1, h0, zero_add]
    intro h
    exact hv (inner_self_eq_zero.mp ((hD v (D v)).trans (by rw [h, inner_zero_left])))
  have h4 : A (c • T (D v)) = 0 := by rw [h1, h0, zero_add, h0]
  let K := LinearMap.range T.toLinearMap
  let x : K := ⟨c • T u, c • u, map_smul T c u⟩
  let y : K := ⟨c • T (D v), c • D v, map_smul T c (D v)⟩
  have hi : LinearIndependent ℝ ![x, y] := by
    refine LinearIndependent.pair_iff.mpr fun s t h => ?_
    have he : s • (c • T u) + t • (c • T (D v)) = 0 := congrArg Subtype.val h
    have hs' : s = 0 := by
      have h5 := congrArg A he
      rw [map_add, map_smul A s, map_smul A t, h4, smul_zero, add_zero, map_zero] at h5
      exact (smul_eq_zero.mp h5).resolve_right h2
    rw [hs', zero_smul, zero_add] at he
    exact ⟨hs', (smul_eq_zero.mp he).resolve_right h3⟩
  simpa using hi.cardinal_lift_le_rank

end CovarianceLoss.TransportRegion
