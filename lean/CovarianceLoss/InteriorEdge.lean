import CovarianceLoss.TransportRank
import CovarianceLoss.TransportRegion.EqualityCriterion

open MeasureTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

include ha

theorem rank_of_interior_lower_edge (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (hW :
      let q := R.opinion n x
      let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q)
      let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
      let L' := (stickLaw (a + n) (by positivity) q).map
        (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
      let W := Real.sqrt (quadraticTransportSq L L').toReal
      W ^ 2 = R.featureLoss Φ n x) :
    let σ := Real.sqrt (n / (a + n + 1) * featureVariance (R.opinion n x) Φ)
    R.featureLoss Φ n x / σ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 →
      2 ≤ Module.rank ℝ (LinearMap.range (featureCovariance (R.opinion n x) Φ).toLinearMap) ∧
        2 ≤ Module.rank ℝ H := by
  intro σ hz
  let T := featureCovariance (R.opinion n x) Φ
  let A := featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)
  let c := (a + n + 1)⁻¹
  let D := c • T - A
  have had : A ∘L D = 0 := comp_residual_eq_zero_of_equality R ha n hn x hΦ hb hW
  have hi : MemLp Φ 2 (R.opinion n x) := memLp_two_of_norm_le hΦ hb _
  have hd : D ≠ 0 := by
    intro he
    have h0 := featureLoss_eq_zero_of_residual_eq_zero R ha n x hΦ hi he
    exact hz.1.ne' (by rw [h0, zero_div])
  have ha' : A ≠ 0 := by
    intro he
    have h1 := featureLoss_eq_of_terminal_eq_zero R ha n x hΦ hi he
    have hne : σ ≠ 0 := by
      intro h
      exact hz.1.ne' (by rw [h, sq, zero_mul, div_zero])
    have hp := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne))
    have heq : R.featureLoss Φ n x = σ ^ 2 := h1.trans (Real.sq_sqrt hp.le).symm
    exact hz.2.ne (by rw [heq, div_self (pow_ne_zero _ hne)])
  have hA : ∀ x y, ⟪A x, y⟫ = ⟪A y, x⟫ := featureCovariance_symm _ _
  have hD : ∀ x y, ⟪D x, y⟫ = ⟪D y, x⟫ := by
    intro u v
    change ⟪c • T u - A u, v⟫ = ⟪c • T v - A v, u⟫
    simp only [inner_sub_left, real_inner_smul_left]
    rw [hA u v, show ⟪T u, v⟫ = ⟪T v, u⟫ from featureCovariance_symm _ _ _ _]
  have hr := rank_two_of_symmetric_split (show c • T = A + D from
    by
      unfold D
      abel) hA hD had ha' hd
  exact ⟨hr, hr.trans (Submodule.rank_le _)⟩

end CovarianceLoss.TransportRegion
