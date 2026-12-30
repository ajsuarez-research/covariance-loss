import CovarianceLoss.TransportRank
import CovarianceLoss.TransportRegion.SquareIntegrableNecessity
















open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

include ha in





theorem rank_of_interior_lower_edge_of_memLp (n : ℕ) (hn : 1 ≤ n) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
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
  have hne : σ ≠ 0 := fun h ↦ hz.1.ne' (by rw [h, sq, zero_mul, div_zero])
  have hp : 0 < n / (a + n + 1) * featureVariance (R.opinion n x) Φ :=
    Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne))
  have hσ : σ ^ 2 = n / (a + n + 1) * featureVariance (R.opinion n x) Φ := Real.sq_sqrt hp.le
  have hσp : 0 < σ ^ 2 := hσ ▸ hp
  have h₀ : 0 < R.featureLoss Φ n x := (div_pos_iff_of_pos_right hσp).mp hz.1
  have h₁ : R.featureLoss Φ n x < n / (a + n + 1) * featureVariance (R.opinion n x) Φ :=
    hσ ▸ (div_lt_one hσp).mp hz.2
  let T := featureCovariance (R.opinion n x) Φ
  let A := featureCovariance (continuation (R.future n) x) (R.terminalFeature Φ n x)
  let c : ℝ := (a + n + 1)⁻¹
  have hA : ∀ u v, ⟪A u, v⟫ = ⟪A v, u⟫ := featureCovariance_symm _ _
  have hD : ∀ u v, ⟪(c • T - A) u, v⟫ = ⟪(c • T - A) v, u⟫ := by
    intro u v
    change ⟪c • T u - A u, v⟫ = ⟪c • T v - A v, u⟫
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hA u v,
      show ⟪T u, v⟫ = ⟪T v, u⟫ from featureCovariance_symm _ _ _ _]
  have hr := rank_two_of_symmetric_split (show c • T = A + (c • T - A) by abel) hA hD
    (comp_residual_eq_zero_of_equality_of_memLp R ha n hn x hΦ hi hW)
    (fun h ↦ h₁.ne (featureLoss_eq_of_terminal_eq_zero R ha n x hΦ hi h))
    (fun h ↦ h₀.ne' (featureLoss_eq_zero_of_residual_eq_zero R ha n x hΦ hi h))
  exact ⟨hr, hr.trans (Submodule.rank_le _)⟩

end CovarianceLoss.TransportRegion
