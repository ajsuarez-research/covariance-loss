import CovarianceLoss.GaussianInterval.PooledCriterion
import CovarianceLoss.PrintedSteps.MidpointEveryTime














namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.TransportRegion CovarianceLoss.PrintedSteps
open scoped ENNReal

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H}

omit [StandardBorelSpace E] [Nonempty E] in
theorem historyLaw_zero (n : ℕ) (x : Fin n → E) : historyLaw R n 0 x = Measure.dirac x := by
  have h1 : (joinedHistory x 0 : (ℕ → E) → Fin (n + 0) → E) = fun _ => x :=
    funext fun y => (congrArg (Fin.append x) (funext fun i => i.elim0)).trans
      ((Fin.append_elim0 x).trans rfl)
  rw [historyLaw, h1, Measure.map_const, measure_univ, one_smul]

 
theorem pooled_minimax_same_time (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    ⨆ R' ∈ continuationRules R (n + 0),
        quadraticTransportSq (midpointKernel R ha (n + 0) Φ ∘ₘ historyLaw R n 0 x)
          ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) =
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + 0) z) Φ ∂(historyLaw R n 0 x)) /
        (4 * (a + (n + 0 : ℕ) + 1))) ∧
    ⨅ (ν : Measure H) (_ : IsProbabilityMeasure ν), ⨆ R' ∈ continuationRules R (n + 0),
        quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) =
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + 0) z) Φ ∂(historyLaw R n 0 x)) /
        (4 * (a + (n + 0 : ℕ) + 1))) ∧
    ∀ ν : Measure H, IsProbabilityMeasure ν →
      ⨆ R' ∈ continuationRules R (n + 0),
          quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) ≤
        ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + 0) z) Φ ∂(historyLaw R n 0 x)) /
          (4 * (a + (n + 0 : ℕ) + 1))) →
      ν = midpointKernel R ha (n + 0) Φ ∘ₘ historyLaw R n 0 x := by
  have hs : (0 : ℝ) < a + n := by positivity
  have hP := isProbabilityMeasure_midpointLaw hs (R.opinion n x) hΦ
  have h1 : midpointKernel R ha (n + 0) Φ ∘ₘ historyLaw R n 0 x =
      midpointLaw (a + n) hs (R.opinion n x) Φ := by
    rw [historyLaw_zero, Measure.dirac_bind (Kernel.measurable _)]
    exact midpointKernel_apply R ha n hΦ x
  have h2 : ∫ z, featureVariance (R.opinion (n + 0) z) Φ ∂(historyLaw R n 0 x) =
      featureVariance (R.opinion n x) Φ := by
    rw [historyLaw_zero]
    exact integral_dirac _ _
  have h3 (ν : Measure H) : ⨆ R' ∈ continuationRules R (n + 0),
      quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) =
        ⨆ L ∈ continuationLaws R Φ n x, quadraticTransportSq ν L := by
    refine le_antisymm (iSup₂_le fun R' h => le_iSup₂_of_le _ ⟨R', h.1, h.2, rfl⟩ le_rfl)
      (iSup₂_le ?_)
    rintro L ⟨R', h4, h5, rfl⟩
    exact le_iSup₂_of_le (f := fun R' (_ : R' ∈ continuationRules R (n + 0)) =>
      quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)))
        R' ⟨h4, h5⟩ le_rfl
  have h4 (ν : Measure H) [IsProbabilityMeasure ν] := iSup_transport_eq_iff_all R x ha hΦ hi ν
  simp only [h1, h2, h3]
  have h5 := (h4 (midpointLaw (a + n) hs (R.opinion n x) Φ)).2.2 rfl
  exact ⟨h5, le_antisymm ((iInf₂_le _ hP).trans h5.le) (le_iInf₂ fun ν hν => (h4 ν).1),
    fun ν hν h6 => (h4 ν).2.1 (le_antisymm h6 (h4 ν).1)⟩




theorem pooled_minimax_of_mean_eq_all {n : ℕ} (k : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x))
    (hm : ∀ᵐ z ∂(historyLaw R n k x),
      ∫ y, Φ y ∂(R.opinion (n + k) z) = ∫ y, Φ y ∂(R.opinion n x)) :
    ⨆ R' ∈ continuationRules R (n + k),
        quadraticTransportSq (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x)
          ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) =
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) ∧
    ⨅ (ν : Measure H) (_ : IsProbabilityMeasure ν), ⨆ R' ∈ continuationRules R (n + k),
        quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) =
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) ∧
    ∀ ν : Measure H, IsProbabilityMeasure ν →
      ⨆ R' ∈ continuationRules R (n + k),
          quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) ≤
        ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
          (4 * (a + (n + k : ℕ) + 1))) →
      ν = midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact R.pooled_minimax_same_time ha n x hΦ hi
  · exact R.pooled_minimax_of_mean_eq ha x (Nat.add_pos_right n hk) hΦ hi hm

end CovarianceLoss.GaussianInterval.HarmonicRule
