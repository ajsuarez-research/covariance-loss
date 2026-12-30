import CovarianceLoss.HarmonicDegenerate
import CovarianceLoss.GaussianInterval.PolyaExit
import CovarianceLoss.TransportRegion.PrintedFamily


















open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}



theorem identity_slice (ha : 0 < a) (x : Fin n → E)
    (hid : ∀ k (y : ℕ → E), (R.futureSmoothing n k).sectR (withStart x k y) = Kernel.id)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure E ↦ ∫ e, Φ e ∂(p : Measure E))
    R.featureLoss Φ n x = 0 ∧ quadraticTransportSq L L' = 0 := by
  intro q F L L'
  have hD (k : ℕ) (y : ℕ → E) : R.stepDeficit Φ n k (withStart x k y) = 0 := by
    apply R.stepDeficit_eq_zero_of_dirac Φ n k (withStart x k y)
    intro e
    rw [hid k y, Kernel.id_apply]
  have hΩ : R.featureLoss Φ n x = 0 := by
    unfold HarmonicRule.featureLoss pathLoss
    simp only [hD, integral_zero, zero_div, tsum_zero, mul_zero]
  obtain ⟨hfin, hlo, -⟩ := R.observed_transport ha n x hΦ hi
  rw [hΩ, Real.sq_sqrt ENNReal.toReal_nonneg] at hlo
  refine ⟨hΩ, ?_⟩
  rcases (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hlo ENNReal.toReal_nonneg) with h | h
  · exact h
  · exact absurd h hfin

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem future_eq_of_freeze (ha : 0 < a) (x : Fin n → E)
    (hfr : ∀ k (y : ℕ → E), (R.futureSmoothing n k).sectR (withStart x k y) =
      Kernel.const E (R.future n k (withStart x k y))) (y : ℕ → E) :
    ∀ k, R.future n k (withStart x k y) = R.opinion n x := by
  exact R.future_eq_of_freeze_path ha.le n x y (fun k ↦ by
    rw [← Kernel.sectR_apply, hfr k y, Kernel.const_apply])




theorem freeze_slice (ha : 0 < a) (x : Fin n → E)
    (hfr : ∀ k (y : ℕ → E), (R.futureSmoothing n k).sectR (withStart x k y) =
      Kernel.const E (R.future n k (withStart x k y)))
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure E ↦ ∫ e, Φ e ∂(p : Measure E))
    R.featureLoss Φ n x = n / (a + n + 1) * featureVariance q Φ ∧
      quadraticTransportSq L L' = ENNReal.ofReal (n / (a + n + 1) * featureVariance q Φ) := by
  intro q F L L'
  have hτ (y : ℕ → E) : R.terminalFeature Φ n x y = ∫ e, Φ e ∂R.opinion n x := by
    unfold HarmonicRule.terminalFeature
    simp_rw [future_eq_of_freeze ha x hfr y]
    exact tendsto_const_nhds.limUnder_eq
  have hF : Measurable F := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have hm := (R.stronglyMeasurable_terminalFeature hΦ n x).measurable
  have hc : Continuous fun u : H ↦ ‖u‖ ^ 2 := continuous_norm.pow 2
  obtain ⟨h₁, -⟩ := R.scaledFeature_second ha n x hΦ hi
  have e₁ : (∫ z, ‖z‖ ^ 2 ∂(R.scaledFeatureLaw Φ n x : Measure H)) =
      ∫ y, ‖F (R.terminalFeature Φ n x y)‖ ^ 2 ∂continuation (R.future n) x :=
    integral_map (hF.comp hm).aemeasurable hc.aestronglyMeasurable
  have hΩ : R.featureLoss Φ n x = n / (a + n + 1) * featureVariance q Φ := by
    rw [e₁] at h₁
    simp only [hτ, F, q, sub_self, smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero] at h₁
    linarith
  obtain ⟨hfin, hlo, hhi⟩ := R.observed_transport ha n x hΦ hi
  have hv : 0 ≤ n / (a + n + 1) * featureVariance q Φ := by
    rw [← hΩ]
    exact (sq_nonneg _).trans hlo
  rw [hΩ] at hlo hhi
  refine ⟨hΩ, ?_⟩
  have hσ := Real.sq_sqrt hv
  have hW : Real.sqrt (quadraticTransportSq L L').toReal =
      Real.sqrt (n / (a + n + 1) * featureVariance q Φ) := by
    have h : (Real.sqrt (n / (a + n + 1) * featureVariance q Φ) -
        Real.sqrt (quadraticTransportSq L L').toReal) ^ 2 ≤ 0 := by nlinarith
    nlinarith [sq_nonneg (Real.sqrt (n / (a + n + 1) * featureVariance q Φ) -
      Real.sqrt (quadraticTransportSq L L').toReal)]
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  rw [← Real.sq_sqrt (ENNReal.toReal_nonneg (a := quadraticTransportSq L L')), hW, hσ]

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem isCellKernel_const (Q₀ : Measure E) [IsProbabilityMeasure Q₀] :
    IsCellKernel Q₀ (Kernel.const E Q₀) where
  invariant := by rw [Measure.const_comp, measure_univ, one_smul]
  carried _ := Eventually.of_forall fun _ ↦ rfl



theorem identity_slice_attained (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a)
    (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 Q₀) :
    let R := delayedCell ha (isCellKernel_id Q₀) n
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure E ↦ ∫ e, Φ e ∂(p : Measure E))
    q = Q₀ ∧ R.featureLoss Φ n x = 0 ∧ quadraticTransportSq L L' = 0 := by
  intro R q F L L'
  have hq : R.opinion n x = Q₀ := delayedCell_opinion ha (isCellKernel_id Q₀) n x
  exact ⟨hq, identity_slice ha x
    (fun k y ↦ delayedCell_futureSmoothing ha (isCellKernel_id Q₀) n k _) hΦ (by rwa [hq])⟩



theorem freeze_slice_attained (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a)
    (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 Q₀) :
    let R := delayedCell ha (isCellKernel_const Q₀) n
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure E ↦ ∫ e, Φ e ∂(p : Measure E))
    q = Q₀ ∧ R.featureLoss Φ n x = n / (a + n + 1) * featureVariance q Φ ∧
      quadraticTransportSq L L' = ENNReal.ofReal (n / (a + n + 1) * featureVariance q Φ) := by
  intro R q F L L'
  have hq : R.opinion n x = Q₀ := delayedCell_opinion ha (isCellKernel_const Q₀) n x
  have hK : ContinuesWith R n (Kernel.const E Q₀) :=
    delayedCell_futureSmoothing ha (isCellKernel_const Q₀) n
  have hfut (y : ℕ → E) (k : ℕ) : R.future n k (withStart x k y) = Q₀ := by
    induction k with
    | zero =>
      have h : withStart x 0 y = start x := Prod.ext rfl (funext fun i ↦ i.elim0)
      rw [h, R.future_zero, hq]
    | succ k ih =>
      obtain ⟨h0, h1⟩ := gain_mem (a := a + n) (by positivity) k
      have hs : R.futureSmoothing n k (withStart x k y, y k) = Q₀ := by
        rw [← Kernel.sectR_apply, hK k _, Kernel.const_apply]
      rw [withStart_succ, (R.harmonicSteps n).update, hs, ih,
        HarmonicRule.ofReal_smul_add_ofReal_smul h0 h1]
  exact ⟨hq, freeze_slice ha x (fun k y ↦ by rw [hK k _, hfut y k]) hΦ (by rwa [hq])⟩

end CovarianceLoss.TransportRegion
