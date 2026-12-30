import CovarianceLoss.TransportRegion.DirichletMeanSupport
import CovarianceLoss.TransportRegion.KernelSupport
import CovarianceLoss.HorizonRescaling
import Probability.Minorization




















open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

universe u

section Minorization

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)

theorem smul_opinion_le_future (ha : 0 < a) (n k : ℕ) :
    ∀ z : History (Fin n → E) E k,
      ENNReal.ofReal ((a + n) / (a + n + k)) • R.opinion n z.1 ≤ R.future n k z := by
  intro z
  obtain ⟨e⟩ := nonempty_of_isProbabilityMeasure (R.opinion n z.1)
  let y : ℕ → E := fun i ↦ if hi : i < k then z.2 ⟨i, hi⟩ else e
  have hz : withStart z.1 k y = z := by
    refine Prod.ext rfl (funext fun i ↦ ?_)
    simp [withStart, y]
  have h := R.finite_update_sum ha n k z.1 y
  rw [hz] at h
  apply Agreement.Probability.smul_div_le_of_smul_le (by positivity)
  rw [h]
  exact Measure.le_add_right le_rfl

 
theorem smul_future_le (ha : 0 < a) (n k : ℕ) (ω : CoupledPath (Fin n → E) E) :
    ENNReal.ofReal ((a + n) / (a + n + k)) • R.future n 0 (history 0 ω) ≤
      R.future n k (history k ω) := by
  have hz : history 0 ω = start (history k ω).1 :=
    Prod.ext rfl (funext fun i ↦ i.elim0)
  rw [hz, R.future_zero]
  exact smul_opinion_le_future R ha n k (history k ω)

end Minorization

section Null

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a)

attribute [local instance] probabilityMeasure_standardBorel law_nonempty



theorem ae_future_null (n : ℕ) (x : Fin n → E) (k : ℕ) {B : Set E} (hB : MeasurableSet B)
    (h : R.opinion n x B = 0) :
    ∀ᵐ ω ∂R.jointLaw ha n x, R.future n k (history k ω) B = 0 := by
  have hc : (fun ω ↦ (forecasts n (R.future n) (n + k) ω B).toReal) =ᵐ[R.jointLaw ha n x]
      (R.jointLaw ha n x)[fun ω ↦ (initialMeasure (Fin n → E) E ω B).toReal |
        observed (Fin n → E) E (ProbabilityMeasure E) k] :=
    (path_coupling (R.coupledStep_fst ha n) (R.coupledStep_snd ha n)
      (R.coupledStep_mean ha n) n x (R.latentKernel_mean ha n)).2.2.2.2.2.2 k B hB
  have hM : (fun ω ↦ (initialMeasure (Fin n → E) E ω B).toReal) =ᵐ[R.jointLaw ha n x] 0 := by
    filter_upwards [ae_measure_eq_zero_iff (R.jointLaw_initial_beta ha n x) hB] with ω hω
    change (initialMeasure (Fin n → E) E ω B).toReal = 0
    rw [hω.2 h, ENNReal.toReal_zero]
  have h0 : ∫ ω, (forecasts n (R.future n) (n + k) ω B).toReal ∂R.jointLaw ha n x = 0 := by
    rw [integral_congr_ae hc,
      integral_condExp ((observed (Fin n → E) E (ProbabilityMeasure E)).le k),
      integral_congr_ae hM]
    exact integral_zero _ _
  have hint : Integrable (fun ω ↦ (forecasts n (R.future n) (n + k) ω B).toReal)
      (R.jointLaw ha n x) :=
    integrable_toReal ((forecasts n (R.future n) (n + k)).measurable_coe hB)
      fun ω ↦ MeasureTheory.prob_le_one
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ ENNReal.toReal_nonneg) hint).1 h0]
    with ω hω
  have h1 : (forecasts n (R.future n) (n + k) ω B).toReal = 0 := hω
  rw [forecasts_apply] at h1
  exact ((ENNReal.toReal_eq_zero_iff _).1 h1).resolve_right (measure_ne_top _ _)



theorem ae_futureSmoothing_null (n : ℕ) (x : Fin n → E) (k : ℕ) {B : Set E}
    (hB : MeasurableSet B) (h : R.opinion n x B = 0) :
    ∀ᵐ ω ∂R.jointLaw ha n x, R.futureSmoothing n k (history k ω, draw k ω) B = 0 := by
  have hobs : HasCondDistrib (draw k) (history k) (R.future n k) (R.jointLaw ha n x) :=
    path_observation (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
  have hf : Measurable fun p : History (Fin n → E) E k × E ↦ R.futureSmoothing n k p B :=
    (R.futureSmoothing n k).measurable_coe hB
  have h0 : ∫⁻ ω, R.futureSmoothing n k (history k ω, draw k ω) B ∂R.jointLaw ha n x = 0 := by
    rw [test_conditional hobs hf]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_future_null R ha n x k hB h] with ω hω
    have hb : ((R.futureSmoothing n k).sectR (history k ω) ∘ₘ R.future n k (history k ω)) B =
        ∫⁻ y, R.futureSmoothing n k (history k ω, y) B ∂R.future n k (history k ω) := by
      rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
      simp only [Kernel.sectR_apply]
    rw [← hb, (R.harmonicSteps n).invariant k (history k ω)]
    exact hω
  exact (lintegral_eq_zero_iff
    (hf.comp ((measurable_history k).prodMk (measurable_draw k)))).1 h0

end Null

section Support

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [TopologicalSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [OpensMeasurableSpace H]



theorem ae_support_future (n : ℕ) (x : Fin n → E) {Φ : E → H} (hΦ : Measurable Φ) (k : ℕ) :
    ∀ᵐ ω ∂R.jointLaw ha n x,
      ((R.future n k (history k ω)).map Φ).support = ((R.opinion n x).map Φ).support := by
  have hSc : MeasurableSet ((R.opinion n x).map Φ).supportᶜ :=
    Measure.isClosed_support.measurableSet.compl
  have h0 : R.opinion n x (Φ ⁻¹' ((R.opinion n x).map Φ).supportᶜ) = 0 := by
    rw [← Measure.map_apply hΦ hSc]
    exact Measure.measure_compl_support
  have hst : ∀ᵐ ω ∂R.jointLaw ha n x, history 0 ω = start x :=
    fixed_start (R.coupledStep ha n) (R.latentKernel ha n 0) x
  filter_upwards [ae_future_null R ha n x k (hΦ hSc) h0, hst] with ω hω h1
  have hmin := smul_future_le R ha n k ω
  rw [h1, R.future_zero] at hmin
  have hpos : ENNReal.ofReal ((a + n) / (a + n + k)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  refine support_eq_of_smul_le hpos ?_ ?_
  · rw [← Measure.map_smul _ hΦ.aemeasurable]
    exact Measure.map_mono hmin hΦ
  · rw [Measure.map_apply hΦ hSc]
    exact hω




theorem ae_support_futureSmoothing_subset (n : ℕ) (x : Fin n → E) {Φ : E → H}
    (hΦ : Measurable Φ) (k : ℕ) :
    ∀ᵐ ω ∂R.jointLaw ha n x,
      ((R.futureSmoothing n k (history k ω, draw k ω)).map Φ).support ⊆
        ((R.opinion n x).map Φ).support := by
  have hSc : MeasurableSet ((R.opinion n x).map Φ).supportᶜ :=
    Measure.isClosed_support.measurableSet.compl
  have h0 : R.opinion n x (Φ ⁻¹' ((R.opinion n x).map Φ).supportᶜ) = 0 := by
    rw [← Measure.map_apply hΦ hSc]
    exact Measure.measure_compl_support
  filter_upwards [ae_futureSmoothing_null R ha n x k (hΦ hSc) h0] with ω hω
  refine Measure.support_subset_of_isClosed Measure.isClosed_support ?_
  rw [mem_ae_iff, Measure.map_apply hΦ hSc]
  exact hω

end Support

section LatentMean

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H} {B : ℝ}




theorem ae_support_latentMean (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ B) (k : ℕ) :
    ∀ᵐ ω ∂R.jointLaw ha n x,
      ((R.latentKernel ha n k (history k ω)).map
        fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E)).support =
          closure (convexHull ℝ ((R.opinion n x).map Φ).support) := by
  filter_upwards [ae_support_future R ha n x hΦ.measurable k] with ω hω
  have hl : R.latentKernel ha n k (history k ω) =
      stickLaw (a + n + k) (by positivity) (R.future n k (history k ω)) := rfl
  rw [hl, ← hω]
  exact support_featureMean_stickLaw _ hΦ hb

end LatentMean

end CovarianceLoss.TransportRegion
