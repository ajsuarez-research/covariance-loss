import CovarianceLoss.CompletionError
import CovarianceLoss.FeatureLaws

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

noncomputable def prefixLoss (Φ : E → H) (n : ℕ) (x : Fin n → E) (k : ℕ) : ℝ :=
  let P := fun i ↦ (continuation (R.future n) x).map (withStart x i)
  n * ∑ i ∈ Finset.range k, (∫ z, R.stepDeficit Φ n i z ∂P i) /
    ((a + n + i + 1) * (a + n + i + 2))

noncomputable def scaledCompletionLaw (ha : 0 < a) (Φ : E → H) (n : ℕ) (x : Fin n → E) (k : ℕ) :
    ProbabilityMeasure H :=
  let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
  let P := (continuation (R.future n) x).map (withStart x k)
  ((R.latentKernel ha n k ∘ₘ P).map
    (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))).toProbabilityMeasure

omit [CompleteSpace H] [SecondCountableTopology H] in
theorem scaledCompletionLaw_map (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
    let Y := fun ω ↦ ∫ y, Φ y ∂latentMeasure n k ω
    (R.scaledCompletionLaw ha Φ n x k : Measure H) = μ.map (F ∘ Y) := by
  intro μ F Y
  have hF : Measurable F := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have hm : Measurable (fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E)) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  unfold scaledCompletionLaw
  rw [Measure.coe_toProbabilityMeasure, R.jointLaw_latent_law ha,
    Measure.map_map (hF.comp hm) (measurable_latent k)]
  rfl

theorem jointLaw_scaled_completion (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
    let Z := fun i ω ↦ F (∫ y, Φ y ∂latentMeasure n i ω)
    let v := n / (a + n + 1) * featureVariance (R.opinion n x) Φ
    let r := R.prefixLoss Φ n x k
    (∀ i, MemLp (Z i) 2 μ) ∧ (∫ ω, ‖Z 0 ω‖ ^ 2 ∂μ) = v ∧
      (∫ ω, ‖Z k ω‖ ^ 2 ∂μ) = v - r ∧ (∫ ω, ‖Z k ω - Z 0 ω‖ ^ 2 ∂μ) = r := by
  intro μ F Z v r
  let c := ∫ z, Φ z ∂R.opinion n x
  let Y := fun i ω ↦ ∫ y, Φ y ∂latentMeasure n i ω
  have hY (i) : MemLp (Y i) 2 μ := (R.jointLaw_completion_moments ha n x hi i).1
  have h₀ : (∫ ω, ‖Z 0 ω‖ ^ 2 ∂μ) = v := (R.jointLaw_hilbert ha n x hΦ hi).2.2.2.1
  have he : (∫ ω, ‖Z k ω - Z 0 ω‖ ^ 2 ∂μ) = r :=
    (rescale_cost (μ := μ) (Y k) (Y 0) c n).trans
      (congrArg ((n : ℝ) * ·) (R.jointLaw_completion_error ha n x hΦ hi k))
  refine ⟨fun i ↦ ((hY i).sub (memLp_const c)).const_smul (Real.sqrt n), h₀, ?_, he⟩
  have hp := R.jointLaw_completion_projection ha n x hΦ (hi.integrable (by norm_num)) k
  rw [← h₀, ← he]
  exact (congrArg ((∫ ω, ‖Z 0 ω‖ ^ 2 ∂μ) - ·)
    (scaled_cost (completionSpace_le n k) (hY 0) hp c n)).trans (sub_sub_cancel _ _) |>.symm

theorem completion_transport (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let C := quadraticTransportSq (R.scaledCompletionLaw ha Φ n x k : Measure H)
      (R.scaledStickLaw ha Φ n x : Measure H)
    let W := Real.sqrt C.toReal
    let σ := Real.sqrt (n / (a + n + 1) * featureVariance (R.opinion n x) Φ)
    C ≠ ∞ ∧ W ^ 2 ≤ R.prefixLoss Φ n x k ∧
      R.prefixLoss Φ n x k ≤ 2 * σ * W - W ^ 2 := by
  intro C W σ
  let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
  have hF : Measurable F := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  obtain ⟨hZ, hv, hu, he⟩ := R.jointLaw_scaled_completion ha n x hΦ hi k
  have h₀ : (R.scaledStickLaw ha Φ n x : Measure H) =
      (R.jointLaw ha n x).map (F ∘ fun ω ↦ ∫ y, Φ y ∂latentMeasure n 0 ω) :=
    R.initialFeature_map ha n x hΦ hF
  unfold W C
  rw [R.scaledCompletionLaw_map ha n x hΦ k, h₀]
  obtain ⟨hfinite, _, hb⟩ := quadraticTransportSq_bounds (hZ k) (hZ 0)
  refine ⟨hfinite, ?_, transport_loss_le (hZ k) (hZ 0) hu hv he⟩
  rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  exact hb.trans_eq he

end CovarianceLoss.GaussianInterval.HarmonicRule
