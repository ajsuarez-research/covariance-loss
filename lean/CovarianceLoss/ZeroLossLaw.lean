import CovarianceLoss.IntegrableContinuation

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

omit [SecondCountableTopology H] in
theorem law_condExp_of_second {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {V : Ω → H} (hm : m ≤ m₀) (hV : MemLp V 2 μ)
    (c : H) (h : (∫ x, ‖x - c‖ ^ 2 ∂μ.map μ[V | m]) = ∫ ω, ‖V ω - c‖ ^ 2 ∂μ) :
    μ.map μ[V | m] = μ.map V := by
  have hU : MemLp μ[V | m] 2 μ := hV.condExp (by norm_num)
  rw [integral_map hU.aestronglyMeasurable.aemeasurable
    (show Measurable (fun x : H ↦ ‖x - c‖ ^ 2) by fun_prop).aestronglyMeasurable] at h
  have he := squared_error hm hV (U := μ[V | m]) EventuallyEq.rfl (memLp_const c)
    aestronglyMeasurable_const
  rw [h, sub_self] at he
  have hz := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _)
    (hV.sub hU).norm.integrable_sq).mp he
  apply Measure.map_congr
  filter_upwards [hz] with ω hω
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))).symm

theorem terminalFeature_eq_stick_of_second (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
    (hv : (∫ z, ‖z - ∫ y, Φ y ∂R.opinion n x‖ ^ 2
        ∂(continuation (R.future n) x).map (R.terminalFeature Φ n x)) =
      featureVariance (R.opinion n x) Φ / (a + n + 1)) :
    (continuation (R.future n) x).map (R.terminalFeature Φ n x) =
      (stickLaw (a + n) (by positivity) (R.opinion n x)).map
        (fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E)) := by
  let μ := R.jointLaw ha n x
  let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
  let M := initialMeasure (Fin n → E) E
  let V := fun ω ↦ ∫ y, Φ y ∂M ω
  let U := μ[V | ⨆ k, ℱ k]
  let c := ∫ y, Φ y ∂R.opinion n x
  have hb := R.jointLaw_initial_beta ha n x
  have hiM : MemLp Φ 2 (M ∘ₘ μ) := by
    rw [mixture_of_rectangles (by positivity) (rectangles_of_beta (by positivity) hb)]
    exact hi
  have hV : MemLp V 2 μ := memLp_feature_mean hiM
  have h₁ : (continuation (R.future n) x).map (R.terminalFeature Φ n x) = μ.map U :=
    by simpa only [Function.id_comp] using R.terminalFeature_map ha n x hΦ hi (F := id) measurable_id
  have h₂ : (stickLaw (a + n) (by positivity) (R.opinion n x)).map
      (fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E)) = μ.map V :=
    by simpa only [Function.id_comp] using R.initialFeature_map ha n x hΦ (F := id) measurable_id
  have h₃ : (∫ ω, ‖V ω - c‖ ^ 2 ∂μ) = featureVariance (R.opinion n x) Φ / (a + n + 1) :=
    variance_of_beta (by positivity) hb hΦ hi
  have hv' : (∫ z, ‖z - c‖ ^ 2 ∂μ.map U) = featureVariance (R.opinion n x) Φ / (a + n + 1) := by
    rw [← h₁]
    exact hv
  exact h₁.trans ((law_condExp_of_second (iSup_le ℱ.le) hV c (hv'.trans h₃.symm)).trans h₂.symm)

theorem terminalLaw_eq_terminalFeature (ha : 0 < a) {f : E → ℝ} {B : ℝ}
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (n : ℕ) (x : Fin n → E) :
    R.terminalLaw f n x =
      (continuation (R.future n) x).map (R.terminalFeature f n x) := by
  rw [R.terminalLaw_apply hf]
  apply Measure.map_congr
  have h₁ := (R.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hf hB x
  have h₂ := R.tendsto_terminalFeature ha n x hf.stronglyMeasurable (integrable_of_abs_le hf hB)
  filter_upwards [h₁, h₂] with y hy hy'
  exact tendsto_nhds_unique hy hy'

end CovarianceLoss.GaussianInterval.HarmonicRule
