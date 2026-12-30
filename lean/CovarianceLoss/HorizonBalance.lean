import CovarianceLoss.HorizonVariance
import CovarianceLoss.ObservedCost

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

theorem jointLaw_forecast_mixture (n : ℕ) (x : Fin n → E) (k : ℕ) :
    forecasts n (R.future n) (n + k) ∘ₘ R.jointLaw ha n x = R.opinion n x := by
  let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
  obtain ⟨_, _, _, _, _, _, hset⟩ := path_coupling (R.coupledStep_fst ha n)
    (R.coupledStep_snd ha n) (R.coupledStep_mean ha n) n x (R.latentKernel_mean ha n)
  have he := restricted_mixture_eq (ℱ.le k) (hset k) Set.univ .univ
  have hβ := R.jointLaw_initial_beta ha n x
  have hm := mixture_of_rectangles (by positivity) (rectangles_of_beta (by positivity) hβ)
  rw [Measure.restrict_univ] at he
  exact he.trans hm

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem jointLaw_forecast_memLp (n : ℕ) (x : Fin n → E) (k : ℕ)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    ∀ᵐ ω ∂R.jointLaw ha n x, MemLp Φ 2 (forecasts n (R.future n) (n + k) ω) := by
  have he : MemLp Φ 2 (forecasts n (R.future n) (n + k) ∘ₘ R.jointLaw ha n x) := by
    rwa [R.jointLaw_forecast_mixture]
  filter_upwards [Measure.ae_integrable_of_integrable_comp he.norm.integrable_sq] with ω hω
  exact (memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2 hω

theorem jointLaw_horizon_balance (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let Q := fun i ↦ forecasts n (R.future n) (n + i)
    let X := fun i ω ↦ ∫ z, Φ z ∂Q i ω
    let d := fun i ↦ ∫ ω, kernelLoss (Q i ω) (R.pathSmoothing n (n + i) ω) Φ ∂μ
    let v := featureVariance (R.opinion n x) Φ
    (a + n + k) / (a + n + k + 1) * featureVariance μ (X k) =
      v / (a + n + 1) - v / (a + n + k + 1) -
        ∑ i ∈ Finset.range k, d i / ((a + n + i + 1) * (a + n + i + 2)) := by
  intro μ Q X d v
  let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
  obtain ⟨_, _, h₀, hQ, hY, hlaw, _⟩ := path_coupling (R.coupledStep_fst ha n)
    (R.coupledStep_snd ha n) (R.coupledStep_mean ha n) n x (R.latentKernel_mean ha n)
  have hx := (R.jointLaw_hilbert ha n x hΦ hi).1
  have hm (i) := mixture_featureVariance (R.jointLaw_forecast_mixture ha n x i) hi
  have hiQ := fun i ↦ R.jointLaw_forecast_memLp ha n x i hΦ hi
  refine finite_variance_balance (by positivity : 0 < a + n) v
    (fun i ↦ featureVariance μ (X i)) d ?_ ?_ k
  · rw [featureVariance_eq (hm 0).1, (hm 0).2.2.1]
    apply integral_eq_zero_of_ae
    filter_upwards [h₀] with ω hω
    simp [hω, R.future_zero]
  intro i
  have hu : ∀ᵐ ω ∂μ, (X (i + 1) - X i) ω =
      (a + (n + i : ℕ) + 1)⁻¹ • ((∫ y, Φ y ∂R.pathSmoothing n (n + i) ω
        (sample n (n + i + 1) ω)) - ∫ y, Φ y ∂Q i ω) := by
    filter_upwards [hiQ i, hiQ (i + 1)] with ω h₁ h₂
    have hp : 1 ≤ a + (n + i : ℕ) + 1 := le_add_of_nonneg_left (by positivity)
    exact harmonic_feature_step (by positivity) (inv_le_one_of_one_le₀ hp)
      (R.pathSmoothing_update n i ω) (h₁.integrable (by norm_num))
      (h₂.integrable (by norm_num))
  have hs := conditional_step_variance (ℱ.le i) (R.pathSmoothing n (n + i)) _ (hQ i)
    (R.measurable_pathSmoothing n i) (hY i) (hlaw i)
    (Eventually.of_forall (R.pathSmoothing_invariant n i)) hΦ (hiQ i)
    ((hm (i + 1)).1.sub (hm i).1) hu
  have ht := projected_tower (ℱ.mono (Nat.le_succ i)) (ℱ.le _) (hx i) (hx (i + 1))
  have he := featureVariance_increment (ℱ.le i) (hm (i + 1)).1 ht (hm i).2.1 _
    (by positivity) hs
  rw [(hm i).2.2.2, Nat.cast_add, ← add_assoc a (n : ℝ)] at he
  exact he

end CovarianceLoss.GaussianInterval.HarmonicRule
