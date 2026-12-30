import CovarianceLoss.HarmonicCoupling

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.HilbertCoupling

theorem transport_loss_le {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {U V : Ω → H} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) {v r : ℝ}
    (hu : (∫ ω, ‖U ω‖ ^ 2 ∂μ) = v - r) (hv : (∫ ω, ‖V ω‖ ^ 2 ∂μ) = v)
    (hr : (∫ ω, ‖U ω - V ω‖ ^ 2 ∂μ) = r) :
    let W := Real.sqrt (quadraticTransportSq (μ.map U) (μ.map V)).toReal
    r ≤ 2 * Real.sqrt v * W - W ^ 2 := by
  intro W
  obtain ⟨_, hlo, hhi⟩ := quadraticTransportSq_bounds hU hV
  rw [integral_sq_eq hU] at hu
  rw [integral_sq_eq hV] at hv
  rw [hr] at hhi
  have hd := Real.sqrt_le_sqrt hlo
  rw [Real.sqrt_sq_eq_abs] at hd
  let x := (eLpNorm V 2 μ).toReal
  let y := (eLpNorm U 2 μ).toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hw : W ^ 2 ≤ r := by rw [Real.sq_sqrt ENNReal.toReal_nonneg]; exact hhi
  have h₁ : x - W ≤ y := by
    have : x - y ≤ W := (le_abs_self _).trans hd
    linarith
  change x ^ 2 = v at hv
  change y ^ 2 = v - r at hu
  have h₂ : W ≤ x := by nlinarith [sq_nonneg y]
  have h₃ := pow_le_pow_left₀ (sub_nonneg.mpr h₂) h₁ 2
  rw [← hv, Real.sqrt_sq hx]
  nlinarith

end CovarianceLoss.HilbertCoupling

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

theorem jointLaw_hilbert (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let Q := forecasts n (R.future n)
    let M := initialMeasure (Fin n → E) E
    let V := fun ω ↦ ∫ y, Φ y ∂M ω
    let X := fun k ω ↦ ∫ y, Φ y ∂Q (n + k) ω
    let Θ := μ[V | ⨆ k, ℱ k]
    let c := ∫ y, Φ y ∂R.opinion n x
    let Z := fun ω ↦ Real.sqrt n • (Θ ω - c)
    let Z' := fun ω ↦ Real.sqrt n • (V ω - c)
    let D := fun j ω ↦ kernelLoss (Q j ω) (R.pathSmoothing n j ω) Φ
    let r := n * ∑' k : ℕ, (∫ ω, D (n + k) ω ∂μ) /
      ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2))
    let C := quadraticTransportSq (μ.map Z) (μ.map Z')
    let σsq := n / (a + n + 1) * featureVariance (R.opinion n x) Φ
    let W := Real.sqrt C.toReal
    (∀ k, X k =ᵐ[μ] μ[V | ℱ k]) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun k ↦ X k ω) atTop (𝓝 (Θ ω))) ∧
    Tendsto (fun k ↦ ∫ ω, ‖X k ω - Θ ω‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    (∫ ω, ‖Z' ω‖ ^ 2 ∂μ) = σsq ∧ (∫ ω, ‖Z ω‖ ^ 2 ∂μ) = σsq - r ∧
    (∫ ω, ‖Z ω - Z' ω‖ ^ 2 ∂μ) = r ∧
    r = n * (∫ ω, traceVariance (μ[fun y ↦ ‖V y‖ ^ 2 | ⨆ k, ℱ k]) Θ ω ∂μ) ∧
    C ≠ ∞ ∧ W ^ 2 ≤ r ∧ r ≤ 2 * Real.sqrt σsq * W - W ^ 2 ∧
    ((∀ k, ∀ᵐ ω ∂μ, ∀ y, R.pathSmoothing n (n + k) ω y = Q (n + k) ω) →
      Θ =ᵐ[μ] (fun _ ↦ c) ∧ r = σsq ∧ W ^ 2 = r) := by
  intro μ ℱ Q M V X Θ c Z Z' D r C σsq W
  obtain ⟨_, _, h₀, hQ, hY, hlaw, hset⟩ := path_coupling (R.coupledStep_fst ha n)
    (R.coupledStep_snd ha n) (R.coupledStep_mean ha n) n x (R.latentKernel_mean ha n)
  rw [R.future_zero] at h₀
  have hβ := R.jointLaw_initial_beta ha n x
  obtain ⟨hx, ht, hlim, hσ, hvar, hcost, htr, hfin, hw, _, hfreeze⟩ :=
    harmonic_projection (μ := μ) (M := M) ℱ n ha Q (R.pathSmoothing n) (sample n)
      hΦ hi h₀ hQ (R.measurable_pathSmoothing n) hY hlaw
      (fun k ↦ Eventually.of_forall (R.pathSmoothing_invariant n k)) hset
      (fun k ↦ Eventually.of_forall (R.pathSmoothing_update n k)) hβ
  refine ⟨hx, ht, hlim, hσ, hvar, hcost, htr, hfin, hw, ?_, hfreeze⟩
  have hm := mixture_of_rectangles (by positivity) (rectangles_of_beta (by positivity) hβ)
  have hiM : MemLp Φ 2 (M ∘ₘ μ) := by rw [hm]; exact hi
  have hv : MemLp V 2 μ := memLp_feature_mean hiM
  have hu : MemLp Θ 2 μ := hv.condExp (by norm_num)
  have hZ : MemLp Z 2 μ := (hu.sub (memLp_const c)).const_smul _
  have hZ' : MemLp Z' 2 μ := (hv.sub (memLp_const c)).const_smul _
  exact transport_loss_le hZ hZ' hvar hσ hcost

end CovarianceLoss.GaussianInterval.HarmonicRule
