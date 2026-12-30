import CovarianceLoss.FiniteForecast

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

include ha in
theorem horizon_variance_split (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let P := (continuation (R.future n) x).map (withStart x k)
    let V := featureVariance P (fun z ↦ ∫ y, Φ y ∂R.future n k z)
    let U := ∫ z, featureVariance (R.future n k z) Φ ∂P
    let v := featureVariance (R.opinion n x) Φ
    n / (a + n + 1) * v - R.featureLoss Φ n x - n * V =
      n / (a + n + k + 1) * U - R.suffixLoss Φ n x k ∧
    n / (a + n + k + 1) * U - R.suffixLoss Φ n x k ≤ n / (a + n + k + 1) * v := by
  intro P V U v
  have hU : U = v - V :=
    (mixture_featureVariance (R.continuation_forecast_mixture ha n x k) hi).2.2.2
  obtain ⟨_, hs, he⟩ := (R.prefixLoss_split ha n x hΦ hi).2 k
  have hb : R.prefixLoss Φ n x k = n * (v / (a + n + 1) - v / (a + n + k + 1) -
      (a + n + k) / (a + n + k + 1) * V) := by
    refine congrArg ((n : ℝ) * ·) ?_
    exact (sub_sub_cancel _ _).symm.trans
      (congrArg (_ - ·) (R.continuation_horizon_balance ha n x hΦ hi k).symm)
  rw [← he, hb, hU]
  constructor
  · field_simp
    ring
  · have hV : 0 ≤ V := (R.jointLaw_horizon_moments ha n x hΦ hi k).2.2.2
    exact (sub_le_self _ hs).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ hV) (by positivity))

theorem jointLaw_truncation_cost (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let V := fun ω ↦ ∫ y, Φ y ∂latentMeasure n 0 ω
    let Θ := μ[V | ⨆ i, ℱ i]
    let X := fun ω ↦ ∫ y, Φ y ∂forecasts n (R.future n) (n + k) ω
    let P := (continuation (R.future n) x).map (withStart x k)
    let U := ∫ z, featureVariance (R.future n k z) Φ ∂P
    let c := ∫ z, Φ z ∂R.opinion n x
    let Z := fun ω ↦ Real.sqrt n • (Θ ω - c)
    let T := fun ω ↦ Real.sqrt n • (X ω - c)
    MemLp Z 2 μ ∧ MemLp T 2 μ ∧
      (∫ ω, ‖Z ω - T ω‖ ^ 2 ∂μ) = n * (∫ ω, ‖Θ ω - X ω‖ ^ 2 ∂μ) ∧
      n * (∫ ω, ‖Θ ω - X ω‖ ^ 2 ∂μ) =
        n / (a + n + k + 1) * U - R.suffixLoss Φ n x k := by
  intro μ ℱ V Θ X P U c Z T
  have hv : MemLp V 2 μ := (R.jointLaw_completion_moments ha n x hi 0).1
  have ht : MemLp Θ 2 μ := hv.condExp (by norm_num)
  obtain ⟨hx, _, hX, _⟩ := R.jointLaw_horizon_moments ha n x hΦ hi k
  have he : X =ᵐ[μ] μ[Θ | ℱ k] :=
    ((R.jointLaw_hilbert ha n x hΦ hi).1 k).trans
      (condExp_condExp_of_le (le_iSup ℱ k) (iSup_le ℱ.le)).symm
  have hc := rescale_cost (μ := μ) X Θ c n
  have hw := scaled_cost (ℱ.le k) ht he c n
  refine ⟨(ht.sub (memLp_const c)).const_smul _, (hx.sub (memLp_const c)).const_smul _, ?_, ?_⟩
  · simp_rw [norm_sub_rev (Z _) (T _)]
    exact hc
  refine hc.symm.trans (hw.trans ?_)
  have hz : (∫ ω, ‖Z ω‖ ^ 2 ∂μ) =
      n / (a + n + 1) * featureVariance (R.opinion n x) Φ - R.featureLoss Φ n x := by
    rw [R.featureLoss_eq_joint ha hΦ n x]
    exact (R.jointLaw_hilbert ha n x hΦ hi).2.2.2.2.1
  exact (congrArg₂ (· - ·) hz hX).trans (R.horizon_variance_split ha n x hΦ hi k).1

end CovarianceLoss.GaussianInterval.HarmonicRule
