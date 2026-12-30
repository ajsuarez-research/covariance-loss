import CovarianceLoss.RawMoments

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
theorem scaledHorizon_zero_bound (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) (k : ℕ) :
    quadraticTransportSq (R.scaledHorizonLaw Φ n x k : Measure H) (Measure.dirac 0) ≤
      ENNReal.ofReal (((n / (a + n + 1) - n / (a + n + k + 1)) * B ^ 2) /
        ((a + n + k) / (a + n + k + 1))) := by
  let μ := R.jointLaw ha n x
  let X := fun ω ↦ ∫ y, Φ y ∂forecasts n (R.future n) (n + k) ω
  let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
  have hi := memLp_two_of_norm_le hΦ hb (R.opinion n x)
  have hZ : MemLp (F ∘ X) 2 μ :=
    ((R.jointLaw_horizon_moments ha n x hΦ hi k).1.sub (memLp_const _)).const_smul _
  have h0 : MemLp (fun _ ↦ (0 : H)) 2 μ := memLp_const _
  have hc := quadraticTransportSq_upper hZ h0
  simp only [Measure.map_const, measure_univ, one_smul, sub_zero] at hc
  have hm : (R.scaledHorizonLaw Φ n x k : Measure H) = μ.map (F ∘ X) :=
    R.scaledHorizonLaw_map ha n x hΦ k
  rw [← hm] at hc
  refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow (Q : Measure H) : AEStronglyMeasurable (fun z : H ↦ ‖z‖ ^ 2) Q :=
    (continuous_norm.pow 2).aestronglyMeasurable
  rw [← integral_map hZ.aestronglyMeasurable.aemeasurable (hpow _), ← hm,
    le_div_iff₀ (by positivity), mul_comm, R.scaledHorizon_second ha n x hΦ hi k]
  exact (sub_le_self _ ((R.prefixLoss_split ha n x hΦ hi).2 k).1).trans
    (mul_le_mul_of_nonneg_left (featureVariance_le hb _)
      (sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by have := Nat.cast_nonneg (α := ℝ) k; linarith))))

include ha in
theorem tendsto_short_horizon (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k n) / n) atTop (𝓝 1))
    (x : ∀ n, Fin n → E) :
    Tendsto (fun n ↦ wassersteinTwo (R.scaledHorizonLaw Φ n (x n) (k n) : Measure H)
      (Measure.dirac 0)) atTop (𝓝 0) := by
  apply tendsto_transport_iff_wassersteinTwo.mp
  obtain ⟨hc, ht⟩ := horizon_moment_factors ha tendsto_id zero_lt_one hk
  have hf := (((tendsto_nat_div_add ha).sub ht).mul_const (B ^ 2)).div hc one_ne_zero
  rw [inv_one, sub_self, zero_mul, zero_div] at hf
  have h0 := ENNReal.tendsto_ofReal hf
  rw [ENNReal.ofReal_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ ↦ bot_le) (fun n ↦ R.scaledHorizon_zero_bound ha n (x n) hΦ hb (k n))

end CovarianceLoss.GaussianInterval.HarmonicRule
