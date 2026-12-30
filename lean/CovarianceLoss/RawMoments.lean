import CovarianceLoss.HorizonLimits
import CovarianceLoss.GaussianInterval.CellLimits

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
theorem scaledHorizon_second (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let v := featureVariance (R.opinion n x) Φ
    (a + n + k) / (a + n + k + 1) *
      (∫ z, ‖z‖ ^ 2 ∂(R.scaledHorizonLaw Φ n x k : Measure H)) =
      (n / (a + n + 1) - n / (a + n + k + 1)) * v - R.prefixLoss Φ n x k := by
  intro v
  let μ := R.jointLaw ha n x
  let X := fun ω ↦ ∫ y, Φ y ∂forecasts n (R.future n) (n + k) ω
  let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
  let P := (continuation (R.future n) x).map (withStart x k)
  let V := featureVariance P (fun z ↦ ∫ y, Φ y ∂R.future n k z)
  obtain ⟨hX, _, he, _⟩ := R.jointLaw_horizon_moments ha n x hΦ hi k
  have hZ : MemLp (F ∘ X) 2 μ := (hX.sub (memLp_const _)).const_smul _
  have hpow (Q : Measure H) : AEStronglyMeasurable (fun z : H ↦ ‖z‖ ^ 2) Q :=
    (continuous_norm.pow 2).aestronglyMeasurable
  have hz : (∫ z, ‖z‖ ^ 2 ∂(R.scaledHorizonLaw Φ n x k : Measure H)) = n * V := by
    rw [R.scaledHorizonLaw_map ha n x hΦ k,
      integral_map hZ.aestronglyMeasurable.aemeasurable (hpow _)]
    exact he
  have hb : R.prefixLoss Φ n x k = n * (v / (a + n + 1) - v / (a + n + k + 1) -
      (a + n + k) / (a + n + k + 1) * V) := by
    refine congrArg ((n : ℝ) * ·) ?_
    exact (sub_sub_cancel _ _).symm.trans
      (congrArg (_ - ·) (R.continuation_horizon_balance ha n x hΦ hi k).symm)
  rw [hz, hb]
  ring

include ha in
theorem horizon_moment_factors {n : ℕ → ℕ} (hn' : Tendsto n atTop atTop) {r : ℝ} (hr : 0 < r) {k : ℕ → ℕ}
    (h : Tendsto (fun i : ℕ ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r)) :
    Tendsto (fun i : ℕ ↦ (a + n i + k i) / (a + n i + k i + 1)) atTop (𝓝 1) ∧
    Tendsto (fun i : ℕ ↦ (n i : ℝ) / (a + n i + k i + 1)) atTop (𝓝 r⁻¹) := by
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn'
  constructor
  · have hN : Tendsto (fun i : ℕ ↦ (n i : ℝ) + k i) atTop atTop :=
      tendsto_atTop_mono (fun i : ℕ ↦ le_add_of_nonneg_right (Nat.cast_nonneg (k i))) hn
    have hb : Tendsto (fun i : ℕ ↦ a + ((n i : ℝ) + k i) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i ↦ by linarith) hN
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (hb.const_div_atTop 1)
    rw [sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hpos
    change 0 < a + ((n i : ℝ) + k i) + 1 at hpos
    change 1 - 1 / (a + ((n i : ℝ) + k i) + 1) = _
    simp only [add_assoc a (n i : ℝ) (k i)]
    field_simp
    ring
  · have ht := (hn.const_div_atTop (a + 1)).add h
    rw [zero_add] at ht
    refine (ht.inv₀ hr.ne').congr' ?_
    filter_upwards [hn'.eventually (eventually_gt_atTop (0 : ℕ))] with i hpos
    change ((a + 1) / n i + ((n i : ℝ) + k i) / n i)⁻¹ = _
    rw [← add_div, inv_div]
    ring_nf

include ha in
theorem horizon_second_limit_iff (hΦ : StronglyMeasurable Φ)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    (hi : ∀ i, MemLp Φ 2 (R.opinion (n i) (x i)))
    {k : ℕ → ℕ} {r v : ℝ} (hr : 0 < r)
    (hk : Tendsto (fun i : ℕ ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    (hv : Tendsto (fun i ↦ featureVariance (R.opinion (n i) (x i)) Φ) atTop (𝓝 v)) :
    Tendsto (fun i ↦ ∫ z, ‖z‖ ^ 2 ∂(R.scaledHorizonLaw Φ (n i) (x i) (k i) : Measure H))
      atTop (𝓝 ((1 - r⁻¹) * v)) ↔
    Tendsto (fun i ↦ R.prefixLoss Φ (n i) (x i) (k i)) atTop (𝓝 0) := by
  obtain ⟨hc, ht⟩ := horizon_moment_factors ha hn hr hk
  have hmain := (((tendsto_nat_div_add ha).comp hn).sub ht).mul hv
  constructor
  · intro h
    have hs := hmain.sub (hc.mul h)
    rw [one_mul, sub_self] at hs
    refine hs.congr fun i ↦ ?_
    rw [R.scaledHorizon_second ha (n i) (x i) hΦ (hi i) (k i), Function.comp_apply, sub_sub_cancel]
  · intro h
    have hs := (hmain.sub h).div hc one_ne_zero
    rw [sub_zero, div_one] at hs
    refine hs.congr fun i ↦ ?_
    have hne : (a + n i + k i) / (a + n i + k i + 1) ≠ (0 : ℝ) := by positivity
    exact (div_eq_iff hne).mpr
      ((mul_comm _ _).trans (R.scaledHorizon_second ha (n i) (x i) hΦ (hi i) (k i))).symm

end CovarianceLoss.GaussianInterval.HarmonicRule
