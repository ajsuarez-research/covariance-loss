import CovarianceLoss.BracketCoordinate
import CovarianceLoss.TraceVariance

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.ContinuationLimit CovarianceLoss.GaussianInterval
open CovarianceLoss.TraceClass CovarianceLoss.TraceClass.Operator
open scoped ENNReal Topology Real RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

include ha

theorem horizonBracket_coordinate (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) (K : ℕ) (u : H) :
    let μ := continuation (R.future n) x
    let G := ∑ j ∈ range K, (n : ℝ) * ((a + n + j + 1) ^ 2)⁻¹
    let c := ⟪featureCovariance (R.opinion n x) Φ u, u⟫
    (∫ y, |coeff u u (R.horizonBracket Φ n x K y) - G * c| ∂μ) ≤
      6 * (‖u‖ * B) ^ 2 / √(a + n) + ‖u‖ ^ 2 * (2 * R.prefixLoss Φ n x K) := by
  intro μ G c
  let g (j : ℕ) := (n : ℝ) * ((a + n + j + 1) ^ 2)⁻¹
  let F := fun y ↦ ∑ j ∈ range K, g j * ‖pathDeficit R n x Φ j y‖
  let V := fun y ↦ partialSups (fun j ↦
    |⟪(featureCovariance (R.future n j (withStart x j y)) Φ -
      featureCovariance (R.opinion n x) Φ) u, u⟫|) K
  have hi := memLp_two_of_norm_le hΦ hb (R.opinion n x)
  have hf : Integrable F μ := integrable_finsetSum _ fun j _ ↦
    (integrable_pathDeficit R ha n x hΦ hi j).norm.const_mul _
  obtain ⟨hv, hv'⟩ := R.continuation_covariance_maximal ha hΦ hb n x K u
  have hbr := (coeff u u).integrable_comp (R.integrable_horizonBracket ha n x hΦ hi K)
  have hle (y) : |coeff u u (R.horizonBracket Φ n x K y) - G * c| ≤ V y + ‖u‖ ^ 2 * F y := by
    have h := bracket_coordinate_le u (fun j ↦ pathCovariance R n x Φ j y)
      (fun j ↦ pathDeficit R n x Φ j y) c (g := g) (fun j ↦ by unfold g; positivity)
      (HarmonicPath.sum_scaled_gain_le (by positivity : 0 < a + n)
        (n := n) (le_add_of_nonneg_left ha.le) K)
    have he (j : ℕ) : coeff u u (pathCovariance R n x Φ j y) - c =
        ⟪(featureCovariance (R.future n j (withStart x j y)) Φ -
          featureCovariance (R.opinion n x) Φ) u, u⟫ := by
      rw [coeff_apply, pathCovariance, coe_covariance (memLp_two_of_norm_le hΦ hb _)]
      exact (inner_sub_left _ _ _).symm
    simp_rw [he] at h
    exact h
  refine (integral_mono (hbr.sub (integrable_const (G * c))).abs
    (hv.add (hf.const_mul (‖u‖ ^ 2))) hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hv (hf.const_mul _), integral_const_mul]
  exact add_le_add hv' (mul_le_mul_of_nonneg_left (R.bracket_deficit_le ha n x hΦ hi K)
    (sq_nonneg _))

theorem tendsto_horizonBracket (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    {r : ℝ} (hr : 1 ≤ r)
    (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    {p : Measure E} [IsProbabilityMeasure p]
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0))
    (hl : Tendsto (fun i ↦ R.prefixLoss Φ (n i) (x i) (k i)) atTop (𝓝 0))
    (u : H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i ↦ continuation (R.future (n i)) (x i)
      {y | ε ≤ |coeff u u (R.horizonBracket Φ (n i) (x i) (k i) y) -
        (1 - r⁻¹) * ⟪featureCovariance p Φ u, u⟫|}) atTop (𝓝 0) := by
  have hi (i) := memLp_two_of_norm_le hΦ hb (R.opinion (n i) (x i))
  have hp := memLp_two_of_norm_le hΦ hb p
  have hv := (tendsto_featureVariance_of_trace hi hp ht).2 u
  rw [← featureCovariance_diagonal hp] at hv
  simp_rw [← fun i ↦ featureCovariance_diagonal (hi i) u] at hv
  have hmain := (HarmonicPath.finite_gain_limit ha hn (zero_lt_one.trans_le hr) hk).mul hv
  have hs : Tendsto (fun i ↦ √(a + n i)) atTop atTop := Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_left _ a ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn))
  have he := (hs.const_div_atTop (6 * (‖u‖ * B) ^ 2)).add
    ((hl.const_mul 2).const_mul (‖u‖ ^ 2))
  rw [mul_zero, mul_zero, add_zero] at he
  exact HarmonicPath.tendsto_measure_of_row_error
    (fun i ↦ (coeff u u).integrable_comp
      (R.integrable_horizonBracket ha (n i) (x i) hΦ (hi i) (k i)))
    hmain he (fun i ↦ R.horizonBracket_coordinate ha (n i) (x i) hΦ hb (k i) u) ε hε

end CovarianceLoss.GaussianInterval.HarmonicRule
