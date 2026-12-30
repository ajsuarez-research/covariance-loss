import Probability.Summability
import CovarianceLoss.GaussianInterval.MartingaleMoments
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace CovarianceLoss.GaussianInterval

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ℱ : Filtration ℕ m₀} {S : ℕ → Ω → H} {B : ℝ}

theorem BoundedMartingale.ae_average (h : BoundedMartingale μ ℱ S fun _ ↦ B) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • S n ω) atTop (𝓝 0) := by
  let F := fun (n : ℕ) ω ↦ ‖(n : ℝ)⁻¹ • S n ω‖ ^ 4
  have hm (n : ℕ) : Measurable (F n) :=
    (((h.adapted n).mono (ℱ.le n)).const_smul (n : ℝ)⁻¹).norm.measurable.pow_const 4
  have hi (n : ℕ) : Integrable (F n) μ :=
    ((h.memLp n (↑(4 : ℕ))).const_smul (n : ℝ)⁻¹).integrable_norm_pow (by decide : 4 ≠ 0)
  have hp (n : ℕ) (ω : Ω) : 0 ≤ F n ω := by unfold F; positivity
  have hs : Summable fun n ↦ ∫ ω, F n ω ∂μ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg (hp n)) ?_
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (4 * B ^ 4))
    intro n
    simp only [F, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, mul_pow,
      integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h.fourth_moment_le n) (by positivity : 0 ≤ (n : ℝ)⁻¹ ^ 4)).trans ?_
    simp only [sum_const, card_range, nsmul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      exact le_of_eq (by field_simp)
  filter_upwards [Agreement.Probability.ae_summable_of_nonneg hm hp hi hs] with ω hsω
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have htω := hsω.tendsto_atTop_zero.sqrt.sqrt
  simpa only [F, show 4 = 2 * 2 from rfl, pow_mul, Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using htω

end CovarianceLoss.GaussianInterval
