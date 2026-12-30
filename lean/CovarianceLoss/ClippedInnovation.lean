import CovarianceLoss.ClippedHarmonic
import CovarianceLoss.GaussianInterval.ExitConvergence

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

universe u

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]
  {q : (i : ℕ) → Kernel (History H E i) E} [∀ i, IsMarkovKernel (q i)]
  {g : E → ℝ} {s c : ℝ}

noncomputable def drawDelta (s : ℝ) (i : ℕ) (m z : ℝ) : ℝ :=
  √s / (s + i + 1) * (z - m)

theorem drawDelta_bound (hs : 0 < s) (i : ℕ) {m z : ℝ} (hm : |m| ≤ 1) (hz : |z| ≤ 1) :
    |drawDelta s i m z| ≤ 2 * √s / (s + i + 1) := by
  rw [drawDelta, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √s / (s + i + 1))]
  have h : |z - m| ≤ 2 := by linarith [abs_sub z m]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ √s / (s + i + 1))).trans_eq
    (by ring)

variable [StandardBorelSpace E] [Nonempty E]

theorem drawDelta_expectation (hs : 0 < s) (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)
    (h : H) (i : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (continuation q h)[fun ω => φ (drawDelta s i (pathMean q g h i ω) (g (ω i))) |
        futureFiltration E h i] =ᵐ[continuation q h]
      fun ω => ∫ z, φ (drawDelta s i (pathMean q g h i ω) (g z)) ∂q i (withStart h i ω) := by
  let F : History H E i × E → ℝ :=
    fun p => φ (drawDelta s i (∫ z, g z ∂q i p.1) (g p.2))
  have hm : StronglyMeasurable F := hφ.comp_stronglyMeasurable
    (((hg.comp measurable_snd).stronglyMeasurable.sub
      ((hg.stronglyMeasurable.integral_kernel (κ := q i)).comp_measurable measurable_fst)).const_mul _)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -(2 * √s / (s + i + 1))) (b := 2 * √s / (s + i + 1))).exists_bound_of_continuousOn
    hφ.continuousOn
  apply condExp_of_hasCondDistrib (measurable_withStart h i) (measurable_pi_apply i)
    (continuation_draw q h i) hm
  refine Integrable.of_bound (hm.comp_measurable
    ((measurable_withStart h i).prodMk (measurable_pi_apply i))).aestronglyMeasurable B
    (ae_of_all _ fun ω => ?_)
  have hb := HarmonicRule.abs_le_one_of_sq_eq_one hg1
  exact hB _ (abs_le.mp (drawDelta_bound hs i (abs_integral_le_of_abs_le hb) (hb (ω i))))

theorem drawDelta_centered (hs : 0 < s) (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)
    (h : H) (i : ℕ) :
    (continuation q h)[fun ω => drawDelta s i (pathMean q g h i ω) (g (ω i)) |
        futureFiltration E h i] =ᵐ[continuation q h] 0 := by
  refine (drawDelta_expectation (q := q) hs hg hg1 h i continuous_id).trans
    (ae_of_all _ fun ω => ?_)
  have hb := HarmonicRule.abs_le_one_of_sq_eq_one hg1
  simp only [id_eq, drawDelta, pathMean, integral_const_mul, Pi.zero_apply]
  rw [integral_sub (integrable_of_abs_le hg hb) (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self, mul_zero]

theorem drawDelta_variance (hs : 0 < s) (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)
    (h : H) (i : ℕ) :
    (continuation q h)[fun ω => drawDelta s i (pathMean q g h i ω) (g (ω i)) ^ 2 |
        futureFiltration E h i] =ᵐ[continuation q h]
      fun ω => scaleSq s i * (1 - pathMean q g h i ω ^ 2) := by
  refine (drawDelta_expectation (q := q) hs hg hg1 h i (φ := fun z => z ^ 2) (by fun_prop)).trans
    (ae_of_all _ fun ω => ?_)
  have hb := HarmonicRule.abs_le_one_of_sq_eq_one hg1
  have he : g ^ 2 = fun _ => (1 : ℝ) := funext hg1
  simp only [drawDelta, pathMean, mul_pow, div_pow, Real.sq_sqrt hs.le, integral_const_mul, scaleSq]
  rw [← variance_eq_integral hg.aemeasurable, variance_eq_sub (memLp_two_of_abs_le hg hb),
    he, integral_const, probReal_univ, one_smul]

end CovarianceLoss.GaussianInterval.Clipped
