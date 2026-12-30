import Probability.Transport
import CovarianceLoss.ClippedExceptional
import CovarianceLoss.GaussianInterval.Wasserstein

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

open HarmonicRule

universe u

theorem quantile_coupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ γ : Measure (ℝ × ℝ), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      (∫⁻ z, edist z.1 z.2 ^ 2 ∂γ) = wassersteinTwo μ ν ^ 2 := by
  let T : ℝ → ℝ × ℝ := fun p => (lawQuantile μ p, lawQuantile ν p)
  have hm : Measurable T :=
    (measurable_lawQuantile_right μ).prodMk (measurable_lawQuantile_right ν)
  refine ⟨(volume.restrict (Ioo (0 : ℝ) 1)).map T, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm]
    exact map_lawQuantile μ
  · rw [Measure.map_map measurable_snd hm]
    exact map_lawQuantile ν
  · rw [wassersteinTwo_sq_eq_quadraticTransportSq, quadraticTransportSq_eq_lintegral_lawQuantile,
      lintegral_map (by fun_prop) hm]
    apply lintegral_congr
    intro p
    rw [Agreement.Probability.edist_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]

theorem independent_cost (ρ ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∫⁻ z, edist z.1 z.2 ^ 2 ∂ρ.prod ν) ≤
      2 * ((∫⁻ x, ENNReal.ofReal (x ^ 2) ∂ρ) + ρ univ * ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ν) := by
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ 2)
  have hm : Measurable f := by unfold f; fun_prop
  have h (z : ℝ × ℝ) : edist z.1 z.2 ^ 2 ≤ 2 * (f z.1 + f z.2) := by
    rw [Agreement.Probability.edist_sq_eq_ofReal, Real.norm_eq_abs, sq_abs]
    have he : (z.1 - z.2) ^ 2 ≤ 2 * (z.1 ^ 2 + z.2 ^ 2) := by nlinarith [sq_nonneg (z.1 + z.2)]
    refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left (show Measurable fun z : ℝ × ℝ => f z.1 from hm.comp measurable_fst),
    ← lintegral_map hm measurable_fst, ← lintegral_map hm measurable_snd,
    Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul, lintegral_smul_measure]
  rfl

theorem averaged_coupling {n : ℕ} (μ ν ρ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (Q : Fin n → ProbabilityMeasure ℝ) (w : ℝ≥0∞)
    (hm : μ = ρ + ∑ i, w • (Q i : Measure ℝ))
    (h₄ : (∫⁻ x, ENNReal.ofReal (x ^ 4) ∂μ) ≤ 3)
    {d : ℝ≥0∞} (hd : ∀ i, wassersteinTwo (Q i) ν ≤ d) :
    wassersteinTwo μ ν ^ 2 ≤
      2 * ((3 * ρ univ) ^ (1 / 2 : ℝ) + ρ univ * ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂ν) + d ^ 2 := by
  have hw : ρ univ + ∑ _ : Fin n, w = 1 := by
    have h := congrArg (fun P : Measure ℝ => P univ) hm
    simpa only [add_apply, sum_apply, smul_apply, smul_eq_mul, measure_univ,
      mul_one] using h.symm
  choose γ hx hy hcost using fun i => quantile_coupling (Q i) ν
  let γ₀ := ρ.prod ν + ∑ i, w • γ i
  have h₁ : γ₀.map Prod.fst = μ := by
    unfold γ₀
    rw [Measure.map_add _ _ measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_finset_sum measurable_fst.aemeasurable]
    simp only [Measure.map_smul _ measurable_fst.aemeasurable, hx]
    exact hm.symm
  have h₂ : γ₀.map Prod.snd = ν := by
    unfold γ₀
    rw [Measure.map_add _ _ measurable_snd, Measure.map_snd_prod,
      Measure.map_finset_sum measurable_snd.aemeasurable]
    simp only [Measure.map_smul _ measurable_snd.aemeasurable, hy]
    rw [← Finset.sum_smul, ← add_smul, hw, one_smul]
  have hγ₀ : IsProbabilityMeasure γ₀ := by
    rw [← Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable, h₁]
    infer_instance
  rw [wassersteinTwo_sq_eq_quadraticTransportSq]
  refine iInf_le_of_le γ₀ (iInf_le_of_le hγ₀ (iInf_le_of_le h₁ (iInf_le_of_le h₂ ?_)))
  unfold γ₀
  rw [lintegral_add_measure, lintegral_finsetSum_measure]
  apply add_le_add
  · refine (independent_cost ρ ν).trans ?_
    have hρ : ρ ≤ μ := by
      intro s
      rw [hm, add_apply]
      exact le_self_add
    exact mul_le_mul_right (add_le_add_left (second_moment_submeasure hρ h₄) _) _
  · simp only [lintegral_smul_measure, smul_eq_mul, hcost]
    calc
      _ ≤ ∑ _ : Fin n, w * d ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_right (pow_le_pow_left (hd i) 2) _
      _ ≤ d ^ 2 := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left' ((le_add_self).trans_eq hw)

end CovarianceLoss.GaussianInterval.Clipped
