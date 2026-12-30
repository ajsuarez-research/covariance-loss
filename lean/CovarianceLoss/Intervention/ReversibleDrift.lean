import CovarianceLoss.Intervention.LocalSmoothing
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Invariance














namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

universe u

 
theorem abs_exp_sub_exp_le {s t m₁ m₂ : ℝ} (h₁ : |s - t| ≤ m₁) (h₂ : |s - t| ≤ m₂) :
    |Real.exp s - Real.exp t| ≤ m₁ * Real.exp s + m₂ * Real.exp t := by
  have key {p q m : ℝ} (hqp : q ≤ p) (hm : p - q ≤ m) :
      |Real.exp p - Real.exp q| ≤ m * Real.exp p := by
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hqp))]
    have h1 : Real.exp q = Real.exp p * Real.exp (q - p) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 := Real.add_one_le_exp (q - p)
    rw [h1]
    nlinarith [Real.exp_pos p]
  have hm₁ : 0 ≤ m₁ := (abs_nonneg _).trans h₁
  have hm₂ : 0 ≤ m₂ := (abs_nonneg _).trans h₂
  rcases le_total t s with h | h
  · refine (key h ((le_abs_self _).trans h₁)).trans ?_
    linarith [mul_nonneg hm₂ (Real.exp_pos t).le]
  · rw [abs_sub_comm]
    refine (key (m := m₂) h (by linarith [neg_abs_le (s - t)])).trans ?_
    linarith [mul_nonneg hm₁ (Real.exp_pos s).le]

section Reversible

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] {κ : Kernel E E}
  [IsMarkovKernel κ]

 
theorem map_swap_compProd_of_isReversible (h : κ.IsReversible ν) :
    (ν ⊗ₘ κ).map Prod.swap = ν ⊗ₘ κ := by
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply measurable_swap (hs.prod ht), Set.preimage_swap_prod,
    Measure.compProd_apply_prod ht hs, Measure.compProd_apply_prod hs ht]
  exact h ht hs

theorem measurePreserving_fst_compProd : MeasurePreserving Prod.fst (ν ⊗ₘ κ) ν :=
  ⟨measurable_fst, Measure.fst_compProd ν κ⟩

theorem measurePreserving_snd_compProd (h : κ.Invariant ν) :
    MeasurePreserving Prod.snd (ν ⊗ₘ κ) ν :=
  ⟨measurable_snd, (Measure.snd_compProd ν κ).trans h⟩

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {Φ : E → H}
  {B c w : ℝ} {r M : E → ℝ}



theorem norm_integral_smul_drift_le (hκ : κ.IsReversible ν) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hr : Measurable r) (hri : Integrable r ν) (hM : Measurable M)
    (hMi : Integrable (fun y => M y * r y) ν) (hc : ∀ y, ∀ᵐ z ∂(κ y), ‖Φ z - Φ y‖ ≤ c)
    (hw : ∀ y, ∀ᵐ z ∂(κ y), |r y - r z| ≤ w * (M y * r y + M z * r z)) :
    ‖∫ y, r y • (∫ z, Φ z ∂(κ y) - Φ y) ∂ν‖ ≤ c * w * ∫ y, M y * r y ∂ν := by
  have h1 : MeasurePreserving Prod.fst (ν ⊗ₘ κ) ν := measurePreserving_fst_compProd
  have h2 : MeasurePreserving Prod.snd (ν ⊗ₘ κ) ν := measurePreserving_snd_compProd hκ.invariant
  have hs : MeasurePreserving Prod.swap (ν ⊗ₘ κ) (ν ⊗ₘ κ) :=
    ⟨measurable_swap, map_swap_compProd_of_isReversible hκ⟩
  have hd : StronglyMeasurable fun p : E × E => Φ p.2 - Φ p.1 :=
    (hΦ.comp_measurable measurable_snd).sub (hΦ.comp_measurable measurable_fst)
  have hF : Integrable (fun p : E × E => r p.1 • (Φ p.2 - Φ p.1)) (ν ⊗ₘ κ) := by
    refine ((h1.integrable_comp_of_integrable hri).norm.mul_const (2 * B)).mono'
      ((hr.comp measurable_fst).stronglyMeasurable.smul hd).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (Φ p.2) (Φ p.1), hB p.1, hB p.2])
      (norm_nonneg _)
  have h3 : ∫ y, r y • (∫ z, Φ z ∂(κ y) - Φ y) ∂ν =
      ∫ p, r p.1 • (Φ p.2 - Φ p.1) ∂(ν ⊗ₘ κ) := by
    rw [Measure.integral_compProd hF]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hi : Integrable Φ (κ y) := Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
    change r y • (∫ z, Φ z ∂(κ y) - Φ y) = ∫ z, r y • (Φ z - Φ y) ∂(κ y)
    rw [integral_smul, integral_sub hi (integrable_const _), integral_const, probReal_univ,
      one_smul]
  have h4 : ∫ p, r p.1 • (Φ p.2 - Φ p.1) ∂(ν ⊗ₘ κ) =
      ∫ p, r p.2 • (Φ p.1 - Φ p.2) ∂(ν ⊗ₘ κ) := by
    conv_lhs => rw [← hs.map_eq]
    exact integral_map measurable_swap.aemeasurable
      ((hr.comp measurable_fst).stronglyMeasurable.smul hd).aestronglyMeasurable
  have hF' : Integrable (fun p : E × E => r p.2 • (Φ p.1 - Φ p.2)) (ν ⊗ₘ κ) :=
    hs.integrable_comp_of_integrable hF
  have h5 : (2 : ℝ) • ∫ p, r p.1 • (Φ p.2 - Φ p.1) ∂(ν ⊗ₘ κ) =
      ∫ p, (r p.1 - r p.2) • (Φ p.2 - Φ p.1) ∂(ν ⊗ₘ κ) := by
    refine (two_smul ℝ _).trans ((congrArg (_ + ·) h4).trans
      ((integral_add hF hF').symm.trans (integral_congr_ae (ae_of_all _ fun p => ?_))))
    beta_reduce
    rw [sub_smul, ← neg_sub (Φ p.2) (Φ p.1), smul_neg, ← sub_eq_add_neg]
  have h6 : ∀ᵐ p ∂(ν ⊗ₘ κ), ‖(r p.1 - r p.2) • (Φ p.2 - Φ p.1)‖ ≤
      c * w * (M p.1 * r p.1 + M p.2 * r p.2) := by
    refine Measure.ae_compProd_of_ae_ae ?_ (ae_of_all _ fun y => ?_)
    · refine measurableSet_le ((hr.comp measurable_fst).sub
        (hr.comp measurable_snd) |>.stronglyMeasurable.smul hd).norm.measurable ?_
      exact (((hM.comp measurable_fst).mul (hr.comp measurable_fst)).add
        ((hM.comp measurable_snd).mul (hr.comp measurable_snd))).const_mul _
    · filter_upwards [hc y, hw y] with z h7 h8
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul h8 h7 (norm_nonneg _) ((abs_nonneg _).trans h8)).trans_eq ?_
      ring
  have h7 : Integrable (fun p : E × E => M p.1 * r p.1) (ν ⊗ₘ κ) :=
    h1.integrable_comp_of_integrable hMi
  have h8 : Integrable (fun p : E × E => M p.2 * r p.2) (ν ⊗ₘ κ) :=
    h2.integrable_comp_of_integrable hMi
  have h9 : ∫ p, M p.1 * r p.1 ∂(ν ⊗ₘ κ) = ∫ y, M y * r y ∂ν := by
    conv_rhs => rw [← h1.map_eq]
    exact (integral_map measurable_fst.aemeasurable (hM.mul hr).aestronglyMeasurable).symm
  have h10 : ∫ p, M p.2 * r p.2 ∂(ν ⊗ₘ κ) = ∫ y, M y * r y ∂ν := by
    conv_rhs => rw [← h2.map_eq]
    exact (integral_map measurable_snd.aemeasurable (hM.mul hr).aestronglyMeasurable).symm
  have h11 := norm_integral_le_of_norm_le ((h7.add h8).const_mul (c * w)) h6
  rw [← h5, norm_smul, Real.norm_of_nonneg zero_le_two, integral_const_mul] at h11
  rw [integral_add' h7 h8, h9, h10] at h11
  rw [h3]
  linarith

omit [IsFiniteMeasure ν] [CompleteSpace H] in
 
theorem integral_withDensity_exp {ψ : E → ℝ} (hψ : Measurable ψ) (f : E → H) :
    ∫ y, f y ∂(ν.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) =
      ∫ y, Real.exp (ψ y) • f y ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul hψ.exp.ennreal_ofReal
    (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]



theorem norm_integral_drift_le (hκ : κ.IsReversible ν) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {ψ : E → ℝ} (hψ : Measurable ψ) {P : Measure E}
    (hP : P = ν.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) [IsFiniteMeasure P]
    (hM : Measurable M) (hMi : Integrable M P) (hc : ∀ y, ∀ᵐ z ∂(κ y), ‖Φ z - Φ y‖ ≤ c)
    (hw : ∀ y, ∀ᵐ z ∂(κ y), |ψ z - ψ y| ≤ w * M y ∧ |ψ z - ψ y| ≤ w * M z) :
    ‖∫ y, (∫ z, Φ z ∂(κ y) - Φ y) ∂P‖ ≤ c * w * ∫ y, M y ∂P := by
  have hint (f : E → ℝ) (hf : Integrable f P) : Integrable (fun y => f y * Real.exp (ψ y)) ν := by
    rw [hP, integrable_withDensity_iff hψ.exp.ennreal_ofReal
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top)] at hf
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using hf
  have h1 := norm_integral_smul_drift_le (r := fun y => Real.exp (ψ y)) (w := w) hκ hΦ hB hψ.exp
    (by simpa only [one_mul] using hint (fun _ => 1) (integrable_const _)) hM (hint M hMi) hc
    fun y => by
      filter_upwards [hw y] with z hz
      have h2 := abs_exp_sub_exp_le ((abs_sub_comm _ _).trans_le hz.1)
        ((abs_sub_comm _ _).trans_le hz.2)
      refine h2.trans_eq ?_
      ring
  have h3 : ∫ y, M y ∂P = ∫ y, M y * Real.exp (ψ y) ∂ν := by
    rw [hP, integral_withDensity_exp hψ]
    simp only [smul_eq_mul, mul_comm]
  rw [h3, hP, integral_withDensity_exp hψ]
  exact h1

end Reversible

end CovarianceLoss.Intervention
