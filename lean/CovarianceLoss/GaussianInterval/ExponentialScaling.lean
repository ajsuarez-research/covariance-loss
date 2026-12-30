import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Exponential
import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.RNDerivProd








namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

 
noncomputable def unitExponentials (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => expMeasure 1

instance isProbabilityMeasure_expMeasure_one : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

instance isProbabilityMeasure_unitExponentials (n : ℕ) :
    IsProbabilityMeasure (unitExponentials n) := by
  unfold unitExponentials
  infer_instance

theorem measurable_exponentialPDF_one : Measurable (exponentialPDF 1) :=
  (measurable_exponentialPDFReal 1).ennreal_ofReal

theorem expMeasure_one_eq : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl

 
theorem unitExponentials_eq (n : ℕ) :
    unitExponentials n = (volume : Measure (Fin n → ℝ)).withDensity
      fun e => ∏ j, exponentialPDF 1 (e j) := by
  have hp : SigmaFinite ((volume : Measure ℝ).withDensity (exponentialPDF 1)) := by
    rw [← expMeasure_one_eq]
    infer_instance
  have h := Measure.pi_withDensity (ν := fun _ : Fin n => (volume : Measure ℝ))
    (f := fun _ => exponentialPDF 1) (fun _ => measurable_exponentialPDF_one.aemeasurable)
  rw [unitExponentials, volume_pi]
  exact h

theorem measurable_prod_exponentialPDF (n : ℕ) :
    Measurable fun e : Fin n → ℝ => ∏ j, exponentialPDF 1 (e j) :=
  Finset.measurable_fun_prod _ fun j _ => measurable_exponentialPDF_one.comp (measurable_pi_apply j)

theorem lintegral_unitExponentials {n : ℕ} {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ e, F e ∂(unitExponentials n) = ∫⁻ e, (∏ j, exponentialPDF 1 (e j)) * F e := by
  rw [unitExponentials_eq,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_prod_exponentialPDF n) hF]
  rfl

theorem ae_pos_expMeasure : ∀ᵐ x ∂(expMeasure 1), 0 < x := by
  rw [expMeasure_one_eq, ae_withDensity_iff measurable_exponentialPDF_one]
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by
    simp [ae_iff]
  filter_upwards [h0] with x hx hpdf
  by_contra hcon
  exact hpdf (exponentialPDF_of_neg (lt_of_le_of_ne (not_lt.mp hcon) hx))

 
theorem ae_sum_pos {n : ℕ} (hn : 0 < n) : ∀ᵐ e ∂(unitExponentials n), 0 < ∑ j, e j := by
  have h : ∀ᵐ e ∂(unitExponentials n), ∀ j, 0 < e j := by
    rw [ae_all_iff]
    intro j
    have h1 := (measurePreserving_eval (fun _ : Fin n => expMeasure 1) j).quasiMeasurePreserving
    exact h1.ae ae_pos_expMeasure
  filter_upwards [h] with e he
  exact Finset.sum_pos (fun j _ => he j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

 
theorem lintegral_exp_neg_sum_mul {n k : ℕ} {H : (Fin n → ℝ) → ℝ≥0∞} (hH : Measurable H)
    (hom : ∀ c : ℝ, 0 < c → ∀ e, H (c • e) = ENNReal.ofReal c ^ k * H e) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ e, ENNReal.ofReal (Real.exp (-(s * ∑ j, e j))) * H e ∂(unitExponentials n) =
      ENNReal.ofReal (1 + s)⁻¹ ^ (n + k) * ∫⁻ e, H e ∂(unitExponentials n) := by
  have h1s : 0 < 1 + s := by linarith
  have hexp : Measurable fun e : Fin n → ℝ => ENNReal.ofReal (Real.exp (-(s * ∑ j, e j))) := by
    fun_prop
  set G : (Fin n → ℝ) → ℝ≥0∞ := fun e => (∏ j, exponentialPDF 1 (e j)) * H e with hG
  have hGm : Measurable G := (measurable_prod_exponentialPDF n).mul hH
  have hpt : ∀ x : ℝ, exponentialPDF 1 x * ENNReal.ofReal (Real.exp (-(s * x))) =
      exponentialPDF 1 ((1 + s) * x) := fun x => by
    rcases lt_or_ge x 0 with hx | hx
    · rw [exponentialPDF_of_neg hx, exponentialPDF_of_neg (mul_neg_of_pos_of_neg h1s hx), zero_mul]
    · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg (mul_nonneg h1s.le hx),
        ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
      congr 3
      ring
  have hprod : ∀ e : Fin n → ℝ, (∏ j, exponentialPDF 1 (e j)) *
      (ENNReal.ofReal (Real.exp (-(s * ∑ j, e j))) * H e) =
        ENNReal.ofReal (1 + s)⁻¹ ^ k * G ((1 + s) • e) := fun e => by
    have h1 : ENNReal.ofReal (Real.exp (-(s * ∑ j, e j))) =
        ∏ j, ENNReal.ofReal (Real.exp (-(s * e j))) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le, ← Real.exp_sum,
        Finset.mul_sum, Finset.sum_neg_distrib]
    have h2 : H e = ENNReal.ofReal (1 + s)⁻¹ ^ k * H ((1 + s) • e) := by
      rw [← hom _ (inv_pos.mpr h1s), smul_smul, inv_mul_cancel₀ h1s.ne', one_smul]
    rw [← mul_assoc, h1, ← Finset.prod_mul_distrib]
    simp only [hpt]
    rw [hG]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h2, ← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal (1 + s)⁻¹ ^ k)]
  have hscale : ∫⁻ e, G ((1 + s) • e) = ENNReal.ofReal (1 + s)⁻¹ ^ n * ∫⁻ e, G e := by
    have h1 := Measure.map_addHaar_smul (volume : Measure (Fin n → ℝ)) h1s.ne'
    rw [← lintegral_map hGm (measurable_const_smul (1 + s)), h1, lintegral_smul_measure,
      smul_eq_mul]
    congr 1
    rw [Module.finrank_fin_fun, abs_of_pos (by positivity), ← inv_pow,
      ENNReal.ofReal_pow (by positivity)]
  rw [lintegral_unitExponentials hH, lintegral_unitExponentials
    (F := fun e => ENNReal.ofReal (Real.exp (-(s * ∑ j, e j))) * H e) (hexp.mul hH)]
  simp only [hprod]
  have hGs : Measurable fun e : Fin n → ℝ => G ((1 + s) • e) :=
    hGm.comp (measurable_const_smul (1 + s))
  rw [lintegral_const_mul _ hGs, hscale, ← mul_assoc, ← pow_add, add_comm k n]

 
theorem lintegral_pow_mul_exp_neg (k : ℕ) {S : ℝ} (hS : 0 < S) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ k) * ENNReal.ofReal (Real.exp (-(s * S))) =
      ENNReal.ofReal (k.factorial) / ENNReal.ofReal S ^ (k + 1) := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hS
  have h2 : ∀ s ∈ Ioi (0 : ℝ), s ^ ((k : ℝ) + 1 - 1) * Real.exp (-(S * s)) =
      s ^ k * Real.exp (-(s * S)) := fun s _ => by
    rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm S s]
  rw [setIntegral_congr_fun measurableSet_Ioi h2, Real.Gamma_nat_eq_factorial,
    show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h1
  have hpos : (0 : ℝ) < (1 / S) ^ (k + 1) * k.factorial := by positivity
  have hint : IntegrableOn (fun s : ℝ => s ^ k * Real.exp (-(s * S))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [h1]; exact hpos.ne')
  have h3 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ k) * ENNReal.ofReal (Real.exp (-(s * S))) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ k * Real.exp (-(s * S))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun s hs => by
      rw [ENNReal.ofReal_mul (pow_nonneg (le_of_lt hs) k)]
  rw [h3, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs =>
      mul_nonneg (pow_nonneg (le_of_lt hs) k) (Real.exp_pos _).le)), h1,
    ← ENNReal.ofReal_pow hS.le, ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  rw [div_pow, one_pow]
  field_simp

end CovarianceLoss.GaussianInterval
