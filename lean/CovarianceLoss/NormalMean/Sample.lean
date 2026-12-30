import CovarianceLoss.NormalMean.IntervalLength
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.RNDerivProd


















open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Real Topology

namespace CovarianceLoss.NormalMean

 
noncomputable def normalSample (n : ℕ) (σ : ℝ≥0) (θ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal θ (σ ^ 2)

instance (n : ℕ) (σ : ℝ≥0) (θ : ℝ) : IsProbabilityMeasure (normalSample n σ θ) := by
  unfold normalSample
  infer_instance

 
noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

 
noncomputable def standardMean {n : ℕ} (σ : ℝ≥0) (x : Fin n → ℝ) : ℝ := √n * sampleMean x / σ

variable {n : ℕ} {σ : ℝ≥0}

@[fun_prop]
theorem measurable_sampleMean : Measurable (sampleMean (n := n)) := by
  unfold sampleMean
  fun_prop

@[fun_prop]
theorem measurable_standardMean : Measurable (standardMean (n := n) σ) := by
  unfold standardMean
  fun_prop

 
theorem gaussianReal_eq_withDensity (hσ : 0 < σ) (θ : ℝ) :
    gaussianReal θ (σ ^ 2) = (gaussianReal 0 (σ ^ 2)).withDensity
      fun y => ENNReal.ofReal (Real.exp (θ * y / σ ^ 2 - θ ^ 2 / (2 * σ ^ 2))) := by
  have hv : σ ^ 2 ≠ 0 := (pow_pos hσ 2).ne'
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext y
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal, gaussianPDFReal, mul_assoc (√(2 * π * ((σ ^ 2 : ℝ≥0) : ℝ)))⁻¹, ← Real.exp_add]
  congr 3
  push_cast
  field_simp
  ring



theorem shiftLaw_normalSample (hn : 0 < n) (hσ : 0 < σ) (θ : ℝ) :
    shiftLaw (normalSample n σ 0) (standardMean σ) (√n * θ / σ) = normalSample n σ θ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hprob : IsProbabilityMeasure ((gaussianReal 0 (σ ^ 2)).withDensity
      fun y => ENNReal.ofReal (Real.exp (θ * y / σ ^ 2 - θ ^ 2 / (2 * σ ^ 2)))) := by
    rw [← gaussianReal_eq_withDensity hσ θ]
    infer_instance
  have h1 := Measure.pi_withDensity (ν := fun _ : Fin n => gaussianReal 0 (σ ^ 2))
    (f := fun _ y => ENNReal.ofReal (Real.exp (θ * y / σ ^ 2 - θ ^ 2 / (2 * σ ^ 2))))
    fun _ => by fun_prop
  rw [normalSample, normalSample, gaussianReal_eq_withDensity hσ θ, h1, shiftLaw]
  congr 1
  funext x
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum,
    Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  congr 2
  have h2 : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
  have h3 : √n * θ / σ * standardMean σ x = θ * (∑ i, x i) / σ ^ 2 := by
    rw [standardMean, sampleMean, show √n * θ / σ * (√n * ((∑ i, x i) / n) / σ) =
      (√n * √n) * θ * (∑ i, x i) / (n * σ ^ 2) by field_simp, h2]
    field_simp
  have h4 : (√n * θ / σ) ^ 2 = n * θ ^ 2 / σ ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hn'.le]
  rw [h3, h4]
  field_simp

 
theorem map_standardMean (hn : 0 < n) (hσ : 0 < σ) :
    (normalSample n σ 0).map (standardMean σ) = gaussianReal 0 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  have heval (i : Fin n) : (normalSample n σ 0).map (fun x => x i) = gaussianReal 0 (σ ^ 2) :=
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 (σ ^ 2)) i).map_eq
  have hlaw (i : Fin n) : HasGaussianLaw (fun x : Fin n → ℝ => x i) (normalSample n σ 0) :=
    ⟨(measurable_pi_apply i).aemeasurable, by rw [heval i]; infer_instance⟩
  have hind : iIndepFun (fun i (x : Fin n → ℝ) => x i) (normalSample n σ 0) :=
    iIndepFun_pi (X := fun _ : Fin n => (id : ℝ → ℝ)) fun _ => aemeasurable_id
  have hsum := (hind.hasGaussianLaw_fun_sum hlaw).map_eq_gaussianReal
  have hint (i : Fin n) : Integrable (fun x : Fin n → ℝ => x i) (normalSample n σ 0) :=
    (hlaw i).integrable
  have hmean : ∫ x, ∑ i, x i ∂(normalSample n σ 0) = 0 := by
    rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := integral_map (μ := normalSample n σ 0) (φ := fun x : Fin n → ℝ => x i)
      (measurable_pi_apply i).aemeasurable (f := fun y : ℝ => y) (by fun_prop)
    rw [← h1, heval i, integral_id_gaussianReal]
  have hvar : Var[fun x : Fin n → ℝ => ∑ i, x i; normalSample n σ 0] = n * σ ^ 2 := by
    have h1 := variance_sum_pi (μ := fun _ : Fin n => gaussianReal 0 (σ ^ 2))
      (X := fun _ => (id : ℝ → ℝ)) fun _ => memLp_id_gaussianReal 2
    have h2 : (∑ i, fun x : Fin n → ℝ => id (x i)) = fun x : Fin n → ℝ => ∑ i, x i := by
      funext x
      simp
    rw [h2] at h1
    rw [normalSample, h1]
    simp
  rw [hmean, hvar] at hsum
  have h2 : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
  have hT : (standardMean σ : (Fin n → ℝ) → ℝ) =
      (fun y => (√n * σ)⁻¹ * y) ∘ fun x : Fin n → ℝ => ∑ i, x i := by
    funext x
    have h3 : √(n : ℝ) / n = (√n)⁻¹ := by
      rw [← h2, Real.sqrt_mul_self (Real.sqrt_nonneg _), div_mul_eq_div_div,
        div_self (Real.sqrt_pos.2 hn').ne', one_div]
    simp only [Function.comp_apply, standardMean, sampleMean]
    rw [mul_inv, ← h3]
    ring
  rw [hT, ← Measure.map_map (by fun_prop) (by fun_prop), hsum, gaussianReal_map_const_mul, mul_zero]
  congr 1
  rw [← NNReal.coe_inj]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity), inv_pow, mul_pow, Real.sq_sqrt hn'.le]
  exact inv_mul_cancel₀ (by positivity)

 
theorem exists_mean (hn : 0 < n) (hσ : 0 < σ) (h : ℝ) : ∃ θ : ℝ, h = √n * θ / σ := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  exact ⟨σ * h / √n, by field_simp⟩

 
theorem ae_normalSample (hn : 0 < n) (hσ : 0 < σ) {p : (Fin n → ℝ) → Prop}
    (h : ∀ᵐ x ∂(normalSample n σ 0), p x) (θ : ℝ) : ∀ᵐ x ∂(normalSample n σ θ), p x := by
  rw [← shiftLaw_normalSample hn hσ θ]
  exact (withDensity_absolutelyContinuous _ _).ae_le h

 
noncomputable def sampleRisk (n : ℕ) (σ : ℝ≥0) (δ : (Fin n → ℝ) → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((δ x - θ) ^ 2) ∂(normalSample n σ θ)

 
theorem sampleRisk_sampleMean (hn : 0 < n) (hσ : 0 < σ) (θ : ℝ) :
    sampleRisk n σ sampleMean θ = ENNReal.ofReal (σ ^ 2 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h1 (x : Fin n → ℝ) : (sampleMean x - θ) ^ 2 =
      σ ^ 2 / n * (√n * θ / σ - standardMean σ x) ^ 2 := by
    rw [standardMean, ← sub_div, ← mul_sub, div_pow, mul_pow, Real.sq_sqrt hn'.le]
    field_simp
    ring
  have h2 := map_shiftLaw (R₀ := normalSample n σ 0) (measurable_standardMean (σ := σ))
    (map_standardMean hn hσ) (√n * θ / σ)
  rw [shiftLaw_normalSample hn hσ] at h2
  have h3 : ∫⁻ x, ENNReal.ofReal ((√n * θ / σ - standardMean σ x) ^ 2) ∂(normalSample n σ θ) =
      1 := by
    rw [← lintegral_map (f := fun t : ℝ => ENNReal.ofReal ((√n * θ / σ - t) ^ 2)) (by fun_prop)
      (measurable_standardMean (σ := σ)), h2, lintegral_sub_sq_gaussianReal]
    simp
  simp only [sampleRisk, h1, ENNReal.ofReal_mul (show (0 : ℝ) ≤ σ ^ 2 / n by positivity)]
  rw [lintegral_const_mul _ (by fun_prop), h3, mul_one]



theorem ae_eq_sampleMean_of_sq_risk_le (hn : 0 < n) (hσ : 0 < σ) {δ : (Fin n → ℝ) → ℝ}
    (hδ : Measurable δ) (hrisk : ∀ θ : ℝ, sampleRisk n σ δ θ ≤ ENNReal.ofReal (σ ^ 2 / n)) (θ : ℝ) :
    ∀ᵐ x ∂(normalSample n σ θ), δ x = sampleMean x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  refine ae_normalSample hn hσ ?_ θ
  have h1 := ae_eq_of_sq_risk_le (R₀ := normalSample n σ 0) (Y := fun x => √n * δ x / σ)
    (measurable_standardMean (σ := σ)) (map_standardMean hn hσ) (by fun_prop)
    (ae_of_all _ fun h => by
      obtain ⟨θ', rfl⟩ := exists_mean hn hσ h
      have h2 (x : Fin n → ℝ) : (√n * δ x / σ - √n * θ' / σ) ^ 2 = n / σ ^ 2 * (δ x - θ') ^ 2 := by
        rw [← sub_div, ← mul_sub, div_pow, mul_pow, Real.sq_sqrt hn'.le]
        ring
      have h3 := hrisk θ'
      rw [sampleRisk] at h3
      rw [shiftLaw_normalSample hn hσ]
      simp only [h2, ENNReal.ofReal_mul (show (0 : ℝ) ≤ n / σ ^ 2 by positivity)]
      rw [lintegral_const_mul _ (by fun_prop)]
      refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      congr 1
      field_simp)
  filter_upwards [h1] with x hx
  rw [standardMean] at hx
  field_simp at hx
  exact hx



theorem sampleMean_admissible (hn : 0 < n) (hσ : 0 < σ) {δ : (Fin n → ℝ) → ℝ} (hδ : Measurable δ)
    (hrisk : ∀ θ : ℝ, sampleRisk n σ δ θ ≤ sampleRisk n σ sampleMean θ) (θ : ℝ) :
    sampleRisk n σ δ θ = sampleRisk n σ sampleMean θ := by
  have h1 := ae_eq_sampleMean_of_sq_risk_le hn hσ hδ
    (fun θ' => (hrisk θ').trans (sampleRisk_sampleMean hn hσ θ').le) θ
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with x hx
  rw [hx]




theorem interval_eq_sampleMean (hn : 0 < n) (hσ : 0 < σ) {C r : (Fin n → ℝ) → ℝ}
    (hC : Measurable C) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) {z : ℝ} (hz : 0 < z)
    (hcov : ∀ θ : ℝ, ENNReal.ofReal (2 * stdCDF z - 1) ≤ normalSample n σ θ {x | |C x - θ| ≤ r x})
    (hlen : ∀ θ : ℝ, ∫⁻ x, ENNReal.ofReal (r x) ∂(normalSample n σ θ) ≤
      ENNReal.ofReal (z * σ / √n)) (θ : ℝ) :
    ∀ᵐ x ∂(normalSample n σ θ), C x = sampleMean x ∧ r x = z * σ / √n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hk : 0 < √(n : ℝ) / σ := by positivity
  refine ae_normalSample hn hσ ?_ θ
  have h1 := interval_eq_of_coverage_of_length (R₀ := normalSample n σ 0) (z := z)
    (C := fun x => √n / σ * C x) (r := fun x => √n / σ * r x)
    (measurable_standardMean (σ := σ)) (map_standardMean hn hσ) (by fun_prop) (by fun_prop)
    (fun x => mul_nonneg hk.le (hr0 x)) hz (ae_of_all _ fun h => by
      obtain ⟨θ', rfl⟩ := exists_mean hn hσ h
      have h2 : {x : Fin n → ℝ | |√n / σ * C x - √n * θ' / σ| ≤ √n / σ * r x} =
          {x | |C x - θ'| ≤ r x} := by
        ext x
        simp only [mem_ofPred_eq]
        rw [show √n / σ * C x - √n * θ' / σ = √n / σ * (C x - θ') by ring, abs_mul, abs_of_pos hk]
        exact mul_le_mul_iff_right₀ hk
      rw [shiftLaw_normalSample hn hσ, h2]
      exact hcov θ') (ae_of_all _ fun h => by
      obtain ⟨θ', rfl⟩ := exists_mean hn hσ h
      rw [shiftLaw_normalSample hn hσ]
      simp only [ENNReal.ofReal_mul hk.le]
      rw [lintegral_const_mul _ (by fun_prop)]
      refine (mul_le_mul_right (hlen θ') _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul hk.le]
      congr 1
      field_simp)
  filter_upwards [h1] with x hx
  obtain ⟨h2, h3⟩ := hx
  rw [standardMean] at h2
  constructor
  · field_simp at h2
    exact h2
  · field_simp at h3 ⊢
    linarith

end CovarianceLoss.NormalMean
