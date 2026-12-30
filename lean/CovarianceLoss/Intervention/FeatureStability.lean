import CovarianceLoss.ContinuationLimit.RuleLimit
import CovarianceLoss.GaussianInterval.PairedQuantile
import CovarianceLoss.Intervention.DeficitTrace
import CovarianceLoss.QuadraticTransport
import CovarianceLoss.SpectralCollapse.RadiusMoment
import CovarianceLoss.TraceClass.ExactLoss











namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.ContinuationLimit
open scoped Topology ENNReal

universe u

section Line

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {U V : Ω → ℝ}

 
theorem wassersteinTwo_map_map_le (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫ ω, (U ω - V ω) ^ 2 ∂μ ≤ c ^ 2) :
    wassersteinTwo (μ.map U) (μ.map V) ≤ ENNReal.ofReal c := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 ?_
  rw [wassersteinTwo_sq, ← ENNReal.ofReal_pow hc]
  refine (quadraticTransportSq_upper hU hV).trans (ENNReal.ofReal_le_ofReal ?_)
  simpa only [Real.norm_eq_abs, sq_abs] using h

 
theorem abs_sqrt_variance_sub_le (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ᵐ ω ∂μ, |U ω - V ω| ≤ ε) : |√Var[U; μ] - √Var[V; μ]| ≤ ε := by
  have h0 {W : Ω → ℝ} (hW : MemLp W 2 μ) :
      √Var[W; μ] = (eLpNorm (fun ω => W ω - ∫ z, W z ∂μ) 2 μ).toReal := by
    have h1 := integral_sq_eq (hW.sub (memLp_const (∫ z, W z ∂μ)))
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] at h1
    rw [variance_eq_integral hW.aestronglyMeasurable.aemeasurable, h1,
      Real.sqrt_sq ENNReal.toReal_nonneg]
    rfl
  have h2 := reverse_triangle_sq (hV.sub (memLp_const (∫ z, V z ∂μ)))
    (hU.sub (memLp_const (∫ z, U z ∂μ)))
  simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] at h2
  have h3 : ∫ ω, (V ω - ∫ z, V z ∂μ - (U ω - ∫ z, U z ∂μ)) ^ 2 ∂μ ≤ ε ^ 2 := by
    have h4 := variance_eq_integral (hV.sub hU).aestronglyMeasurable.aemeasurable
    have h5 : ∫ ω, (V - U) ω ∂μ = ∫ z, V z ∂μ - ∫ z, U z ∂μ :=
      integral_sub (hV.integrable one_le_two) (hU.integrable one_le_two)
    rw [h5] at h4
    have h6 : ∫ ω, (V ω - ∫ z, V z ∂μ - (U ω - ∫ z, U z ∂μ)) ^ 2 ∂μ = Var[V - U; μ] := by
      rw [h4]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [Pi.sub_apply]
      ring
    rw [h6]
    refine (variance_le_expectation_sq (hV.sub hU).aestronglyMeasurable).trans ?_
    have h7 : ∫ ω, ((V - U) ^ 2) ω ∂μ ≤ ∫ _, ε ^ 2 ∂μ := by
      refine integral_mono_ae (hV.sub hU).integrable_sq (integrable_const _) ?_
      filter_upwards [h] with ω hω
      rw [Pi.pow_apply, Pi.sub_apply, ← sq_abs, abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    rw [integral_const, probReal_univ, one_smul] at h7
    exact h7
  rw [h0 hU, h0 hV]
  exact abs_le_of_sq_le_sq (h2.trans h3) hε

 
theorem wassersteinTwo_gaussianReal_le {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    wassersteinTwo (gaussianReal 0 v.toNNReal) (gaussianReal 0 w.toNNReal) ≤
      ENNReal.ofReal |√v - √w| := by
  have h1 {c : ℝ} (hc : 0 ≤ c) :
      gaussianReal 0 c.toNNReal = (gaussianReal 0 1).map fun z => √c * z := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ hc]
    exact (Real.sq_sqrt hc).symm
  have h2 (c : ℝ) : MemLp (fun z : ℝ => √c * z) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).const_mul _
  rw [h1 hv, h1 hw]
  refine wassersteinTwo_map_map_le (h2 v) (h2 w) (abs_nonneg _) (le_of_eq ?_)
  have h3 : ∫ z, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h4 := variance_eq_integral (μ := gaussianReal 0 1) (X := fun z : ℝ => z)
      measurable_id.aemeasurable
    rw [integral_id_gaussianReal, variance_fun_id_gaussianReal] at h4
    simpa using h4.symm
  simp only [← sub_mul, mul_pow]
  rw [integral_const_mul, h3, mul_one, sq_abs]

end Line

section Rule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {f g : E → ℝ}



theorem integral_sq_scaledError_le (ha : 0 < a) (hf : Measurable f) {ε : ℝ} (hε : ∀ y, |f y| ≤ ε)
    (n : ℕ) (x : Fin n → E) :
    ∫ y, (√n * (R.terminalFeature f n x y - ∫ z, f z ∂(R.opinion n x))) ^ 2
        ∂(continuation (R.future n) x) ≤ ε ^ 2 * (n * ∑' i : ℕ, ((a + n + i + 1) ^ 2)⁻¹) := by
  have hL : MemLp f 2 (R.opinion n x) := memLp_two_of_abs_le hf hε
  have h1 := integral_sq_terminalFeature_sub_le R ha n x hf.stronglyMeasurable hL
  simp only [Real.norm_eq_abs, sq_abs] at h1
  rw [← variance_eq_integral hf.aemeasurable] at h1
  have h2 : Var[f; R.opinion n x] ≤ ε ^ 2 := GaussianInterval.variance_le_sq_of_abs_le hf hε
  have h3 := (SpectralCollapse.tsum_inv_sq_bounds (b := a + n) (by positivity)).2.1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [mul_pow, Real.sq_sqrt hn]
  rw [integral_const_mul]
  calc (n : ℝ) * _ ≤ n * (Var[f; R.opinion n x] / (a + n + 1)) := mul_le_mul_of_nonneg_left h1 hn
    _ ≤ n * (ε ^ 2 * (a + n + 1)⁻¹) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) hn
    _ ≤ n * (ε ^ 2 * ∑' i : ℕ, ((a + n + i + 1) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg ε)) hn
    _ = ε ^ 2 * (n * ∑' i : ℕ, ((a + n + i + 1) ^ 2)⁻¹) := by ring

 
theorem mul_tsum_inv_sq_le_one (ha : 0 < a) (n : ℕ) :
    (n : ℝ) * ∑' i : ℕ, ((a + n + i + 1) ^ 2)⁻¹ ≤ 1 := by
  have h1 := (SpectralCollapse.tsum_inv_sq_bounds (b := a + n) (by positivity)).2.2
  refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)).trans ?_
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  linarith

 
theorem memLp_scaledError (ha : 0 < a) (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) (n : ℕ)
    (x : Fin n → E) :
    MemLp (fun y => √n * (R.terminalFeature f n x y - ∫ z, f z ∂(R.opinion n x))) 2
      (continuation (R.future n) x) :=
  ((TraceClass.memLp_terminalFeature R ha n x hf.stronglyMeasurable
    (memLp_two_of_abs_le hf hB)).sub (memLp_const _)).const_mul _



theorem wassersteinTwo_errorLaw_le (ha : 0 < a) (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) {ε : ℝ} (hε : ∀ y, |f y - g y| ≤ ε) (n : ℕ)
    (x : Fin n → E) :
    wassersteinTwo (errorLaw R f n n x) (errorLaw R g n n x) ≤ ENNReal.ofReal ε := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε (Classical.arbitrary E))
  have hi {h : E → ℝ} (hh : Measurable h) {D : ℝ} (hD : ∀ y, |h y| ≤ D) (k : ℕ)
      (z : History (Fin n → E) E k) : Integrable h (R.future n k z) := integrable_of_abs_le hh hD
  refine wassersteinTwo_map_map_le (memLp_scaledError R ha hf hB n x)
    (memLp_scaledError R ha hg hC n x) hε0 ?_
  have h1 : ∀ᵐ y ∂(continuation (R.future n) x),
      (√n * (R.terminalFeature f n x y - ∫ z, f z ∂(R.opinion n x)) -
        √n * (R.terminalFeature g n x y - ∫ z, g z ∂(R.opinion n x))) ^ 2 =
          (√n * (R.terminalFeature (fun z => f z - g z) n x y -
            ∫ z, (f z - g z) ∂(R.opinion n x))) ^ 2 := by
    filter_upwards [R.tendsto_terminalFeature ha n x hf.stronglyMeasurable
      (integrable_of_abs_le hf hB), R.tendsto_terminalFeature ha n x hg.stronglyMeasurable
      (integrable_of_abs_le hg hC), R.tendsto_terminalFeature ha n x (hf.sub hg).stronglyMeasurable
      (integrable_of_abs_le (hf.sub hg) hε)] with y h2 h3 h4
    have h5 := tendsto_nhds_unique h4 ((h2.sub h3).congr fun k =>
      (integral_sub (hi hf hB k _) (hi hg hC k _)).symm)
    have h6 := integral_sub (integrable_of_abs_le (q := R.opinion n x) hf hB)
      (integrable_of_abs_le hg hC)
    change R.terminalFeature (fun z => f z - g z) n x y = _ at h5
    rw [h5, h6]
    ring
  rw [integral_congr_ae h1]
  refine (integral_sq_scaledError_le R ha (hf.sub hg) hε n x).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_tsum_inv_sq_le_one ha n) (sq_nonneg ε)).trans_eq (mul_one _)

end Rule

end CovarianceLoss.Intervention
