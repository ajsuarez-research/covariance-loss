import CovarianceLoss.Intervention.StickBerryEsseen
import CovarianceLoss.ZeroLossLaw













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.GaussianInterval
open CovarianceLoss.Dirichlet
open CovarianceLoss.JointPath
open scoped ENNReal

section Scale

 
theorem stdCDF_div_sub_le {τ : ℝ} (hτ : 0 < τ) {x y : ℝ} (h : x ≤ y) :
    stdCDF (y / τ) - stdCDF (x / τ) ≤ τ⁻¹ * (y - x) := by
  refine (stdCDF_sub_le (div_le_div_of_nonneg_right h hτ.le)).trans (le_of_eq ?_)
  ring



theorem abs_stdCDF_div_sqrt_sub_div_sqrt_le {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (x : ℝ) :
    |stdCDF (x / √v) - stdCDF (x / √w)| ≤ |v - w| / min v w := by
  have h := abs_stdCDF_mul_sub_mul_le (inv_pos.2 (Real.sqrt_pos.2 hv))
    (inv_pos.2 (Real.sqrt_pos.2 hw)) x
  rw [inv_pow, inv_pow, Real.sq_sqrt hv.le, Real.sq_sqrt hw.le, inv_mul_eq_div,
    inv_mul_eq_div] at h
  refine h.trans (le_of_eq ?_)
  rcases le_total v w with hvw | hvw
  · rw [min_eq_left hvw, min_eq_right (inv_anti₀ hv hvw), abs_sub_comm v,
      abs_of_nonneg (sub_nonneg.2 hvw), abs_of_nonneg (sub_nonneg.2 (inv_anti₀ hv hvw))]
    field_simp
  · rw [min_eq_right hvw, min_eq_left (inv_anti₀ hw hvw), abs_of_nonneg (sub_nonneg.2 hvw),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (inv_anti₀ hw hvw))]
    field_simp

variable {ν : Measure ℝ} {G : ℝ → ℝ} {δ : ℝ}

 
theorem KolmogorovBound.of_map_affine {r : ℝ} (hr : 0 < r) (q : ℝ)
    (h : KolmogorovBound (ν.map fun u => r * (u - q)) G δ) :
    KolmogorovBound ν (fun c => G (r * (c - q))) δ := by
  intro c
  have h1 := h (r * (c - q))
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic] at h1
  have h2 : (fun u : ℝ => r * (u - q)) ⁻¹' Iic (r * (c - q)) = Iic c := by
    ext u
    simp only [mem_preimage, mem_Iic, mul_le_mul_iff_right₀ hr, sub_le_sub_iff_right]
  rwa [h2] at h1

 
theorem KolmogorovBound.map_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → ℝ}
    (hU : Measurable U) {r : ℝ} (hr : 0 < r) (h : KolmogorovBound (μ.map U) G δ) :
    KolmogorovBound (μ.map fun ω => r * U ω) (fun x => G (x / r)) δ := by
  intro x
  have h1 := h (x / r)
  rw [map_measureReal_apply hU measurableSet_Iic] at h1
  rw [map_measureReal_apply (hU.const_mul r) measurableSet_Iic]
  have h2 : (fun ω => r * U ω) ⁻¹' Iic x = U ⁻¹' Iic (x / r) := by
    ext ω
    simp only [mem_preimage, mem_Iic, le_div_iff₀ hr, mul_comm]
  rwa [h2]

end Scale

section Stick

variable {E : Type*} [MeasurableSpace E] {f : E → ℝ} {B a : ℝ}




theorem kolmogorovBound_stickLaw_sqrt (ha : 0 < a) {n : ℕ} (hn : 0 < n)
    (q : Measure E) [IsProbabilityMeasure q] (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (hv : 0 < Var[f; q]) :
    KolmogorovBound ((stickLaw (a + n) (by positivity) q).map fun p : ProbabilityMeasure E =>
        √n * (∫ y, f y ∂(p : Measure E) - ∫ y, f y ∂q))
      (fun x => stdCDF (x / √Var[f; q])) ((420 * B / √Var[f; q] + 212 + a) / √n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have han : 0 < a + n := by positivity
  have hB0 : 0 ≤ B := by
    obtain ⟨y⟩ := q.nonempty_of_neZero
    exact (abs_nonneg _).trans (hB y)
  have hσ : 0 < √Var[f; q] := Real.sqrt_pos.2 hv
  have h1 := (kolmogorovBound_stickLaw han q hf hB hv).map_mul
    ((measurable_integral_probabilityMeasure hf).sub_const _) hs
  refine (h1.trans (δ' := a / n) fun x => ?_).mono ?_
  · have h2 := abs_stdCDF_mul_sub_mul_le (Real.sqrt_pos.2 (div_pos han hn')) one_pos
      (x / √Var[f; q])
    have h3 : √((a + n) / n) * (x / √Var[f; q]) = √(a + n) * (x / √n) / √Var[f; q] := by
      rw [Real.sqrt_div han.le]
      ring
    have h4 : (1 : ℝ) ≤ (a + n) / n := (one_le_div hn').2 (by linarith)
    rw [h3, one_mul, one_pow, Real.sq_sqrt (div_nonneg han.le hn'.le), min_eq_right h4, div_one,
      abs_of_nonneg (sub_nonneg.2 h4)] at h2
    refine h2.trans (le_of_eq ?_)
    rw [add_div, div_self hn'.ne', add_sub_cancel_right]
  · have h2 : (420 * B / √Var[f; q] + 212) / √(a + n) ≤ (420 * B / √Var[f; q] + 212) / √n :=
      div_le_div_of_nonneg_left (by positivity) hs (Real.sqrt_le_sqrt (by linarith))
    have h3 : a / n ≤ a / √n := by
      refine div_le_div_of_nonneg_left ha.le hs ?_
      rw [Real.sqrt_le_left hn'.le]
      have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    rw [add_div _ a]
    exact add_le_add h2 h3

end Stick

section Terminal

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a B : ℝ}
  (R : HarmonicRule E a) {f : E → ℝ}



theorem quadraticTransportSq_terminalLaw_le (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) (x : Fin n → E) :
    quadraticTransportSq
        ((R.terminalLaw f n x).map fun u => √n * (u - ∫ y, f y ∂(R.opinion n x)))
        ((stickLaw (a + n) (by positivity) (R.opinion n x)).map fun p : ProbabilityMeasure E =>
          √n * (∫ y, f y ∂(p : Measure E) - ∫ y, f y ∂(R.opinion n x))) ≤
      ENNReal.ofReal (R.featureLoss f n x) := by
  have hL : MemLp f 2 (R.opinion n x) :=
    MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  obtain ⟨h1, h2, -⟩ := R.observed_transport ha n x hf.stronglyMeasurable hL
  rw [Real.sq_sqrt ENNReal.toReal_nonneg] at h2
  rw [R.terminalLaw_eq_terminalFeature ha hf hB n x, Measure.map_map (by fun_prop)
    (R.stronglyMeasurable_terminalFeature hf.stronglyMeasurable n x).measurable]
  have h3 := ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_toReal h1] at h3
  exact h3




theorem kolmogorovBound_terminalLaw (ha : 0 < a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {n : ℕ}
    (hn : 0 < n) (x : Fin n → E) (hv : 0 < Var[f; R.opinion n x]) {e t : ℝ}
    (he : R.featureLoss f n x ≤ e) (he0 : 0 ≤ e) (ht : 0 < t) :
    KolmogorovBound (R.terminalLaw f n x)
      (fun c => stdCDF (√n * (c - ∫ y, f y ∂(R.opinion n x)) / √Var[f; R.opinion n x]))
      ((420 * B / √Var[f; R.opinion n x] + 212 + a) / √n +
        (√Var[f; R.opinion n x])⁻¹ * t + e / t ^ 2) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  refine KolmogorovBound.of_map_affine hs (∫ y, f y ∂(R.opinion n x))
    (G := fun x' => stdCDF (x' / √Var[f; R.opinion n x])) ?_
  exact KolmogorovBound.of_transport he0
    ((quadraticTransportSq_terminalLaw_le R ha hf hB n x).trans (ENNReal.ofReal_le_ofReal he))
    (fun _ _ h => stdCDF_div_sub_le (Real.sqrt_pos.2 hv) h)
    (kolmogorovBound_stickLaw_sqrt ha hn (R.opinion n x) hf hB hv) ht

end Terminal

end CovarianceLoss.Intervention
