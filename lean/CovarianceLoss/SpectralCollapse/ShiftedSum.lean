import Mathlib.Probability.Independence.InfinitePi
import CovarianceLoss.GaussianInterval.PrefixMartingale
import CovarianceLoss.SpectralCollapse.AntiConcentration











namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Finset CovarianceLoss.GaussianInterval
open scoped ENNReal

section Shift

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {b v r : ℝ}

 
theorem measureReal_abs_add_sum_le_of_indepFun {H : Ω → ℝ} (hH : Measurable H)
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hHX : IndepFun H (fun ω => ∑ i, X i ω) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hb : ∀ i ω, |X i ω| ≤ b) (hv : 0 < v) (hvar : ∑ i, Var[X i; μ] = v) (hr : 0 ≤ r) :
    μ.real {ω | |H ω + ∑ i, X i ω| ≤ r} ≤ (2 * r + 60 * b) / √v := by
  have hS : Measurable fun ω => ∑ i, X i ω := Finset.measurable_fun_sum _ fun i _ => hm i
  have h0 : 0 ≤ (2 * r + 60 * b) / √v :=
    measureReal_nonneg.trans (measureReal_abs_add_sum_le hm hind hmean hb hv hvar 0 hr)
  have hA : MeasurableSet {z : ℝ × ℝ | |z.1 + z.2| ≤ r} :=
    measurableSet_le (measurable_fst.add measurable_snd).norm measurable_const
  have h1 : μ {ω | |H ω + ∑ i, X i ω| ≤ r} =
      ((μ.map H).prod (μ.map fun ω => ∑ i, X i ω)) {z : ℝ × ℝ | |z.1 + z.2| ≤ r} := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hH.aemeasurable hS.aemeasurable).1 hHX,
      Measure.map_apply (hH.prodMk hS) hA]
    rfl
  have h2 (c : ℝ) : (μ.map fun ω => ∑ i, X i ω) (Prod.mk c ⁻¹' {z : ℝ × ℝ | |z.1 + z.2| ≤ r}) ≤
      ENNReal.ofReal ((2 * r + 60 * b) / √v) := by
    rw [Measure.map_apply hS (measurable_prodMk_left hA)]
    have h3 := measureReal_abs_add_sum_le hm hind hmean hb hv hvar c hr
    rw [measureReal_def] at h3
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) h0).2 h3
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal h0 ?_
  rw [h1, Measure.prod_apply hA]
  calc ∫⁻ c, (μ.map fun ω => ∑ i, X i ω) (Prod.mk c ⁻¹' {z : ℝ × ℝ | |z.1 + z.2| ≤ r}) ∂μ.map H
      ≤ ∫⁻ _, ENNReal.ofReal ((2 * r + 60 * b) / √v) ∂μ.map H := lintegral_mono h2
    _ = ENNReal.ofReal ((2 * r + 60 * b) / √v) := by simp

end Shift

section Sample

variable {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P] {k n : ℕ}
  {b v r : ℝ}

 
theorem infinitePi_real_abs_add_sum_le {h : (Fin k → E) → ℝ} (hh : Measurable h) {u : ℕ → E → ℝ}
    (hu : ∀ i, Measurable (u i)) (hmean : ∀ i, ∫ y, u i y ∂P = 0)
    (hb : ∀ i ∈ Ico k n, ∀ y, |u i y| ≤ b) (hv : 0 < v)
    (hvar : v ≤ ∑ i ∈ Ico k n, Var[u i; P]) (hr : 0 ≤ r) :
    (Measure.infinitePi fun _ : ℕ => P).real
      {ω | |h (samplePrefix k ω) + ∑ i ∈ Ico k n, u i (ω i)| ≤ r} ≤ (2 * r + 60 * b) / √v := by
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  have hcoord (i : ℕ) : MeasurePreserving (fun ω : ℕ → E => ω i) μ P :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
  have hind0 : iIndepFun (fun (i : ℕ) (ω : ℕ → E) => ω i) μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => id) fun _ => measurable_id
  have hind1 : iIndepFun (fun (i : ℕ) (ω : ℕ → E) => u i (ω i)) μ :=
    hind0.comp u hu
  have hind : iIndepFun (fun (i : Ico k n) (ω : ℕ → E) => u i (ω i)) μ :=
    hind1.precomp Subtype.val_injective
  have hsum (ω : ℕ → E) : ∑ i : Ico k n, u i (ω i) = ∑ i ∈ Ico k n, u i (ω i) :=
    sum_coe_sort (Ico k n) fun i => u i (ω i)
  have hpast : IndepFun (fun ω : ℕ → E => h (samplePrefix k ω))
      (fun ω => ∑ i : Ico k n, u i (ω i)) μ := by
    have h1 := hind0.indepFun_finset (range k) (Ico k n)
      (disjoint_left.2 fun i hi hi' => by
        have := mem_range.1 hi
        have := (mem_Ico.1 hi').1
        omega) fun i => measurable_pi_apply i
    refine h1.comp (φ := fun z : (range k → E) => h fun i : Fin k => z ⟨i, mem_range.2 i.2⟩)
      (ψ := fun z : (Ico k n → E) => ∑ i : Ico k n, u i (z i)) ?_ ?_
    · exact hh.comp (Measurable.of_eval fun i => measurable_pi_apply _)
    · exact Finset.measurable_fun_sum _ fun i _ => (hu i).comp (measurable_pi_apply i)
  have hVar (i : ℕ) : Var[fun ω : ℕ → E => u i (ω i); μ] = Var[u i; P] := by
    rw [← (hcoord i).map_eq, variance_map (hu i).aemeasurable (hcoord i).measurable.aemeasurable]
    rfl
  have hv' : 0 < ∑ i ∈ Ico k n, Var[u i; P] := hv.trans_le hvar
  have hne : (Ico k n).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty.1 hcon, sum_empty] at hv'
    exact lt_irrefl _ hv'
  have hb0 : 0 ≤ b := by
    obtain ⟨i, hi⟩ := hne
    obtain ⟨y⟩ : Nonempty E := P.nonempty_of_neZero
    exact (abs_nonneg _).trans (hb i hi y)
  have hmain := measureReal_abs_add_sum_le_of_indepFun (μ := μ)
    (X := fun (i : Ico k n) (ω : ℕ → E) => u i (ω i)) (b := b)
    (hh.comp (measurable_samplePrefix k)) (fun i => (hu i).comp (measurable_pi_apply (i : ℕ))) hind
    hpast (fun i => by
      have h1 := integral_map (μ := μ) (hcoord i).measurable.aemeasurable (f := u i)
        (hu i).aestronglyMeasurable
      rw [(hcoord i).map_eq, hmean] at h1
      exact h1.symm)
    (fun i ω => hb i i.2 _) hv'
    (by simp only [hVar]; exact sum_coe_sort (Ico k n) fun i => Var[u i; P]) hr
  simp only [hsum, Function.comp_apply] at hmain
  refine hmain.trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hv) (Real.sqrt_le_sqrt hvar)

 
theorem infinitePi_real_norm_add_sum_le {h : (Fin k → E) → ℂ} (hh : Measurable h) {f : E → ℂ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) (hmean : ∫ y, f y ∂P = 0) {c : ℕ → ℂ}
    (hb : ∀ i ∈ Ico k n, ‖c i‖ * B ≤ b) (hv : 0 < v)
    (hvar : v ≤ (∑ i ∈ Ico k n, ‖c i‖ ^ 2) * ∫ y, ‖f y‖ ^ 2 ∂P) (hr : 0 ≤ r) :
    (Measure.infinitePi fun _ : ℕ => P).real
      {ω | ‖h (samplePrefix k ω) + ∑ i ∈ Ico k n, c i * f (ω i)‖ ≤ r} ≤
        (2 * r + 60 * b) / √(v / 2) := by
  have hbound (i : ℕ) (y : E) : ‖c i * f y‖ ≤ ‖c i‖ * B := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)
  have hcf (i : ℕ) : Measurable fun y => c i * f y := measurable_const.mul hf
  have hint (i : ℕ) : Integrable (fun y => c i * f y) P :=
    Integrable.of_bound (hcf i).aestronglyMeasurable _ (ae_of_all _ (hbound i))
  have hzero (i : ℕ) : ∫ y, c i * f y ∂P = 0 := by
    rw [integral_const_mul, hmean, mul_zero]
  have hre0 (i : ℕ) : ∫ y, (c i * f y).re ∂P = 0 := by
    have h1 := integral_re (𝕜 := ℂ) (hint i)
    simp only [RCLike.re_eq_complex_re] at h1
    rw [h1, hzero, Complex.zero_re]
  have him0 (i : ℕ) : ∫ y, (c i * f y).im ∂P = 0 := by
    have h1 := integral_im (𝕜 := ℂ) (hint i)
    simp only [RCLike.im_eq_complex_im] at h1
    rw [h1, hzero, Complex.zero_im]
  have hrem (i : ℕ) : Measurable fun y => (c i * f y).re := Complex.measurable_re.comp (hcf i)
  have himm (i : ℕ) : Measurable fun y => (c i * f y).im := Complex.measurable_im.comp (hcf i)
  have hsplit (i : ℕ) : Var[fun y => (c i * f y).re; P] + Var[fun y => (c i * f y).im; P] =
      ‖c i‖ ^ 2 * ∫ y, ‖f y‖ ^ 2 ∂P := by
    have h1 : Integrable (fun y => (c i * f y).re ^ 2) P :=
      Integrable.of_bound ((hrem i).pow_const 2).aestronglyMeasurable ((‖c i‖ * B) ^ 2)
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((Complex.abs_re_le_norm _).trans (hbound i y)) 2)
    have h2 : Integrable (fun y => (c i * f y).im ^ 2) P :=
      Integrable.of_bound ((himm i).pow_const 2).aestronglyMeasurable ((‖c i‖ * B) ^ 2)
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((Complex.abs_im_le_norm _).trans (hbound i y)) 2)
    rw [variance_of_integral_eq_zero (hrem i).aemeasurable (hre0 i),
      variance_of_integral_eq_zero (himm i).aemeasurable (him0 i), ← integral_add h1 h2,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change (c i * f y).re ^ 2 + (c i * f y).im ^ 2 = ‖c i‖ ^ 2 * ‖f y‖ ^ 2
    rw [← mul_pow, ← norm_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have htotal : v ≤ ∑ i ∈ Ico k n, Var[fun y => (c i * f y).re; P] +
      ∑ i ∈ Ico k n, Var[fun y => (c i * f y).im; P] := by
    rw [← sum_add_distrib]
    simp only [hsplit]
    rwa [← sum_mul]
  rcases le_total (v / 2) (∑ i ∈ Ico k n, Var[fun y => (c i * f y).re; P]) with hcase | hcase
  · refine le_trans (measureReal_mono fun ω hω => ?_)
      (infinitePi_real_abs_add_sum_le P (Complex.measurable_re.comp hh) hrem hre0
        (fun i hi y => (Complex.abs_re_le_norm _).trans ((hbound i y).trans (hb i hi)))
        (by positivity) hcase hr)
    have h1 := (Complex.abs_re_le_norm _).trans (Set.mem_ofPred_eq ▸ hω)
    rw [Complex.add_re, Complex.re_sum] at h1
    exact h1
  · refine le_trans (measureReal_mono fun ω hω => ?_)
      (infinitePi_real_abs_add_sum_le P (Complex.measurable_im.comp hh) himm him0
        (fun i hi y => (Complex.abs_im_le_norm _).trans ((hbound i y).trans (hb i hi)))
        (by positivity) (by linarith) hr)
    have h1 := (Complex.abs_im_le_norm _).trans (Set.mem_ofPred_eq ▸ hω)
    rw [Complex.add_im, Complex.im_sum] at h1
    exact h1

end Sample

end CovarianceLoss.SpectralCollapse
