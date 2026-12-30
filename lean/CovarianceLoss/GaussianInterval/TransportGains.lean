import Probability.Transport
import CovarianceLoss.TransportDef
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod














namespace CovarianceLoss.GaussianInterval

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

section Rearrangement

variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

 
theorem half_max_add_half_min :
    (2⁻¹ : ℝ≥0∞) • (μ.prod μ).map (fun p => max p.1 p.2) +
      (2⁻¹ : ℝ≥0∞) • (μ.prod μ).map (fun p => min p.1 p.2) = μ := by
  have hM : Measurable fun p : ℝ × ℝ => max p.1 p.2 := measurable_fst.max measurable_snd
  have hm : Measurable fun p : ℝ × ℝ => min p.1 p.2 := measurable_fst.min measurable_snd
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_map hg hM,
    lintegral_map hg hm, smul_eq_mul, smul_eq_mul, ← mul_add,
    ← lintegral_add_left (f := fun p : ℝ × ℝ => g (max p.1 p.2)) (hg.comp hM)]
  have h1 (p : ℝ × ℝ) : g (max p.1 p.2) + g (min p.1 p.2) = g p.1 + g p.2 := by
    rcases le_total p.1 p.2 with h | h
    · rw [max_eq_right h, min_eq_left h, add_comm]
    · rw [max_eq_left h, min_eq_right h]
  simp only [h1]
  rw [lintegral_add_left (f := fun p : ℝ × ℝ => g p.1) (hg.comp measurable_fst)]
  have h2 : ∫⁻ p, g p.1 ∂(μ.prod μ) = ∫⁻ u, g u ∂μ := by
    rw [← lintegral_map hg measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have h3 : ∫⁻ p, g p.2 ∂(μ.prod μ) = ∫⁻ u, g u ∂μ := by
    rw [← lintegral_map hg measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  rw [h2, h3, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_mul]

 
theorem integral_abs_sub_mean_le {m : ℝ} (h : MemLp id 2 μ) (hm : ∫ u, u ∂μ = m) :
    ∫ u, |u - m| ∂μ ≤ ∫ p, |p.1 - p.2| ∂(μ.prod μ) := by
  have h1 : Integrable (fun u : ℝ => u) μ := h.integrable (by norm_num)
  have h2 : Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) (μ.prod μ) :=
    ((h1.comp_fst μ).sub (h1.comp_snd μ)).abs
  rw [integral_prod _ h2]
  refine integral_mono ((h1.sub (integrable_const m)).abs) h2.integral_prod_left fun u => ?_
  have h3 : u - m = ∫ v, (u - v) ∂μ := by
    rw [integral_sub (integrable_const u) h1, hm, integral_const, probReal_univ, one_smul]
  simp only
  rw [h3]
  exact abs_integral_le_integral_abs



theorem quadraticTransportSq_le_of_common_mean (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) {m : ℝ}
    (hμm : ∫ u, u ∂μ = m) (hνm : ∫ v, v ∂ν = m) :
    quadraticTransportSq μ ν ≤ ENNReal.ofReal (∫ u, (u - m) ^ 2 ∂μ + ∫ v, (v - m) ^ 2 ∂ν -
      1 / 2 * ((∫ u, |u - m| ∂μ) * ∫ v, |v - m| ∂ν)) := by
  let F : (ℝ × ℝ) × ℝ × ℝ → ℝ × ℝ := fun w => (max w.1.1 w.1.2, max w.2.1 w.2.2)
  let G : (ℝ × ℝ) × ℝ × ℝ → ℝ × ℝ := fun w => (min w.1.1 w.1.2, min w.2.1 w.2.2)
  have hF : Measurable F := by fun_prop
  have hG : Measurable G := by fun_prop
  set P := (μ.prod μ).prod (ν.prod ν) with hP
  set π : Measure (ℝ × ℝ) := (2⁻¹ : ℝ≥0∞) • P.map F + (2⁻¹ : ℝ≥0∞) • P.map G with hπ
  have hM : Measurable fun p : ℝ × ℝ => max p.1 p.2 := measurable_fst.max measurable_snd
  have hN : Measurable fun p : ℝ × ℝ => min p.1 p.2 := measurable_fst.min measurable_snd
  have h1 : π.map Prod.fst = μ := by
    rw [hπ, Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_map measurable_fst hF,
      Measure.map_map measurable_fst hG]
    have h2 : P.map (Prod.fst ∘ F) = (μ.prod μ).map fun p => max p.1 p.2 := by
      rw [show Prod.fst ∘ F = (fun p : ℝ × ℝ => max p.1 p.2) ∘ Prod.fst from rfl,
        ← Measure.map_map hM measurable_fst, hP, Measure.map_fst_prod, measure_univ, one_smul]
    have h3 : P.map (Prod.fst ∘ G) = (μ.prod μ).map fun p => min p.1 p.2 := by
      rw [show Prod.fst ∘ G = (fun p : ℝ × ℝ => min p.1 p.2) ∘ Prod.fst from rfl,
        ← Measure.map_map hN measurable_fst, hP, Measure.map_fst_prod, measure_univ, one_smul]
    rw [h2, h3, half_max_add_half_min]
  have h4 : π.map Prod.snd = ν := by
    rw [hπ, Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_map measurable_snd hF,
      Measure.map_map measurable_snd hG]
    have h2 : P.map (Prod.snd ∘ F) = (ν.prod ν).map fun p => max p.1 p.2 := by
      rw [show Prod.snd ∘ F = (fun p : ℝ × ℝ => max p.1 p.2) ∘ Prod.snd from rfl,
        ← Measure.map_map hM measurable_snd, hP, Measure.map_snd_prod, measure_univ, one_smul]
    have h3 : P.map (Prod.snd ∘ G) = (ν.prod ν).map fun p => min p.1 p.2 := by
      rw [show Prod.snd ∘ G = (fun p : ℝ × ℝ => min p.1 p.2) ∘ Prod.snd from rfl,
        ← Measure.map_map hN measurable_snd, hP, Measure.map_snd_prod, measure_univ, one_smul]
    rw [h2, h3, half_max_add_half_min]
  have hπ1 : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have h5 : π.map Prod.fst Set.univ = 1 := by rw [h1, measure_univ]
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h5
  refine (iInf_le_of_le π (iInf_le_of_le hπ1 (iInf_le_of_le h1 (iInf_le _ h4)))).trans ?_
  have hc : Measurable fun z : ℝ × ℝ => edist z.1 z.2 ^ 2 :=
    (measurable_fst.edist measurable_snd).pow_const 2
  have hed (u v : ℝ) : edist u v ^ 2 = ENNReal.ofReal ((u - v) ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using Agreement.Probability.edist_sq_eq_ofReal u v
  have hU : Integrable (fun u : ℝ => u - m) μ :=
    (hμ.integrable (by norm_num)).sub (integrable_const m)
  have hV : Integrable (fun v : ℝ => v - m) ν :=
    (hν.integrable (by norm_num)).sub (integrable_const m)
  have hU2 : Integrable (fun u : ℝ => (u - m) ^ 2) μ := (hμ.sub (memLp_const m)).integrable_sq
  have hV2 : Integrable (fun v : ℝ => (v - m) ^ 2) ν := (hν.sub (memLp_const m)).integrable_sq
  let a₁ : ℝ × ℝ → ℝ := fun p => (p.1 - m) ^ 2 + (p.2 - m) ^ 2
  let s₁ : ℝ × ℝ → ℝ := fun p => (p.1 - m) + (p.2 - m)
  let d₁ : ℝ × ℝ → ℝ := fun p => |p.1 - p.2|
  have hfst {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (g : ℝ → ℝ) :
      ∫ p, g p.1 ∂(ρ.prod ρ) = ∫ u, g u ∂ρ := by
    rw [integral_fun_fst, probReal_univ, one_smul]
  have hsnd {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (g : ℝ → ℝ) :
      ∫ p, g p.2 ∂(ρ.prod ρ) = ∫ u, g u ∂ρ := by
    rw [integral_fun_snd, probReal_univ, one_smul]
  have ha {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (h : Integrable (fun u : ℝ => (u - m) ^ 2) ρ) :
      Integrable a₁ (ρ.prod ρ) ∧ ∫ p, a₁ p ∂(ρ.prod ρ) = 2 * ∫ u, (u - m) ^ 2 ∂ρ := by
    refine ⟨(h.comp_fst ρ).add (h.comp_snd ρ), ?_⟩
    rw [integral_add (h.comp_fst ρ) (h.comp_snd ρ), hfst fun u => (u - m) ^ 2,
      hsnd fun u => (u - m) ^ 2]
    ring
  have hs {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (h : Integrable (fun u : ℝ => u - m) ρ) :
      Integrable s₁ (ρ.prod ρ) ∧ Integrable d₁ (ρ.prod ρ) := by
    refine ⟨(h.comp_fst ρ).add (h.comp_snd ρ), ?_⟩
    refine (((h.comp_fst ρ).sub (h.comp_snd ρ)).abs).congr (ae_of_all _ fun p => ?_)
    simp only [d₁, Pi.sub_apply, sub_sub_sub_cancel_right]
  have hs0 : ∫ p, s₁ p ∂(μ.prod μ) = 0 := by
    have h5 : ∫ u, (u - m) ∂μ = 0 := by
      have h6 : Integrable (fun u : ℝ => u) μ := hμ.integrable (by norm_num)
      rw [integral_sub h6 (integrable_const m), integral_const, probReal_univ, one_smul]
      exact sub_eq_zero.2 hμm
    rw [integral_add (hU.comp_fst μ) (hU.comp_snd μ), hfst fun u => u - m, hsnd fun u => u - m,
      h5, add_zero]
  have key (w : (ℝ × ℝ) × ℝ × ℝ) : ((F w).1 - (F w).2) ^ 2 + ((G w).1 - (G w).2) ^ 2 =
      a₁ w.1 + a₁ w.2 - s₁ w.1 * s₁ w.2 - d₁ w.1 * d₁ w.2 := by
    simp only [F, G, a₁, s₁, d₁]
    rcases le_total w.1.1 w.1.2 with h5 | h5 <;> rcases le_total w.2.1 w.2.2 with h6 | h6
    · rw [max_eq_right h5, max_eq_right h6, min_eq_left h5, min_eq_left h6,
        abs_of_nonpos (sub_nonpos.2 h5), abs_of_nonpos (sub_nonpos.2 h6)]
      ring
    · rw [max_eq_right h5, max_eq_left h6, min_eq_left h5, min_eq_right h6,
        abs_of_nonpos (sub_nonpos.2 h5), abs_of_nonneg (sub_nonneg.2 h6)]
      ring
    · rw [max_eq_left h5, max_eq_right h6, min_eq_right h5, min_eq_left h6,
        abs_of_nonneg (sub_nonneg.2 h5), abs_of_nonpos (sub_nonpos.2 h6)]
      ring
    · rw [max_eq_left h5, max_eq_left h6, min_eq_right h5, min_eq_right h6,
        abs_of_nonneg (sub_nonneg.2 h5), abs_of_nonneg (sub_nonneg.2 h6)]
      ring
  have i1 : Integrable (fun w : (ℝ × ℝ) × ℝ × ℝ => a₁ w.1 + a₁ w.2) P :=
    ((ha hU2).1.comp_fst _).add ((ha hV2).1.comp_snd _)
  have i2 : Integrable (fun w : (ℝ × ℝ) × ℝ × ℝ => s₁ w.1 * s₁ w.2) P :=
    (hs hU).1.mul_prod (hs hV).1
  have i3 : Integrable (fun w : (ℝ × ℝ) × ℝ × ℝ => d₁ w.1 * d₁ w.2) P :=
    (hs hU).2.mul_prod (hs hV).2
  have i4 : Integrable (fun w : (ℝ × ℝ) × ℝ × ℝ => a₁ w.1 + a₁ w.2 - s₁ w.1 * s₁ w.2) P :=
    i1.sub i2
  have h7 : ∫ w, (((F w).1 - (F w).2) ^ 2 + ((G w).1 - (G w).2) ^ 2) ∂P =
      2 * ∫ u, (u - m) ^ 2 ∂μ + 2 * ∫ v, (v - m) ^ 2 ∂ν -
        (∫ p, d₁ p ∂(μ.prod μ)) * ∫ p, d₁ p ∂(ν.prod ν) := by
    simp only [key]
    rw [integral_sub i4 i3, integral_sub i1 i2,
      integral_add ((ha hU2).1.comp_fst _) ((ha hV2).1.comp_snd _), hP, integral_prod_mul s₁ s₁,
      integral_prod_mul d₁ d₁, hs0, zero_mul, sub_zero, integral_fun_fst a₁, integral_fun_snd a₁,
      probReal_univ, probReal_univ, one_smul, one_smul, (ha hU2).2, (ha hV2).2]
  have h8 : ∫⁻ z, edist z.1 z.2 ^ 2 ∂π = ENNReal.ofReal
      (1 / 2 * ∫ w, (((F w).1 - (F w).2) ^ 2 + ((G w).1 - (G w).2) ^ 2) ∂P) := by
    have h9 : Measurable fun w => ENNReal.ofReal (((F w).1 - (F w).2) ^ 2) := by fun_prop
    have h10 : Integrable (fun w => ((F w).1 - (F w).2) ^ 2 + ((G w).1 - (G w).2) ^ 2) P := by
      simp only [key]
      exact i4.sub i3
    rw [hπ, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_map hc hF, lintegral_map hc hG, smul_eq_mul, smul_eq_mul, ← mul_add]
    simp only [hed]
    rw [← lintegral_add_left h9]
    simp only [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    rw [← ofReal_integral_eq_lintegral_ofReal h10
      (ae_of_all _ fun w => add_nonneg (sq_nonneg _) (sq_nonneg _)),
      ENNReal.ofReal_mul (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  rw [h8, h7]
  refine ENNReal.ofReal_le_ofReal ?_
  have h11 := mul_le_mul (integral_abs_sub_mean_le μ hμ hμm) (integral_abs_sub_mean_le ν hν hνm)
    (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
  linarith

end Rearrangement

section Stretch

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem stretch_identity (m u v : H) (δ : ℝ) :
    ‖m + (1 + δ) • (u - m) - v‖ ^ 2 + δ * ‖v - m‖ ^ 2 =
      (1 + δ) * ‖u - v‖ ^ 2 + δ * (1 + δ) * ‖u - m‖ ^ 2 := by
  have h1 : m + (1 + δ) • (u - m) - v = (1 + δ) • (u - m) - (v - m) := by module
  have h2 : u - v = (u - m) - (v - m) := by module
  rw [h1, h2]
  generalize u - m = p
  generalize v - m = q
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left]
  ring

 
theorem transport_stretch_add_le (μ ν : Measure H) (m : H) {δ : ℝ} (hδ : 0 ≤ δ) :
    quadraticTransportSq (μ.map fun u => m + (1 + δ) • (u - m)) ν +
        ENNReal.ofReal δ * ∫⁻ v, ENNReal.ofReal (‖v - m‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (1 + δ) * quadraticTransportSq μ ν +
        ENNReal.ofReal (δ * (1 + δ)) * ∫⁻ u, ENNReal.ofReal (‖u - m‖ ^ 2) ∂μ := by
  have h0 : ENNReal.ofReal (1 + δ) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hS : Measurable fun u : H => m + (1 + δ) • (u - m) := by fun_prop
  have hd : Measurable fun v : H => ENNReal.ofReal (‖v - m‖ ^ 2) := by fun_prop
  have hc : Measurable fun z : H × H => edist z.1 z.2 ^ 2 :=
    (measurable_fst.edist measurable_snd).pow_const 2
  have hed (u v : H) : edist u v ^ 2 = ENNReal.ofReal (‖u - v‖ ^ 2) := by
    exact Agreement.Probability.edist_sq_eq_ofReal u v
  unfold quadraticTransportSq
  simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top, ENNReal.iInf_add]
  refine le_iInf fun π => le_iInf fun hπ => le_iInf fun h1 => le_iInf fun h2 => ?_
  have hG : Measurable fun z : H × H => (m + (1 + δ) • (z.1 - m), z.2) := by fun_prop
  have h3 : (π.map fun z : H × H => (m + (1 + δ) • (z.1 - m), z.2)).map Prod.fst =
      μ.map fun u => m + (1 + δ) • (u - m) := by
    rw [Measure.map_map measurable_fst hG, ← h1, Measure.map_map hS measurable_fst]
    rfl
  have h4 : (π.map fun z : H × H => (m + (1 + δ) • (z.1 - m), z.2)).map Prod.snd = ν := by
    rw [Measure.map_map measurable_snd hG, ← h2]
    rfl
  have h5 : IsProbabilityMeasure (π.map fun z : H × H => (m + (1 + δ) • (z.1 - m), z.2)) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 hπ
  refine iInf_le_of_le _ (iInf_le_of_le h5 (iInf_le_of_le h3 (iInf_le_of_le h4 ?_)))
  have h6 : Measurable fun z : H × H => ENNReal.ofReal (‖z.1 - m‖ ^ 2) := hd.comp measurable_fst
  have h7 : Measurable fun z : H × H => ENNReal.ofReal (‖z.2 - m‖ ^ 2) := hd.comp measurable_snd
  have h8 : Measurable fun z : H × H => edist (m + (1 + δ) • (z.1 - m)) z.2 ^ 2 := hc.comp hG
  rw [lintegral_map hc hG, ← h1, ← h2, lintegral_map hd measurable_fst,
    lintegral_map hd measurable_snd, ← lintegral_const_mul _ h7, ← lintegral_const_mul _ h6,
    ← lintegral_const_mul _ hc, ← lintegral_add_left h8, ← lintegral_add_left (hc.const_mul _)]
  refine le_of_eq (lintegral_congr fun z => ?_)
  simp only [hed]
  rw [← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul
    (mul_nonneg hδ (by linarith)), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), stretch_identity]

end Stretch

section Moments

theorem lintegral_const_mul_sq_sub {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : MemLp id 2 μ)
    (m : ℝ) {c : ℝ} (hc : 0 ≤ c) : ∫⁻ u, ENNReal.ofReal (c * ‖u - m‖ ^ 2) ∂μ =
      ENNReal.ofReal (c * ∫ u, (u - m) ^ 2 ∂μ) := by
  have h1 : Integrable (fun u : ℝ => c * ‖u - m‖ ^ 2) μ :=
    ((h.sub (memLp_const m)).norm.integrable_sq).const_mul c
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun u => by positivity),
    integral_const_mul]
  simp only [Real.norm_eq_abs, sq_abs]

 
theorem transport_stretch_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (m : ℝ) {δ w : ℝ} (hδ : 0 ≤ δ) (hw : 0 ≤ w)
    (h : quadraticTransportSq μ ν ≤ ENNReal.ofReal w) :
    quadraticTransportSq (μ.map fun u => m + (1 + δ) • (u - m)) ν ≤
      ENNReal.ofReal ((1 + δ) * w + δ * (1 + δ) * ∫ u, (u - m) ^ 2 ∂μ -
        δ * ∫ v, (v - m) ^ 2 ∂ν) := by
  have h1 := transport_stretch_add_le μ ν m hδ
  have h2 := lintegral_const_mul_sq_sub hμ m zero_le_one
  have h3 := lintegral_const_mul_sq_sub hν m zero_le_one
  simp only [one_mul] at h2 h3
  have h4 : 0 ≤ ∫ v, (v - m) ^ 2 ∂ν := integral_nonneg fun v => sq_nonneg _
  have h5 : 0 ≤ ∫ u, (u - m) ^ 2 ∂μ := integral_nonneg fun u => sq_nonneg _
  rw [h2, h3, ← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_mul (by positivity)] at h1
  rw [ENNReal.ofReal_sub _ (by positivity)]
  refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top (h1.trans ?_)
  rw [ENNReal.ofReal_add (p := (1 + δ) * w) (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := 1 + δ) (by positivity)]
  exact add_le_add (mul_le_mul_right h _) le_rfl

end Moments

end CovarianceLoss.GaussianInterval
