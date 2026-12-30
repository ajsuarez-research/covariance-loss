import CovarianceLoss.GaussianInterval.BayesianBootstrap









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E]

section InProbability

variable {P : Measure E} {X Y : ∀ n, (Fin n → E) → ℝ≥0∞}

 
def ConvergesInProbability (P : Measure E) (X : ∀ n, (Fin n → E) → ℝ) (c : ℝ) : Prop :=
  VanishesInProbability P fun n x => ENNReal.ofReal |X n x - c|

theorem VanishesInProbability.of_le_const_mul (hY : VanishesInProbability P Y) {c : ℝ≥0∞}
    (hc : c ≠ ∞) (h : ∀ᶠ n in atTop, ∀ x, X n x ≤ c * Y n x) : VanishesInProbability P X := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hY (ε / c) (ENNReal.div_pos hε.ne' hc)) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  refine measure_mono fun ω hω => ?_
  exact ENNReal.div_le_of_le_mul' (le_trans hω (hn _))

theorem VanishesInProbability.const_mul (hY : VanishesInProbability P Y) {c : ℝ≥0∞}
    (hc : c ≠ ∞) : VanishesInProbability P fun n x => c * Y n x :=
  hY.of_le_const_mul hc (Eventually.of_forall fun _ _ => le_rfl)

theorem VanishesInProbability.mono (hY : VanishesInProbability P Y)
    (h : ∀ᶠ n in atTop, ∀ x, X n x ≤ Y n x) : VanishesInProbability P X :=
  hY.of_le_const_mul ENNReal.one_ne_top (h.mono fun n hn x => by rw [one_mul]; exact hn x)

end InProbability

section Identity

variable {f : E → ℝ} {κ : ∀ n, Kernel (Fin n → E) ℝ} [∀ n, IsMarkovKernel (κ n)] {K : ℝ≥0}

 
noncomputable def centredErrorLaw (κ : ∀ n, Kernel (Fin n → E) ℝ) (n : ℕ) (x : Fin n → E) :
    Measure ℝ :=
  (κ n x).map fun y => √n * (y - ∫ z, z ∂(κ n x))




structure HasCovarianceLoss (κ : ∀ n, Kernel (Fin n → E) ℝ) (a : ℝ)
    (V Ω : ∀ n, (Fin n → E) → ℝ) : Prop where
  mass_nonneg : 0 ≤ a
  loss_nonneg : ∀ n x, 0 ≤ Ω n x
  identity : ∀ n x, ∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x) =
    n / (a + n + 1) * V n x - Ω n x

variable (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K)

include hK in
theorem integrable_sq_centred (n : ℕ) (x : Fin n → E) :
    Integrable (fun y => (√n * (y - ∫ z, z ∂(κ n x))) ^ 2) (κ n x) := by
  have hm : Measurable fun y : ℝ => (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => sq_nonneg _)]
  calc ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 2) ∂(κ n x)
      ≤ ∫⁻ y, (1 + ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4)) ∂(κ n x) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_nonneg ((√n * (y - ∫ z, z ∂(κ n x))) ^ 2 - 1),
          sq_nonneg (√n * (y - ∫ z, z ∂(κ n x)))]
    _ = 1 + ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) ∂(κ n x) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ∞ := (add_le_add le_rfl (hK n x)).trans_lt
        (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.coe_lt_top⟩)

include hK in
 
theorem lintegral_sq_centredErrorLaw (n : ℕ) (x : Fin n → E) :
    ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂(centredErrorLaw κ n x) =
      ENNReal.ofReal (∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x)) := by
  rw [centredErrorLaw, lintegral_map (by fun_prop) (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal (integrable_sq_centred hK n x)
      (ae_of_all _ fun y => sq_nonneg _)]

variable {a : ℝ} {V Ω : ∀ n, (Fin n → E) → ℝ}

omit [∀ n, IsMarkovKernel (κ n)] in
 
theorem HasCovarianceLoss.variance_le (h : HasCovarianceLoss κ a V Ω) {n : ℕ} (hn : 0 < n)
    (x : Fin n → E) :
    ∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x) + Ω n x ≤ V n x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha := h.mass_nonneg
  have h1 : 0 ≤ ∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x) :=
    integral_nonneg fun y => sq_nonneg _
  have h2 : 0 < (n : ℝ) / (a + n + 1) := by positivity
  have h3 : (n : ℝ) / (a + n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h4 : 0 ≤ (n : ℝ) / (a + n + 1) * V n x := by
    have h5 := h.identity n x
    have h6 := h.loss_nonneg n x
    linarith
  have h7 : 0 ≤ V n x := nonneg_of_mul_nonneg_right h4 h2
  have h8 := h.identity n x
  have h9 := mul_le_of_le_one_left h7 h3
  linarith

variable {P : Measure E}

include hK in


theorem HasCovarianceLoss.reportedWidth_le (h : HasCovarianceLoss κ a V Ω) (hv : 0 < Var[f; P])
    {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    reportedWidth (κ n x) Var[f; P] n ≤
      n / (a + n + 1) * (V n x / Var[f; P]) - Ω n x / Var[f; P] := by
  have hs0 : 0 ≤ ∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x) :=
    integral_nonneg fun y => sq_nonneg _
  have h1 := halfWidthSq_le_second_moment
    ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ)
  rw [halfWidthSq_standardizedLaw hK hv hn, coe_standardizedLaw,
    lintegral_map (by fun_prop) (by fun_prop)] at h1
  have h2 : ∀ y : ℝ, ENNReal.ofReal ((√n / √Var[f; P] * (y - ∫ z, z ∂(κ n x))) ^ 2) =
      ENNReal.ofReal (Var[f; P])⁻¹ * ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 2) :=
    fun y => by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hv.le)]
      congr 1
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hv.le]
      ring
  simp only [h2] at h1
  rw [lintegral_const_mul _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_sq_centred hK n x)
      (ae_of_all _ fun y => sq_nonneg _), ← ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr hv.le) hs0), h.identity] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp

include hK in
 
theorem HasCovarianceLoss.vanishes_width (h : HasCovarianceLoss κ a V Ω) (hv : 0 < Var[f; P])
    (hceil : VanishesInProbability P fun n x => ENNReal.ofReal (V n x - Var[f; P])) :
    VanishesInProbability P fun n x =>
      ENNReal.ofReal (reportedWidth (κ n x) Var[f; P] n - 1) := by
  refine hceil.of_le_const_mul (c := ENNReal.ofReal (Var[f; P])⁻¹) ENNReal.ofReal_ne_top ?_
  filter_upwards [eventually_gt_atTop 0] with n hn x
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hv.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := h.reportedWidth_le hK hv hn x
  have h2 := h.variance_le hn x
  have h3 := h.identity n x
  have h4 : (n : ℝ) / (a + n + 1) * (V n x / Var[f; P]) - Ω n x / Var[f; P] =
      (Var[f; P])⁻¹ * (n / (a + n + 1) * V n x - Ω n x) := by
    field_simp
  have h5 : (Var[f; P])⁻¹ * (n / (a + n + 1) * V n x - Ω n x) ≤ (Var[f; P])⁻¹ * V n x := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hv.le)
    have h6 := h.loss_nonneg n x
    linarith
  rw [mul_sub, inv_mul_cancel₀ hv.ne']
  linarith

end Identity

section Comparison

variable {P : Measure E} {f : E → ℝ} {κ : ∀ n, Kernel (Fin n → E) ℝ} [∀ n, IsMarkovKernel (κ n)]
  {K : ℝ≥0} {a : ℝ} {V Ω : ∀ n, (Fin n → E) → ℝ}

instance isProbabilityMeasure_centredErrorLaw (n : ℕ) (x : Fin n → E) :
    IsProbabilityMeasure (centredErrorLaw κ n x) := by
  rw [centredErrorLaw]
  infer_instance

instance isProbabilityMeasure_empiricalErrorLaw (n : ℕ) (x : Fin n → E) :
    IsProbabilityMeasure (empiricalErrorLaw κ f n x) := by
  rw [empiricalErrorLaw]
  infer_instance

omit [∀ n, IsMarkovKernel (κ n)] in
 
theorem empiricalErrorLaw_eq_shift (f : E → ℝ) (n : ℕ) (x : Fin n → E) :
    empiricalErrorLaw κ f n x = (centredErrorLaw κ n x).map fun y =>
      √n * (∫ z, z ∂(κ n x) - empMean f n x) + y := by
  rw [empiricalErrorLaw, centredErrorLaw, map_rescale]

 
theorem wassersteinTwo_centred_empirical (f : E → ℝ) (n : ℕ) (x : Fin n → E) :
    wassersteinTwo (centredErrorLaw κ n x) (empiricalErrorLaw κ f n x) =
      ENNReal.ofReal |√n * (∫ z, z ∂(κ n x) - empMean f n x)| := by
  have h := wassersteinTwo_map_const_add_const_add (centredErrorLaw κ n x) 0
    (√n * (∫ z, z ∂(κ n x) - empMean f n x))
  simp only [zero_add] at h
  rw [Measure.map_id', zero_sub, abs_neg] at h
  rw [empiricalErrorLaw_eq_shift, h]

variable (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K)

include hK in
 
theorem displacement_le (v : ℝ≥0) (hv : 0 < Var[f; P]) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    ENNReal.ofReal |√n * (∫ z, z ∂(κ n x) - empMean f n x)| ≤
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 v) := by
  have h2 := second_moment_ne_top hK hv hn x
  have hm : MemLp (fun y : ℝ => y) 2 (κ n x) := by
    refine (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => sq_nonneg _)]
    exact h2.lt_top
  have hi : Integrable (fun y : ℝ => y) (κ n x) := hm.integrable (by norm_num)
  have hi' : Integrable (fun y : ℝ => √n * (y - empMean f n x)) (κ n x) :=
    (hi.sub (integrable_const _)).const_mul _
  have hie : Integrable (fun y : ℝ => y) (empiricalErrorLaw κ f n x) := by
    rw [empiricalErrorLaw, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact hi'
  have hmean : ∫ y, y ∂(empiricalErrorLaw κ f n x) =
      √n * (∫ z, z ∂(κ n x) - empMean f n x) := by
    rw [empiricalErrorLaw, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
      integral_sub hi (integrable_const _)]
    simp
  have hg : Integrable (fun y : ℝ => y) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h := ofReal_abs_mean_sub_le hie hg
  rwa [hmean, integral_id_gaussianReal, sub_zero] at h

include hK in


theorem variance_deficit_le (hv : 0 < Var[f; P]) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    ENNReal.ofReal (Var[f; P] - ∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x)) ≤
      ENNReal.ofReal (4 * √Var[f; P]) *
        wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal) := by
  set T := wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal) with hT
  set s := ∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x) with hs
  have hσ : 0 < √Var[f; P] := Real.sqrt_pos.mpr hv
  have hs0 : 0 ≤ s := integral_nonneg fun y => sq_nonneg _
  rcases eq_or_ne T ∞ with hTt | hTt
  · rw [hTt, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have h1 : wassersteinTwo (gaussianReal 0 Var[f; P].toNNReal) (centredErrorLaw κ n x) ≤
      2 * T := by
    rw [wassersteinTwo_comm]
    refine (wassersteinTwo_triangle _ (empiricalErrorLaw κ f n x) _).trans ?_
    rw [wassersteinTwo_centred_empirical, two_mul]
    exact add_le_add (displacement_le hK _ hv hn x) le_rfl
  have h2 := second_moment_rpow_le (gaussianReal 0 Var[f; P].toNNReal) (centredErrorLaw κ n x)
  have hroot : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r ^ (1 / 2 : ℝ) = ENNReal.ofReal √r := fun r hr => by
    rw [ENNReal.ofReal_rpow_of_nonneg hr (by norm_num), ← Real.sqrt_eq_rpow]
  rw [lintegral_sq_gaussianReal, lintegral_sq_centredErrorLaw hK, ← hs, hroot s hs0,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hv.le, hroot _ hv.le] at h2
  have h3 : ENNReal.ofReal √Var[f; P] ≤ ENNReal.ofReal (√s + 2 * T.toReal) := by
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hTt, ENNReal.ofReal_ofNat]
    exact h2.trans (add_le_add le_rfl h1)
  have h4 : √Var[f; P] ≤ √s + 2 * T.toReal :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
  rw [← ENNReal.ofReal_toReal hTt, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : √Var[f; P] ^ 2 = Var[f; P] := Real.sq_sqrt hv.le
  have h6 : √s ^ 2 = s := Real.sq_sqrt hs0
  have h7 : 0 ≤ T.toReal := ENNReal.toReal_nonneg
  have h8 : 0 ≤ √s := Real.sqrt_nonneg s
  rcases le_total √Var[f; P] √s with h9 | h9
  · have h10 : Var[f; P] ≤ s := by
      rw [← h5, ← h6]
      exact pow_le_pow_left₀ hσ.le h9 2
    have h11 : 0 ≤ 4 * √Var[f; P] * T.toReal := by positivity
    linarith
  · nlinarith [mul_nonneg hσ.le h7]

end Comparison

section PartB

variable {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ} {B : ℝ}
  {κ : ∀ n, Kernel (Fin n → E) ℝ} [∀ n, IsMarkovKernel (κ n)] {K : ℝ≥0} {a : ℝ}
  {V Ω : ∀ n, (Fin n → E) → ℝ}

omit [IsProbabilityMeasure P] in


theorem HasCovarianceLoss.of_vanishes (h : HasCovarianceLoss κ a V Ω)
    (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K)
    (hv : 0 < Var[f; P])
    (hceil : VanishesInProbability P fun n x => ENNReal.ofReal (V n x - Var[f; P]))
    (hlim : VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal)) :
    ConvergesInProbability P (fun n x => √n * (∫ z, z ∂(κ n x) - empMean f n x)) 0 ∧
      ConvergesInProbability P Ω 0 ∧ ConvergesInProbability P V Var[f; P] := by
  have hdef := hlim.const_mul (c := ENNReal.ofReal (4 * √Var[f; P])) ENNReal.ofReal_ne_top
  refine ⟨?_, ?_, ?_⟩
  · refine hlim.mono ?_
    filter_upwards [eventually_gt_atTop 0] with n hn x
    rw [sub_zero]
    exact displacement_le hK _ hv hn x
  · refine hceil.of_le_add hdef ?_
    filter_upwards [eventually_gt_atTop 0] with n hn x
    refine le_trans ?_ (add_le_add le_rfl (variance_deficit_le hK hv hn x))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    have h1 := h.variance_le hn x
    rw [sub_zero, abs_of_nonneg (h.loss_nonneg n x)]
    linarith
  · refine hceil.of_le_add hdef ?_
    filter_upwards [eventually_gt_atTop 0] with n hn x
    refine le_trans ?_ (add_le_add le_rfl (variance_deficit_le hK hv hn x))
    have h1 := h.variance_le hn x
    have h2 := h.loss_nonneg n x
    rcases le_total Var[f; P] (V n x) with h3 | h3
    · rw [abs_of_nonneg (by linarith)]
      exact le_self_add
    · rw [abs_of_nonpos (by linarith), neg_sub]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
      linarith

omit [IsProbabilityMeasure P] in


theorem vanishes_of_displacement
    (hdisp : ConvergesInProbability P (fun n x => √n * (∫ z, z ∂(κ n x) - empMean f n x)) 0)
    (hlim : VanishesInProbability P fun n x =>
      wassersteinTwo (centredErrorLaw κ n x) (gaussianReal 0 Var[f; P].toNNReal)) :
    VanishesInProbability P fun n x =>
      wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal) := by
  refine VanishesInProbability.of_le_add hdisp hlim (Eventually.of_forall fun n x => ?_)
  rw [sub_zero, ← wassersteinTwo_centred_empirical, wassersteinTwo_comm (centredErrorLaw κ n x)
    (empiricalErrorLaw κ f n x)]
  exact wassersteinTwo_triangle _ _ _






theorem local_coverage_ceiling_tfae
    (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) {D : Set ℝ} (hD : D ⊆ Ioo 0 1)
    (hdense : Ioo 0 1 ⊆ closure D) (h : HasCovarianceLoss κ a V Ω)
    (hceil : VanishesInProbability P fun n x => ENNReal.ofReal (V n x - Var[f; P]))
    (hG : ConvergesInProbability P V Var[f; P] → ConvergesInProbability P Ω 0 →
      VanishesInProbability P fun n x =>
        wassersteinTwo (centredErrorLaw κ n x) (gaussianReal 0 Var[f; P].toNNReal)) :
    (VanishesInProbability P fun n x =>
      ENNReal.ofReal (reportedWidth (κ n x) Var[f; P] n - 1)) ∧
    List.TFAE [
      LocalCoverage P f κ D,
      VanishesInProbability P fun n x =>
        wassersteinTwo (empiricalErrorLaw κ f n x) (gaussianReal 0 Var[f; P].toNNReal),
      VanishesInProbability P fun n x => wassersteinTwo (empiricalErrorLaw κ f n x)
        (empiricalErrorLaw (bootstrapKernel hf) f n x),
      ConvergesInProbability P (fun n x => √n * (∫ z, z ∂(κ n x) - empMean f n x)) 0 ∧
        ConvergesInProbability P Ω 0 ∧ ConvergesInProbability P V Var[f; P]] := by
  have hw := h.vanishes_width hK hv hceil
  refine ⟨hw, ?_⟩
  tfae_have 1 ↔ 2 := by
    rw [← localCoverage_and_width_iff hK hf hB hv hD hdense]
    exact ⟨fun hc => ⟨hc, hw⟩, fun hc => hc.1⟩
  tfae_have 2 ↔ 3 := vanishes_iff_bootstrap hf hB
  tfae_have 2 → 4 := h.of_vanishes hK hv hceil
  tfae_have 4 → 2 := fun h4 => vanishes_of_displacement h4.1 (hG h4.2.2 h4.2.1)
  tfae_finish

end PartB

end CovarianceLoss.GaussianInterval
