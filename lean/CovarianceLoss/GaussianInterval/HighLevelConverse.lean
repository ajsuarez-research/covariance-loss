import CovarianceLoss.GaussianInterval.HarmonicCoverage
import CovarianceLoss.GaussianInterval.HighLevelLimit
import CovarianceLoss.GaussianInterval.TerminalCall
















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section Tools

variable {E : Type*} [MeasurableSpace E] {P : Measure E}

 
theorem VanishesInProbability.of_small {X Z : ∀ n, (Fin n → E) → ℝ≥0∞}
    (hZ : VanishesInProbability P Z)
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x,
      Z n x < ENNReal.ofReal δ → X n x < ENNReal.ofReal ε) : VanishesInProbability P X := by
  intro ε hε
  have h1 : 0 < min ε 1 := lt_min hε zero_lt_one
  have h2 : min ε 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨δ, hδ, h3⟩ := h (min ε 1).toReal (ENNReal.toReal_pos h1.ne' h2)
  rw [ENNReal.ofReal_toReal h2] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hZ _ (ENNReal.ofReal_pos.2 hδ)) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h3] with n hn
  refine measure_mono fun ω hω => ?_
  rw [mem_ofPred_eq] at hω ⊢
  by_contra hcon
  exact absurd ((min_le_left _ _).trans hω) (not_le.2 (hn _ (not_le.1 hcon)))

 
theorem LocalCoverage.of_dense_below {f : E → ℝ} {κ : ∀ n, Kernel (Fin n → E) ℝ}
    [∀ n, IsMarkovKernel (κ n)] {D : Set ℝ} {α₀ : ℝ} (hD : D ⊆ Ioo 0 1) (hα₀ : α₀ ≤ 1)
    (hdense : Ioo 0 α₀ ⊆ closure D) (hcov : LocalCoverage P f κ D) :
    LocalCoverage P f κ (Ioo 0 α₀) := by
  intro h α hα
  refine le_of_forall_lt fun c hc => ?_
  have hc1 : c ≠ ∞ := (hc.trans ENNReal.ofReal_lt_top).ne
  have hc2 : c.toReal < 1 - α := (ENNReal.lt_ofReal_iff_toReal_lt hc1).mp hc
  have h0 : α < min α₀ (1 - c.toReal) := lt_min hα.2 (by linarith)
  obtain ⟨β, hβD, hβ⟩ : ∃ β ∈ D, β ∈ Ioo α (min α₀ (1 - c.toReal)) := by
    have hmid : (α + min α₀ (1 - c.toReal)) / 2 ∈ closure D :=
      hdense ⟨by linarith [hα.1], by linarith [min_le_left α₀ (1 - c.toReal)]⟩
    obtain ⟨β, hβ1, hβ2⟩ := mem_closure_iff.mp hmid (Ioo α (min α₀ (1 - c.toReal))) isOpen_Ioo
      ⟨by linarith, by linarith⟩
    exact ⟨β, hβ2, hβ1⟩
  have h1 : c < ENNReal.ofReal (1 - β) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hc1).mpr (by linarith [hβ.2, min_le_right α₀ (1 - c.toReal)])
  refine h1.trans_le ((hcov h β hβD).trans (liminf_le_liminf (Eventually.of_forall fun n => ?_)))
  exact measure_mono fun x hx =>
    equalTailed_subset (κ n x) ⟨hα.1, hα.2.trans_le hα₀⟩ (hD hβD) hβ.1.le hx



theorem exists_callError_lt (a : ℝ) {q : ℝ} (hq : 0 < q) (B τ : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, δ ≤ η →
      HarmonicPath.callError B (a + n) q τ δ < e := by
  have hsq : 0 < √q := Real.sqrt_pos.2 hq
  refine ⟨e * √q / 2, by positivity, ?_⟩
  have hinf : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (√(a + n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hinf)
  have h2 : Tendsto (fun n : ℕ => (a + (n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hinf
  have hc : Continuous fun p : ℝ × ℝ => 2 * B ^ 3 / q * p.1 + τ ^ 2 / (q * √q) * p.2 +
      (e * √q / 2 + 5 * B ^ 2 * p.1) / √q := by fun_prop
  have h3 := (hc.tendsto (0, 0)).comp (h1.prodMk_nhds h2)
  have h4 : 2 * B ^ 3 / q * (0 : ℝ) + τ ^ 2 / (q * √q) * 0 +
      (e * √q / 2 + 5 * B ^ 2 * 0) / √q < e := by
    have h5 : (e * √q / 2 + 5 * B ^ 2 * 0) / √q = e / 2 := by
      field_simp
      ring
    rw [h5, mul_zero, mul_zero]
    linarith
  filter_upwards [h3.eventually_lt_const h4] with n hn δ hδ
  refine lt_of_le_of_lt ?_ hn
  have h6 : (δ + 5 * B ^ 2 / √(a + n)) / √q ≤ (e * √q / 2 + 5 * B ^ 2 / √(a + n)) / √q :=
    div_le_div_of_nonneg_right (by linarith) hsq.le
  simp only [Function.comp_apply, HarmonicPath.callError]
  refine (add_le_add le_rfl h6).trans (le_of_eq ?_)
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Tools

section Asymptotic

variable {E : Type*} [MeasurableSpace E] {P : Measure E} {κ : ∀ n, Kernel (Fin n → E) ℝ}
  [∀ n, IsMarkovKernel (κ n)] {a B v : ℝ} {V : ∀ n, (Fin n → E) → ℝ}



theorem vanishes_tsub_of_callError (hv : 0 < v)
    (hceil : VanishesInProbability P fun n x => ENNReal.ofReal (V n x - v))
    {M : ∀ n, (Fin n → E) → ℝ≥0∞} {b : ℝ≥0∞}
    (hM : ∀ᶠ n in atTop, ∀ x, ∀ q : ℝ, 0 < q → M n x ≤ b + ENNReal.ofReal ((√v)⁻¹ *
      (q / √v + HarmonicPath.callError B (a + n) q v (max (V n x - v) 0)))) :
    VanishesInProbability P fun n x => M n x - b := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  refine hceil.of_small fun ε hε => ?_
  have hq : 0 < v * ε / 4 := by positivity
  obtain ⟨η, hη, h1⟩ := exists_callError_lt a hq B v (e := √v * ε / 4) (by positivity)
  refine ⟨η, hη, ?_⟩
  filter_upwards [h1, hM] with n hn hMn x hx
  have h2 : max (V n x - v) 0 ≤ η := max_le ((ENNReal.ofReal_lt_ofReal_iff hη).1 hx).le hη.le
  have h3 := hn _ h2
  refine lt_of_le_of_lt (tsub_le_iff_left.2 (hMn x _ hq))
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 ?_)
  have h4 : (√v)⁻¹ * (v * ε / 4 / √v) = ε / 4 := by
    have h5 : √v * √v = v := Real.mul_self_sqrt hv.le
    field_simp
    nlinarith
  have h6 : (√v)⁻¹ * (√v * ε / 4) = ε / 4 := by field_simp
  have h7 := mul_lt_mul_of_pos_left h3 (inv_pos.2 hs)
  rw [mul_add]
  linarith



theorem vanishes_variance_shortfall (ha : 0 ≤ a) (hv : 0 < v)
    (hT : ∀ n x, TerminalCallBounds (κ n x) (a + n) B (V n x) n)
    (hi : ∀ᶠ n in atTop, ∀ x, Integrable (fun y : ℝ => y) (κ n x))
    (hceil : VanishesInProbability P fun n x => ENNReal.ofReal (V n x - v)) (z : ℝ)
    (hdef : VanishesInProbability P fun n x => callMass (gaussianReal 0 1) z -
      callMass ((κ n x).map fun y => √n / √v * (y - ∫ z, z ∂(κ n x))) z) :
    VanishesInProbability P fun n x =>
      ENNReal.ofReal (v - ∫ y, (√n * (y - ∫ z, z ∂(κ n x))) ^ 2 ∂(κ n x)) := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  refine (VanishesInProbability.of_le_add hdef hceil (Eventually.of_forall fun n x =>
    le_rfl)).of_small fun ε hε => ?_
  obtain ⟨c, hc⟩ : ∃ c, c = (8 * B ^ 2 + 2 * (√v * z) ^ 2) * v := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    positivity
  obtain ⟨A, hA, hA2⟩ : ∃ A : ℝ, 0 < A ∧ c / A ^ 2 ≤ ε / 8 := by
    refine ⟨√(8 * c / ε + 1), Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    have h1 : ε / 8 * (8 * c / ε + 1) = c + ε / 8 := by field_simp
    linarith
  have hδ : 0 < ε / 8 := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * (√(1 + v) / stdPDF (A / √(ε / 8))) := ⟨_, rfl⟩
  have hC0 : 0 < C := by
    rw [hC]
    exact mul_pos two_pos (div_pos (Real.sqrt_pos.2 (by linarith)) (stdPDF_pos _))
  have hq : 0 < min 1 (√v * ε / (8 * C)) := lt_min one_pos (by positivity)
  obtain ⟨η, hη, h1⟩ := exists_callError_lt a hq B v (e := ε / (8 * C)) (by positivity)
  have hd : 0 < ε / (8 * C * √v) := by positivity
  refine ⟨min η (ε / (8 * C * √v)), lt_min hη hd, ?_⟩
  have hinf : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => v / (a + n)) atTop (𝓝 0) := hinf.const_div_atTop v
  have h3 : Tendsto (fun n : ℕ => v * (a + 1) / (a + n + 1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 hinf).const_div_atTop _
  filter_upwards [h1, hi, h2.eventually_lt_const hδ, h3.eventually_lt_const hδ]
    with n hn hin h4 h5 x hx
  have hx1 : callMass (gaussianReal 0 1) z -
      callMass ((κ n x).map fun y => √n / √v * (y - ∫ z, z ∂(κ n x))) z ≤
        ENNReal.ofReal (ε / (8 * C * √v)) :=
    (le_self_add.trans_lt hx).le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have hx2 : max (V n x - v) 0 ≤ η :=
    max_le ((ENNReal.ofReal_lt_ofReal_iff hη).1 ((le_add_self.trans_lt hx).trans_le
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)))).le hη.le
  have h6 := (hT n x).variance_shortfall_le (hin x) hq (min_le_left _ _) hv z hA hδ
    (tsub_le_iff_left.1 hx1) hd.le
  have h7 := hn _ hx2
  rw [← hC] at h6
  have h8 : C * (√v * (ε / (8 * C * √v))) = ε / 8 := by field_simp
  have h9 : C * (min 1 (√v * ε / (8 * C)) / √v) ≤ ε / 8 := by
    have h10 : min 1 (√v * ε / (8 * C)) / √v ≤ √v * ε / (8 * C) / √v :=
      div_le_div_of_nonneg_right (min_le_right _ _) hs.le
    refine (mul_le_mul_of_nonneg_left h10 hC0.le).trans (le_of_eq ?_)
    field_simp
  have h11 : C * HarmonicPath.callError B (a + n) (min 1 (√v * ε / (8 * C))) v
      (max (V n x - v) 0) < ε / 8 := by
    refine (mul_lt_mul_of_pos_left h7 hC0).trans_le (le_of_eq ?_)
    field_simp
  have h12 : (8 * B ^ 2 + 2 * (√v * z) ^ 2) / A ^ 2 * v = c / A ^ 2 := by
    rw [hc]
    ring
  have h13 : v - v * (n * (a + n + 1)⁻¹) = v * (a + 1) / (a + n + 1) := by
    have h14 : a + n + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [mul_add, mul_add, h12] at h6
  exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)

end Asymptotic

section Main

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}
  {B : ℝ} {κ : ∀ n, Kernel (Fin n → E) ℝ} [∀ n, IsMarkovKernel (κ n)] {K : ℝ≥0} {a : ℝ}
  {V Ω : ∀ n, (Fin n → E) → ℝ}
  (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K)

omit [IsProbabilityMeasure P] in
include hK in
 
theorem integrable_id_of_fourth_moment (hv : 0 < Var[f; P]) {n : ℕ} (hn : 0 < n)
    (x : Fin n → E) : Integrable (fun y : ℝ => y) (κ n x) := by
  have h1 := second_moment_ne_top hK hv hn x
  refine MemLp.integrable (q := 2) (by norm_num)
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩)
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => sq_nonneg _)]
  exact h1.lt_top

theorem measurable_callMass_standardizedLaw (v z : ℝ) (n : ℕ) : Measurable fun x =>
    callMass ((standardizedLaw v κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ) z :=
  (continuous_callMass z).measurable.comp (measurable_standardizedLaw hK v n)

theorem measurable_putMass_standardizedLaw (v z : ℝ) (n : ℕ) : Measurable fun x =>
    putMass ((standardizedLaw v κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ) z :=
  (continuous_putMass z).measurable.comp (measurable_standardizedLaw hK v n)

theorem le_tsub_iff_add_le {a b ε : ℝ≥0∞} (hε : 0 < ε) (hb : b ≠ ∞) : ε ≤ a - b ↔ b + ε ≤ a := by
  constructor
  · intro h
    have h1 : b ≤ a := by
      by_contra h2
      rw [tsub_eq_zero_of_le (not_le.mp h2).le] at h
      exact absurd h (not_le.mpr hε)
    exact (ENNReal.le_sub_iff_add_le_left hb h1).mp h
  · intro h
    exact (ENNReal.le_sub_iff_add_le_left hb (le_self_add.trans h)).mpr h



theorem tendsto_measure_of_localCoverage_below (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hcov : LocalCoverage P f κ (Ioo 0 β))
    (hcall : VanishesInProbability P fun n x =>
      callMass ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ)
        (centralQuantile (1 - β)) - callMass (gaussianReal 0 1) (centralQuantile (1 - β)))
    (hput : VanishesInProbability P fun n x =>
      putMass ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ)
        (centralQuantile (1 - β)) - callMass (gaussianReal 0 1) (centralQuantile (1 - β)))
    {F : Set (ℝ × ℝ × fourthMomentBall (((√Var[f; P])⁻¹ ^ 4).toNNReal * K))} (hF : IsClosed F)
    (hFn : ∀ z ∈ F, ¬(z.2.1 = z.1 ∧
      callMass ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) (centralQuantile (1 - β)) =
        callMass (gaussianReal 0 1) (centralQuantile (1 - β)))) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {x | (scoreSum (score P f) n x,
      √n / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P), standardizedLaw Var[f; P] κ hK n x) ∈ F})
        atTop (𝓝 0) := by
  have hg := isBoundedScore_score hf hB hv
  have hYm : ∀ n, Measurable fun x : Fin n → E =>
      √(n : ℝ) / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P) := fun n =>
    ((measurable_kernel_mean (κ n)).sub_const _).const_mul _
  have hfin := callMass_gaussianReal_ne_top (centralQuantile (1 - β))
  refine tendsto_measure_of_high_levels (u₀ := 1 - β) (P := fun n => Measure.pi fun _ : Fin n => P)
    (T := fun n => scoreSum (score P f) n)
    (Y := fun n x => √(n : ℝ) / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P))
    (μ := standardizedLaw Var[f; P] κ hK)
    (L := fun h n => likelihood (score P f) (h * (√n)⁻¹) n)
    ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
    (fun n => measurable_scoreSum hg.measurable n) hYm (measurable_standardizedLaw hK _)
    (fun h n => measurable_likelihood hg.measurable _ n) (fun n x => by simp [likelihood])
    hg.tendsto_scoreSum ?_ (fun h ε hε => hg.tendsto_measure_likelihood_add_le h hε) ?_ ?_ ?_ hF hFn
  · intro h
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (h ^ 2 * (2 * B / √Var[f; P]) ^ 2)] with n hn
    exact (hg.lintegral_likelihood (local_scale_le hn) n).le
  · intro h u hu
    have hu0 : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1, hβ.2], hu.2⟩
    have h1 := hcov h (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [sub_sub_cancel] at h1
    refine h1.trans (le_of_eq (liminf_congr ?_))
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (h ^ 2 * (2 * B / √Var[f; P]) ^ 2), eventually_gt_atTop 0] with n hn hpos
    rw [coverageProb, coverage_event_eq hK hf hB hv hpos hn hu0]
    simp only [localTilt]
    rw [hg.pi_scoreTilt (local_scale_le hn), withDensity_apply _
      (measurableSet_coverage hK P f n h u)]
  · intro ε hε
    refine ((vanishesInProbability_iff fun n =>
      (measurable_callMass_standardizedLaw hK _ _ n).sub_const _).1 hcall ε hε).congr fun n => ?_
    simp only [le_tsub_iff_add_le hε hfin]
  · intro ε hε
    refine ((vanishesInProbability_iff fun n =>
      (measurable_putMass_standardizedLaw hK _ _ n).sub_const _).1 hput ε hε).congr fun n => ?_
    simp only [le_tsub_iff_add_le hε hfin]

 
theorem displacement_of_localCoverage_below (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hcov : LocalCoverage P f κ (Ioo 0 β))
    (hcall : VanishesInProbability P fun n x =>
      callMass ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ)
        (centralQuantile (1 - β)) - callMass (gaussianReal 0 1) (centralQuantile (1 - β)))
    (hput : VanishesInProbability P fun n x =>
      putMass ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ)
        (centralQuantile (1 - β)) - callMass (gaussianReal 0 1) (centralQuantile (1 - β))) :
    ConvergesInProbability P (fun n x => √n * (∫ z, z ∂(κ n x) - empMean f n x)) 0 := by
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.2 hv
  refine (vanishesInProbability_iff fun n => ?_).2 fun ε hε => ?_
  · exact (continuous_abs.measurable.comp ((((measurable_kernel_mean (κ n)).sub
      (measurable_empMean hf n)).const_mul _).sub_const _)).ennreal_ofReal
  have hc : Continuous fun z : ℝ × ℝ × fourthMomentBall (((√Var[f; P])⁻¹ ^ 4).toNNReal * K) =>
      ENNReal.ofReal |√Var[f; P] * (z.2.1 - z.1)| :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hF := isClosed_le (continuous_const (y := ε)) hc
  refine (tendsto_measure_of_localCoverage_below hK hf hB hv hβ hcov hcall hput hF
    fun z hz hz' => ?_).congr' ?_
  · rw [mem_ofPred_eq, hz'.1, sub_self, mul_zero, abs_zero, ENNReal.ofReal_zero] at hz
    exact absurd hz (not_le.2 hε)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    congr 1
    ext x
    simp only [mem_ofPred_eq]
    rw [scoreSum_score hn, ← mul_sub, sub_sub_sub_cancel_right, ← mul_assoc,
      mul_div_cancel₀ _ hs.ne', sub_zero]

 
theorem deficit_of_localCoverage_below (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hv : 0 < Var[f; P]) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hcov : LocalCoverage P f κ (Ioo 0 β))
    (hcall : VanishesInProbability P fun n x =>
      callMass ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ)
        (centralQuantile (1 - β)) - callMass (gaussianReal 0 1) (centralQuantile (1 - β)))
    (hput : VanishesInProbability P fun n x =>
      putMass ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ)
        (centralQuantile (1 - β)) - callMass (gaussianReal 0 1) (centralQuantile (1 - β))) :
    VanishesInProbability P fun n x =>
      callMass (gaussianReal 0 1) (centralQuantile (1 - β)) - callMass
        ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ)
          (centralQuantile (1 - β)) := by
  obtain ⟨c, hcd⟩ : ∃ c, c = callMass (gaussianReal 0 1) (centralQuantile (1 - β)) := ⟨_, rfl⟩
  have hfin : c ≠ ∞ := hcd ▸ callMass_gaussianReal_ne_top _
  refine (vanishesInProbability_iff fun n =>
    (measurable_callMass_standardizedLaw hK _ _ n).const_sub _).2 fun ε hε => ?_
  have hc : Continuous fun z : ℝ × ℝ × fourthMomentBall (((√Var[f; P])⁻¹ ^ 4).toNNReal * K) =>
      c - callMass ((z.2.2 : ProbabilityMeasure ℝ) : Measure ℝ) (centralQuantile (1 - β)) :=
    (ENNReal.continuous_sub_left hfin).comp
      ((continuous_callMass _).comp (continuous_snd.comp continuous_snd))
  have hF := isClosed_le (continuous_const (y := ε)) hc
  have h1 := tendsto_measure_of_localCoverage_below hK hf hB hv hβ hcov hcall hput hF
    fun z hz hz' => by
      rw [mem_ofPred_eq, hz'.2, ← hcd, tsub_self] at hz
      exact absurd hz (not_le.2 hε)
  simp only [mem_ofPred_eq] at h1
  rw [← hcd]
  exact h1

include hK in




theorem HasCovarianceLoss.of_high_level_coverage (h : HasCovarianceLoss κ a V Ω)
    (hT : ∀ n x, TerminalCallBounds (κ n x) (a + n) B (V n x) n) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) {D : Set ℝ} {α₀ : ℝ} (hD : D ⊆ Ioo 0 1)
    (hα₀ : 0 < α₀) (hdense : Ioo 0 α₀ ⊆ closure D)
    (hceil : VanishesInProbability P fun n x => ENNReal.ofReal (V n x - Var[f; P]))
    (hcov : LocalCoverage P f κ D) :
    ConvergesInProbability P (fun n x => √n * (∫ z, z ∂(κ n x) - empMean f n x)) 0 ∧
      ConvergesInProbability P Ω 0 ∧ ConvergesInProbability P V Var[f; P] := by
  obtain ⟨β, hβ, hβα⟩ : ∃ β ∈ Ioo (0 : ℝ) 1, β ≤ α₀ :=
    ⟨min α₀ (1 / 2), ⟨lt_min hα₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
      min_le_left _ _⟩
  have hcov' : LocalCoverage P f κ (Ioo 0 β) :=
    hcov.of_dense_below hD hβ.2.le ((Ioo_subset_Ioo_right hβα).trans hdense)
  have hi : ∀ᶠ n in atTop, ∀ x : Fin n → E, Integrable (fun y : ℝ => y) (κ n x) := by
    filter_upwards [eventually_gt_atTop 0] with n hn x
    exact integrable_id_of_fourth_moment hK hv hn x
  have hcall : VanishesInProbability P fun n x =>
      callMass ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ)
        (centralQuantile (1 - β)) - callMass (gaussianReal 0 1) (centralQuantile (1 - β)) :=
    vanishes_tsub_of_callError hv hceil
      (hi.mono fun n hn x q hq => (hT n x).callMass_le (hn x) hq hv _)
  have hput : VanishesInProbability P fun n x =>
      putMass ((standardizedLaw Var[f; P] κ hK n x : ProbabilityMeasure ℝ) : Measure ℝ)
        (centralQuantile (1 - β)) - callMass (gaussianReal 0 1) (centralQuantile (1 - β)) :=
    vanishes_tsub_of_callError hv hceil
      (hi.mono fun n hn x q hq => (hT n x).putMass_le (hn x) hq hv _)
  have hshort := vanishes_variance_shortfall h.mass_nonneg hv hT hi hceil _
    (deficit_of_localCoverage_below hK hf hB hv hβ hcov' hcall hput)
  refine ⟨displacement_of_localCoverage_below hK hf hB hv hβ hcov' hcall hput, ?_, ?_⟩
  · refine hceil.of_le_add hshort ?_
    filter_upwards [eventually_gt_atTop 0] with n hn x
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    have h1 := h.variance_le hn x
    rw [sub_zero, abs_of_nonneg (h.loss_nonneg n x)]
    linarith
  · refine hceil.of_le_add hshort ?_
    filter_upwards [eventually_gt_atTop 0] with n hn x
    have h1 := h.variance_le hn x
    have h2 := h.loss_nonneg n x
    rcases le_total Var[f; P] (V n x) with h3 | h3
    · rw [abs_of_nonneg (by linarith)]
      exact le_self_add
    · rw [abs_of_nonpos (by linarith), neg_sub]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
      linarith

end Main

section Rule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {f : E → ℝ} {B : ℝ} {P : Measure E} [IsProbabilityMeasure P]







theorem HarmonicRule.local_coverage_converse_high_levels (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) {D : Set ℝ} {α₀ : ℝ} (hD : D ⊆ Ioo 0 1)
    (hα₀ : 0 < α₀) (hdense : Ioo 0 α₀ ⊆ closure D)
    (hceil : VanishesInProbability P fun n x =>
      ENNReal.ofReal (Var[f; R.opinion n x] - Var[f; P])) :
    List.TFAE [
      LocalCoverage P f (R.terminalLaw f) D,
      VanishesInProbability P fun n x => wassersteinTwo
        (empiricalErrorLaw (R.terminalLaw f) f n x) (gaussianReal 0 Var[f; P].toNNReal),
      VanishesInProbability P fun n x => wassersteinTwo
        (empiricalErrorLaw (R.terminalLaw f) f n x)
        (empiricalErrorLaw (bootstrapKernel hf) f n x),
      ConvergesInProbability P
          (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0 ∧
        ConvergesInProbability P (R.futureLoss f) 0 ∧
        ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P]] := by
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have hT := R.terminalBounds ha hf hB
  have hall := (R.local_coverage_converse_ceiling ha hf hB hv (D := Ioo 0 1) subset_rfl
    subset_closure hceil).2
  tfae_have 1 → 4 := fun hcov => by
    have h1 := (hasCovarianceLoss_of_terminalBounds ha.le hT).of_high_level_coverage
      (fourth_moment_le_of_terminalBounds hT) (R.terminalCallBounds ha hf hB) hf hB hv hD hα₀
        hdense hceil hcov
    simpa only [R.integral_terminalLaw ha hf hB] using h1
  tfae_have 4 → 2 := (hall.out 4 2).1
  tfae_have 2 ↔ 3 := hall.out 2 3
  tfae_have 2 → 1 := fun h2 => by
    have h3 : LocalCoverage P f (R.terminalLaw f) (Ioo 0 1) := (hall.out 2 1).1 h2
    exact fun h α hα => h3 h α (hD hα)
  tfae_finish

 
theorem HarmonicRule.localCoverage_of_high_levels (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) {D : Set ℝ} {α₀ : ℝ} (hD : D ⊆ Ioo 0 1)
    (hα₀ : 0 < α₀) (hdense : Ioo 0 α₀ ⊆ closure D)
    (hceil : VanishesInProbability P fun n x =>
      ENNReal.ofReal (Var[f; R.opinion n x] - Var[f; P]))
    (hcov : LocalCoverage P f (R.terminalLaw f) D) :
    LocalCoverage P f (R.terminalLaw f) (Ioo 0 1) := by
  have h1 := R.local_coverage_converse_high_levels ha hf hB hv hD hα₀ hdense hceil
  have h2 := (R.local_coverage_converse_ceiling ha hf hB hv (D := Ioo 0 1) subset_rfl
    subset_closure hceil).2
  exact (h2.out 2 1).1 ((h1.out 1 2).1 hcov)

end Rule

end CovarianceLoss.GaussianInterval
