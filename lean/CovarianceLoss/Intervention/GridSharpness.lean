import CovarianceLoss.Intervention.CellDrift
import CovarianceLoss.Intervention.DriftCoverage
import CovarianceLoss.Intervention.PowerSchedule
import Mathlib.Analysis.Convex.SpecificFunctions.Basic























namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology





structure SmoothRatio (Q₀ P : Measure ℝ) (q₀ ψ : ℝ → ℝ) : Prop where
  measurable : Measurable q₀
  pos : ∀ y, 0 < q₀ y
  base : Q₀ = volume.withDensity fun y => ENNReal.ofReal (q₀ y)
  contDiff : ContDiff ℝ 1 ψ
  law : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))
  integrable : Integrable (unitEnvelope (deriv ψ)) P

theorem SmoothRatio.volume_ac {Q₀ P : Measure ℝ} {q₀ ψ : ℝ → ℝ} (h : SmoothRatio Q₀ P q₀ ψ) :
    volume ≪ Q₀ :=
  h.base ▸ volume_absolutelyContinuous h.measurable h.pos



theorem variance_pos_of_volume_ac {P : Measure ℝ} [IsProbabilityMeasure P] (hP : volume ≪ P)
    {f : ℝ → ℝ} (hf : Continuous f) (hi : MemLp f 2 P) {x y : ℝ} (hxy : f x ≠ f y) :
    0 < Var[f; P] := by
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h => hxy ?_
  have := hP.isOpenPosMeasure
  have h1 := ae_eq_integral_of_variance_eq_zero hi h.symm
  have h2 := Measure.eq_of_ae_eq h1 hf continuous_const
  rw [h2]

 
theorem SmoothRatio.volume_ac_law {Q₀ P : Measure ℝ} {q₀ ψ : ℝ → ℝ}
    (h : SmoothRatio Q₀ P q₀ ψ) : volume ≪ P := by
  refine h.volume_ac.trans ?_
  rw [h.law]
  exact withDensity_absolutelyContinuous'
    (Real.continuous_exp.comp h.contDiff.continuous).measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun y => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')

 
theorem SmoothRatio.variance_pos {Q₀ P : Measure ℝ} [IsProbabilityMeasure P] {q₀ ψ f : ℝ → ℝ}
    (h : SmoothRatio Q₀ P q₀ ψ) (hf : ContDiff ℝ 1 f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (hκ : ∫ x, deriv f x * deriv ψ x ∂P ≠ 0) : 0 < Var[f; P] := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ f 0 := by
    by_contra hne
    push Not at hne
    have h1 : f = fun _ => f 0 := funext hne
    rw [h1] at hκ
    simp at hκ
  exact variance_pos_of_volume_ac h.volume_ac_law hf.continuous
    (memLp_two_of_abs_le hf.continuous.measurable hB) hx

 
noncomputable def driftCoefficient (P : Measure ℝ) (f ψ : ℝ → ℝ) : ℝ :=
  -(∫ x, deriv f x * deriv ψ x ∂P) / 12

 
noncomputable def squaredWidths (J : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, cellWidth J i ^ 2

theorem squaredWidths_nonneg (J : ℕ → ℕ) (n : ℕ) : 0 ≤ squaredWidths J n :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem squaredWidths_pos (J : ℕ → ℕ) {n : ℕ} (hn : 0 < n) : 0 < squaredWidths J n :=
  sum_pos (fun i _ => pow_pos (cellWidth_pos J i) 2) ⟨0, mem_range.2 hn⟩

theorem monotone_squaredWidths (J : ℕ → ℕ) : Monotone (squaredWidths J) :=
  monotone_nat_of_le_succ fun n => by
    rw [squaredWidths, squaredWidths, sum_range_succ]
    exact le_add_of_nonneg_right (sq_nonneg _)

 
theorem tendsto_exponent {J : ℕ → ℕ} (hw : Tendsto (cellWidth J) atTop (𝓝 0)) :
    Tendsto J atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hw.eventually_lt_const (by positivity : (0 : ℝ) < (2 ^ b)⁻¹)] with i hi
  have h1 := (inv_lt_inv₀ (by positivity) (by positivity)).1 hi
  exact ((pow_lt_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 h1).le

section Grid

variable {q₀ ψ f : ℝ → ℝ} {Q₀ P : Measure ℝ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P]
  {J : ℕ → ℕ} {a B L : ℝ}

omit [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] in
theorem abs_sub_le_of_deriv_le (hf : ContDiff ℝ 1 f) (hL : ∀ y, |deriv f y| ≤ L) (y z : ℝ) :
    ‖f z - f y‖ ≤ L * |z - y| := by
  have h1 := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f) (C := L)
    (fun t _ => (hf.differentiable one_ne_zero) t) (fun t _ => hL t) (Set.mem_univ y)
    (Set.mem_univ z)
  simpa only [Real.norm_eq_abs] using h1

 
theorem tendsto_mean_displacement_div (h : SmoothRatio Q₀ P q₀ ψ) (hJ : Monotone J)
    (hw : Tendsto (cellWidth J) atTop (𝓝 0)) (hf : ContDiff ℝ 1 f) (hB : ∀ y, |f y| ≤ B)
    (hL : ∀ y, |deriv f y| ≤ L) :
    Tendsto (fun i => (∫ y, kernelDisplacement (dyadicGrid h.volume_ac hJ).kernel f i y ∂P) /
      cellWidth J i ^ 2) atTop (𝓝 (driftCoefficient P f ψ)) :=
  (tendsto_dyadic_drift h.measurable h.pos h.base (chargesCells_dyadicIndex h.volume_ac) h.contDiff
    h.law h.integrable hf hB hL).comp (tendsto_exponent hw)

 
theorem abs_mean_displacement_le (h : SmoothRatio Q₀ P q₀ ψ) (ha : 0 < a) (hJ : Monotone J)
    (hf : ContDiff ℝ 1 f) (hB : ∀ y, |f y| ≤ B) (hL : ∀ y, |deriv f y| ≤ L) (i : ℕ) :
    |∫ y, kernelDisplacement (dyadicGrid h.volume_ac hJ).kernel f i y ∂P| ≤
      L * (∫ y, unitEnvelope (deriv ψ) y ∂P) * cellWidth J i ^ 2 := by
  have h1 := norm_nextMean_dyadicGrid_le ha h.volume_ac hJ hf.continuous.stronglyMeasurable hB
    (abs_sub_le_of_deriv_le hf hL) h.contDiff h.law h.integrable i (fun _ => 0)
  rw [mul_right_comm] at h1
  exact h1

 
theorem tendsto_meanDrift_of_bounded (h : SmoothRatio Q₀ P q₀ ψ) (ha : 0 < a) (hJ : Monotone J)
    (hf : ContDiff ℝ 1 f) (hB : ∀ y, |f y| ≤ B) (hL : ∀ y, |deriv f y| ≤ L)
    (hs : Tendsto (fun n : ℕ => squaredWidths J n / √n) atTop (𝓝 0)) :
    Tendsto (meanDrift P (dyadicGrid h.volume_ac hJ).kernel f a) atTop (𝓝 0) := by
  set C := L * ∫ y, unitEnvelope (deriv ψ) y ∂P with hC
  have h1 : Tendsto (fun n : ℕ => C * (squaredWidths J n / √n)) atTop (𝓝 0) := by
    simpa using hs.const_mul C
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have h2 : |∑ i ∈ range n, ∫ y, kernelDisplacement (dyadicGrid h.volume_ac hJ).kernel f i y ∂P| ≤
      C * squaredWidths J n := by
    rw [squaredWidths, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => abs_mean_displacement_le h ha hJ hf hB hL i)
  have h3 : √(n : ℝ) / (a + n) ≤ (√n)⁻¹ := by
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hsn, Real.mul_self_sqrt hn0.le]
    linarith
  rw [Real.norm_eq_abs, meanDrift, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √(n : ℝ) / (a + n))]
  refine (mul_le_mul h3 h2 (abs_nonneg _) (by positivity)).trans_eq ?_
  ring



theorem exists_meanDrift_eq (h : SmoothRatio Q₀ P q₀ ψ) (hJ : Monotone J)
    (hw : Tendsto (cellWidth J) atTop (𝓝 0)) (hf : ContDiff ℝ 1 f) (hB : ∀ y, |f y| ≤ B)
    (hL : ∀ y, |deriv f y| ≤ L) (hκ : driftCoefficient P f ψ ≠ 0)
    (hS : Tendsto (squaredWidths J) atTop atTop) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 1) ∧ ∀ n : ℕ,
      meanDrift P (dyadicGrid h.volume_ac hJ).kernel f a n =
        r n * (driftCoefficient P f ψ * (squaredWidths J n / √n)) := by
  set κ := driftCoefficient P f ψ with hκd
  set m : ℕ → ℝ := fun i => ∫ y, kernelDisplacement (dyadicGrid h.volume_ac hJ).kernel f i y ∂P
    with hm
  have h1 : Tendsto (fun i => m i / cellWidth J i ^ 2) atTop (𝓝 κ) :=
    tendsto_mean_displacement_div h hJ hw hf hB hL
  have h2 : (fun i => m i - κ * cellWidth J i ^ 2) =o[atTop] fun i => cellWidth J i ^ 2 := by
    refine (Asymptotics.isLittleO_iff_tendsto fun i hi => ?_).2 ?_
    · exact absurd hi (pow_pos (cellWidth_pos J i) 2).ne'
    · have h3 := h1.sub_const κ
      rw [sub_self] at h3
      refine h3.congr fun i => ?_
      rw [sub_div, mul_div_cancel_right₀ _ (pow_pos (cellWidth_pos J i) 2).ne']
  have h3 := h2.sum_range (fun i => sq_nonneg _) hS
  have h4 : Tendsto (fun n => (∑ i ∈ range n, m i) / squaredWidths J n) atTop (𝓝 κ) := by
    have h5 := h3.tendsto_div_nhds_zero.add_const κ
    rw [zero_add] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h6 := (squaredWidths_pos J hn).ne'
    rw [sum_sub_distrib, ← mul_sum]
    change (_ - κ * squaredWidths J n) / squaredWidths J n + κ = _
    field_simp
    ring
  refine ⟨fun n => n / (n + a) * ((∑ i ∈ range n, m i) / squaredWidths J n / κ), ?_, fun n => ?_⟩
  · have h5 := (tendsto_natCast_div_add_atTop a).mul (h4.div_const κ)
    rwa [div_self hκ, one_mul] at h5
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [meanDrift]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h6 := (squaredWidths_pos J hn).ne'
    have h7 : (n : ℝ) / √n = √n := Real.div_sqrt
    calc meanDrift P (dyadicGrid h.volume_ac hJ).kernel f a n
        = n / √n / (a + n) * ∑ i ∈ range n, m i := by rw [h7]; rfl
      _ = _ := by
        rw [add_comm a]
        field_simp

variable (h : SmoothRatio Q₀ P q₀ ψ) (ha : 0 < a) (hJ : Monotone J)
  (hw : Tendsto (cellWidth J) atTop (𝓝 0)) (hf : ContDiff ℝ 1 f) (hB : ∀ y, |f y| ≤ B)
  (hL : ∀ y, |deriv f y| ≤ L) (hσ : 0 < Var[f; P]) (hκ : driftCoefficient P f ψ ≠ 0)
  {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)

include hw hf hB hL hσ hκ hα in




theorem tendsto_coverage_dyadicGrid :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, f y ∂P ∈
      equalTailed (((dyadicGrid h.volume_ac hJ).rule ha).terminalLaw f n (samplePrefix n ω)) α} -
        shiftedMass α (driftCoefficient P f ψ * (squaredWidths J n / √n) / √Var[f; P]))
          atTop (𝓝 0) := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have h1 := tendsto_coverage_nestedRule ha (dyadicGrid h.volume_ac hJ).nestedKernels
    hf.continuous.measurable hB hσ
    (movesAtMost_dyadicGrid ha h.volume_ac hJ (abs_sub_le_of_deriv_le hf hL))
    (fun n => mul_nonneg hL0 (cellWidth_pos J n).le) (by simpa using hw.const_mul L) hα
  rcases tendsto_atTop_of_monotone (monotone_squaredWidths J) with hS | ⟨l, hS⟩
  · obtain ⟨r, hr, hd⟩ := exists_meanDrift_eq (a := a) h hJ hw hf hB hL hκ hS
    have h2 := tendsto_shiftedMass_mul_sub hα hr
      (u := fun n : ℕ => driftCoefficient P f ψ * (squaredWidths J n / √n) / √Var[f; P])
    refine (zero_add (0 : ℝ) ▸ h1.add h2).congr fun n => ?_
    rw [hd, mul_div_assoc]
    exact sub_add_sub_cancel _ _ _
  · have h2 : Tendsto (fun n : ℕ => squaredWidths J n / √n) atTop (𝓝 0) :=
      hS.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h3 := (tendsto_shiftedMass_iff hα).2 (by
      simpa using (tendsto_meanDrift_of_bounded h ha hJ hf hB hL h2).div_const √Var[f; P])
    have h4 := (tendsto_shiftedMass_iff hα).2 (by
      simpa using (h2.const_mul (driftCoefficient P f ψ)).div_const √Var[f; P])
    have h5 := h3.sub h4
    rw [sub_self] at h5
    refine (zero_add (0 : ℝ) ▸ h1.add h5).congr fun n => ?_
    exact sub_add_sub_cancel _ _ _

include hw hf hB hL hσ hκ hα in


theorem tendsto_coverage_dyadicGrid_iff :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, f y ∂P ∈
      equalTailed (((dyadicGrid h.volume_ac hJ).rule ha).terminalLaw f n (samplePrefix n ω)) α})
        atTop (𝓝 (1 - α)) ↔
    Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i ^ 2) / √n) atTop (𝓝 0) := by
  have hs : √Var[f; P] ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
  rw [tendsto_iff_shift_of_sub hα (tendsto_coverage_dyadicGrid h ha hJ hw hf hB hL hσ hκ hα)]
  constructor <;> intro h1
  · have h2 := h1.const_mul (√Var[f; P] / driftCoefficient P f ψ)
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    rw [squaredWidths]
    field_simp
  · have h2 : Tendsto (fun n : ℕ => squaredWidths J n / √n) atTop (𝓝 0) := h1
    simpa using (h2.const_mul (driftCoefficient P f ψ)).div_const √Var[f; P]

include hw hf hB hL hσ hκ hα in



theorem limsup_coverage_dyadicGrid_le {s : ℝ} (hs : 0 < s)
    (hS : ∀ᶠ n : ℕ in atTop, s ≤ (∑ i ∈ range n, cellWidth J i ^ 2) / √n) :
    limsup (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
      equalTailed (((dyadicGrid h.volume_ac hJ).rule ha).terminalLaw f n (samplePrefix n ω)) α})
        atTop ≤ ENNReal.ofReal (shiftedMass α (|driftCoefficient P f ψ| * s / √Var[f; P])) ∧
    shiftedMass α (|driftCoefficient P f ψ| * s / √Var[f; P]) < 1 - α := by
  have hv : 0 < √Var[f; P] := Real.sqrt_pos.2 hσ
  have hd : 0 < |driftCoefficient P f ψ| * s / √Var[f; P] :=
    div_pos (mul_pos (abs_pos.2 hκ) hs) hv
  refine ⟨ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_, shiftedMass_lt hα hd.ne'⟩
  have h1 := eventually_le_of_sub hα (tendsto_coverage_dyadicGrid h ha hJ hw hf hB hL hσ hκ hα)
    hd.le (hS.mono fun n hn => ?_) (NNReal.coe_pos.2 hε)
  · refine limsup_le_of_le (h := h1.mono fun n hn => ?_)
    rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (shiftedMass_nonneg hα _) ε.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hn
  · have h2 : 0 ≤ squaredWidths J n / √n := div_nonneg (squaredWidths_nonneg J n)
      (Real.sqrt_nonneg _)
    rw [abs_div, abs_mul, abs_of_pos hv, abs_of_nonneg h2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (abs_nonneg _)) hv.le

include hw hf hB hL hσ hκ hα in
 
theorem tendsto_coverage_dyadicGrid_zero
    (hS : Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i ^ 2) / √n) atTop atTop) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
      equalTailed (((dyadicGrid h.volume_ac hJ).rule ha).terminalLaw f n (samplePrefix n ω)) α})
        atTop (𝓝 0) := by
  have hv : 0 < √Var[f; P] := Real.sqrt_pos.2 hσ
  have h1 := tendsto_zero_of_sub hα (tendsto_coverage_dyadicGrid h ha hJ hw hf hB hL hσ hκ hα) (by
    refine ((hS.const_mul_atTop (abs_pos.2 hκ)).atTop_div_const hv).congr fun n => ?_
    have h2 : 0 ≤ squaredWidths J n / √n := div_nonneg (squaredWidths_nonneg J n)
      (Real.sqrt_nonneg _)
    rw [abs_div, abs_mul, abs_of_pos hv, abs_of_nonneg h2]
    rfl)
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_zero] at h2
  exact h2.congr fun n => ofReal_measureReal (measure_ne_top _ _)

end Grid

 
theorem sum_succ_rpow_neg_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) (n : ℕ) :
    (1 - δ) * ∑ i ∈ range n, ((i : ℝ) + 1) ^ (-δ) ≤ (n : ℝ) ^ (1 - δ) := by
  induction n with
  | zero =>
    rw [range_zero, sum_empty, mul_zero]
    positivity
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    refine (add_le_add_left ih _).trans ?_
    have h0 : (0 : ℝ) < n + 1 := by positivity
    have h1 := rpow_one_add_le_one_add_mul_self (s := -((n : ℝ) + 1)⁻¹) (p := 1 - δ)
      (by rw [neg_le_neg_iff]; exact inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))
      (by linarith) (by linarith)
    have h2 : 1 + -((n : ℝ) + 1)⁻¹ = n / (n + 1) := by
      field_simp
      ring
    rw [h2, Real.div_rpow n.cast_nonneg h0.le, div_le_iff₀ (Real.rpow_pos_of_pos h0 _)] at h1
    have h3 : ((n : ℝ) + 1) ^ (-δ) = ((n : ℝ) + 1) ^ (1 - δ) * ((n : ℝ) + 1)⁻¹ := by
      rw [← Real.rpow_neg_one ((n : ℝ) + 1), ← Real.rpow_add h0]
      congr 1
      ring
    push_cast
    rw [h3]
    nlinarith

section PowerLaws

variable {J : ℕ → ℕ} {γ c C : ℝ}

 
theorem PowerLaw.le_squaredWidths_div (h : PowerLaw J γ c C) (hc : 0 ≤ c) (hγ : 0 ≤ γ) {n : ℕ}
    (hn : 0 < n) :
    c ^ 2 * (n : ℝ) ^ (1 / 2 - 2 * γ) ≤ (∑ i ∈ range n, cellWidth J i ^ 2) / √n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ i ∈ range n, c ^ 2 * (n : ℝ) ^ (-(2 * γ)) ≤ cellWidth J i ^ 2 := fun i hi => by
    have h2 : (n : ℝ) ^ (-γ) ≤ ((i : ℝ) + 1) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast mem_range.1 hi) (by linarith)
    have h3 : c * (n : ℝ) ^ (-γ) ≤ cellWidth J i :=
      (mul_le_mul_of_nonneg_left h2 hc).trans (h i).1
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    rwa [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-γ)) 2, ← Real.rpow_mul hn0.le,
      (by push_cast; ring : -γ * ((2 : ℕ) : ℝ) = -(2 * γ))] at h4
  have h5 := card_nsmul_le_sum (range n) _ _ h1
  rw [card_range, nsmul_eq_mul] at h5
  rw [le_div_iff₀ (Real.sqrt_pos.2 hn0)]
  refine le_trans (le_of_eq ?_) h5
  have h6 : (n : ℝ) ^ (1 / 2 - 2 * γ) * √n = n * (n : ℝ) ^ (-(2 * γ)) := by
    nth_rewrite 3 [← Real.rpow_one (n : ℝ)]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
    congr 1
    ring
  rw [mul_assoc, h6]
  ring

theorem PowerLaw.tendsto_squaredWidths_div (h : PowerLaw J γ c C) (hc : 0 < c) (hγ : 0 ≤ γ)
    (hγ' : γ < 1 / 4) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i ^ 2) / √n) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => c ^ 2 * (n : ℝ) ^ (1 / 2 - 2 * γ)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact h.le_squaredWidths_div hc.le hγ hn



theorem PowerLaw.squaredWidths_div_le (h : PowerLaw J γ c C) (hγ : 0 ≤ γ) (hγ' : γ < 1 / 2)
    {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ range n, cellWidth J i ^ 2) / √n ≤
      C ^ 2 / (1 - 2 * γ) * (n : ℝ) ^ (1 / 2 - 2 * γ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < 1 - 2 * γ := by linarith
  have h1 (i : ℕ) : cellWidth J i ^ 2 ≤ C ^ 2 * ((i : ℝ) + 1) ^ (-(2 * γ)) := by
    have h4 := pow_le_pow_left₀ (cellWidth_pos J i).le (h i).2 2
    have h0 : (0 : ℝ) < i + 1 := by positivity
    rwa [mul_pow, ← Real.rpow_natCast (((i : ℝ) + 1) ^ (-γ)) 2, ← Real.rpow_mul h0.le,
      (by push_cast; ring : -γ * ((2 : ℕ) : ℝ) = -(2 * γ))] at h4
  have h2 := sum_succ_rpow_neg_le (δ := 2 * γ) (by linarith) (by linarith) n
  have h3 : ∑ i ∈ range n, cellWidth J i ^ 2 ≤ C ^ 2 / (1 - 2 * γ) * (n : ℝ) ^ (1 - 2 * γ) := by
    refine (sum_le_sum fun i _ => h1 i).trans ?_
    rw [← mul_sum, div_mul_eq_mul_div, le_div_iff₀ hd, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rwa [mul_comm]) (sq_nonneg C)
  rw [div_le_iff₀ (Real.sqrt_pos.2 hn0)]
  refine h3.trans_eq ?_
  rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
  congr 2
  ring

theorem PowerLaw.tendsto_squaredWidths (h : PowerLaw J γ c C) (hc : 0 < c) (hγ : 0 ≤ γ)
    (hγ' : γ ≤ 1 / 4) : Tendsto (squaredWidths J) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => c ^ 2 * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := h.le_squaredWidths_div hc.le hγ hn
  rw [le_div_iff₀ (Real.sqrt_pos.2 hn0)] at h2
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) h2
  exact le_mul_of_one_le_right (sq_nonneg c)
    (Real.one_le_rpow (by exact_mod_cast hn) (by linarith))

end PowerLaws

section DriftOrder

variable {q₀ ψ f : ℝ → ℝ} {Q₀ P : Measure ℝ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P]
  {J : ℕ → ℕ} {a B L γ c C : ℝ} (h : SmoothRatio Q₀ P q₀ ψ) (ha : 0 < a) (hJ : Monotone J)
  (hf : ContDiff ℝ 1 f) (hB : ∀ y, |f y| ≤ B) (hL : ∀ y, |deriv f y| ≤ L)
  (hκ : driftCoefficient P f ψ ≠ 0)

include hf hB hL hκ in



theorem exists_meanDrift_bounds (hp : PowerLaw J γ c C) (hc : 0 < c) (hγ : 0 < γ)
    (hγ' : γ ≤ 1 / 4) : ∃ A₁ A₂ : ℝ, 0 < A₁ ∧ 0 < A₂ ∧ ∀ᶠ n : ℕ in atTop,
      A₁ * (n : ℝ) ^ (1 / 2 - 2 * γ) ≤
        meanDrift P (dyadicGrid h.volume_ac hJ).kernel f a n / driftCoefficient P f ψ ∧
      meanDrift P (dyadicGrid h.volume_ac hJ).kernel f a n / driftCoefficient P f ψ ≤
        A₂ * (n : ℝ) ^ (1 / 2 - 2 * γ) := by
  obtain ⟨r, hr, hd⟩ := exists_meanDrift_eq (a := a) h hJ (hp.tendsto_cellWidth hγ) hf hB hL hκ
    (hp.tendsto_squaredWidths hc hγ.le hγ')
  have hC : 0 < C := by
    have h1 := hp 0
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h1
    exact (cellWidth_pos J 0).trans_le h1.2
  have hg : 0 < 1 - 2 * γ := by linarith
  refine ⟨1 / 2 * c ^ 2, 2 * (C ^ 2 / (1 - 2 * γ)), by positivity, by positivity, ?_⟩
  filter_upwards [hr.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
    hr.eventually_lt_const (by norm_num : (1 : ℝ) < 2), eventually_gt_atTop 0] with n h1 h2 hn
  have h3 : meanDrift P (dyadicGrid h.volume_ac hJ).kernel f a n / driftCoefficient P f ψ =
      r n * (squaredWidths J n / √n) := by
    rw [hd]
    field_simp
  have h4 := hp.le_squaredWidths_div hc.le hγ.le hn
  have h5 := hp.squaredWidths_div_le hγ.le (by linarith) hn
  have h6 : 0 ≤ c ^ 2 * (n : ℝ) ^ (1 / 2 - 2 * γ) := by positivity
  rw [h3, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul h1.le h4 h6 (by linarith), mul_le_mul h2.le h5 (h6.trans h4) (by norm_num)⟩

include hf hB hL hκ in
 
theorem tendsto_abs_meanDrift (hw : Tendsto (cellWidth J) atTop (𝓝 0))
    (hS : Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i ^ 2) / √n) atTop atTop) :
    Tendsto (fun n => |meanDrift P (dyadicGrid h.volume_ac hJ).kernel f a n|) atTop atTop := by
  have hS' : Tendsto (squaredWidths J) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hS
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_le_self (squaredWidths_nonneg J n)
      (Real.one_le_sqrt.2 (by exact_mod_cast Nat.succ_le_of_lt hn))
  obtain ⟨r, hr, hd⟩ := exists_meanDrift_eq (a := a) h hJ hw hf hB hL hκ hS'
  have h1 := (continuous_abs.tendsto 1).comp hr
  rw [abs_one] at h1
  refine (h1.pos_mul_atTop one_pos (hS.const_mul_atTop (abs_pos.2 hκ))).congr fun n => ?_
  have h2 : 0 ≤ squaredWidths J n / √n := div_nonneg (squaredWidths_nonneg J n)
    (Real.sqrt_nonneg _)
  rw [hd, abs_mul, abs_mul, abs_of_nonneg h2]
  rfl

include hf hB hL hκ in


theorem centering_dyadicGrid_diverges (hw : Tendsto (cellWidth J) atTop (𝓝 0))
    (hS : Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i ^ 2) / √n) atTop atTop) :
    (∀ K : ℝ, Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P)
      {ω | |√n * (∫ y, f y ∂(((dyadicGrid h.volume_ac hJ).rule ha).opinion n (samplePrefix n ω)) -
        empMean f n (samplePrefix n ω))| ≤ K}) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => ∫ ω, (√n * (∫ y, f y ∂(((dyadicGrid h.volume_ac hJ).rule ha).opinion n
      (samplePrefix n ω)) - empMean f n (samplePrefix n ω))) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop atTop := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hfm := hf.continuous.measurable
  have hR := tendsto_integral_sq_kernelDisplacement (P := P) hfm hB
    (movesAtMost_dyadicGrid ha h.volume_ac hJ (abs_sub_le_of_deriv_le hf hL))
    (fun n => mul_nonneg hL0 (cellWidth_pos J n).le) (by simpa using hw.const_mul L)
  have hd := tendsto_abs_meanDrift (a := a) h hJ hf hB hL hκ hw hS
  exact ⟨tendsto_measure_centering_escape _ (tendsto_measure_centering_sub_meanDrift ha
      (dyadicGrid h.volume_ac hJ).nestedKernels hfm hB hR one_pos) hd,
    tendsto_integral_sq_centering_atTop ha (dyadicGrid h.volume_ac hJ).nestedKernels hfm hB hR hd⟩

end DriftOrder

section Sharpness

variable {q₀ ψ f : ℝ → ℝ} {Q₀ P : Measure ℝ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P]
  {J : ℕ → ℕ} {a B L : ℝ}





theorem refining_grid_sharpness (h : SmoothRatio Q₀ P q₀ ψ) (ha : 0 < a) (hJ : Monotone J)
    {γ c C : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hp : PowerLaw J γ c C) (hf : ContDiff ℝ 1 f)
    (hB : ∀ y, |f y| ≤ B) (hL : ∀ y, |deriv f y| ≤ L)
    (hκ : ∫ x, deriv f x * deriv ψ x ∂P ≠ 0) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (1 / 4 < γ → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
      equalTailed (((dyadicGrid h.volume_ac hJ).rule ha).terminalLaw f n (samplePrefix n ω)) α})
        atTop (𝓝 (ENNReal.ofReal (1 - α)))) ∧
    (γ = 1 / 4 → limsup (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
      equalTailed (((dyadicGrid h.volume_ac hJ).rule ha).terminalLaw f n (samplePrefix n ω)) α})
        atTop < ENNReal.ofReal (1 - α)) ∧
    (γ < 1 / 4 → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, f y ∂P ∈
      equalTailed (((dyadicGrid h.volume_ac hJ).rule ha).terminalLaw f n (samplePrefix n ω)) α})
        atTop (𝓝 0)) := by
  have hσ := h.variance_pos hf hB hκ
  have hw := hp.tendsto_cellWidth hγ
  have hκ' : driftCoefficient P f ψ ≠ 0 := div_ne_zero (neg_ne_zero.2 hκ) (by norm_num)
  refine ⟨fun hγ' => ?_, fun hγ' => ?_, fun hγ' => ?_⟩
  · have h1 := (tendsto_coverage_dyadicGrid_iff h ha hJ hw hf hB hL hσ hκ' hα).2
      (hp.tendsto_sum_cellWidth_sq hγ')
    exact (ENNReal.tendsto_ofReal h1).congr fun n => ofReal_measureReal (measure_ne_top _ _)
  · obtain ⟨h1, h2⟩ := limsup_coverage_dyadicGrid_le h ha hJ hw hf hB hL hσ hκ' hα
      (s := c ^ 2) (by positivity) (by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have h3 := hp.le_squaredWidths_div hc.le hγ.le hn
        rwa [hγ', (by norm_num : (1 : ℝ) / 2 - 2 * (1 / 4) = 0), Real.rpow_zero, mul_one] at h3)
    exact h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hα.2])).2 h2)
  · exact tendsto_coverage_dyadicGrid_zero h ha hJ hw hf hB hL hσ hκ' hα
      (hp.tendsto_squaredWidths_div hc hγ.le hγ')

end Sharpness

end CovarianceLoss.Intervention
