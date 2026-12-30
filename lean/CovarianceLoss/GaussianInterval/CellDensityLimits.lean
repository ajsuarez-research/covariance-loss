import CovarianceLoss.Intervention.CellLimits























namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.Intervention
open scoped Topology

section OneCell

variable {q : ℝ → ℝ} {l w x : ℝ}

 
theorem integral_unit_eq_cell (g : ℝ → ℝ) (l : ℝ) (hw : w ≠ 0) :
    ∫ s in (0 : ℝ)..1, g (l + w * s) = w⁻¹ * ∫ y in l..(l + w), g y := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) g w l
  rw [smul_eq_mul, mul_zero, add_zero, mul_one] at h
  rw [← h, inv_mul_cancel_left₀ hw]



theorem cellError_le_windowError (hq : LocallyIntegrable q) (hw : 0 < w) (h1 : l ≤ x)
    (h2 : x ≤ l + w) :
    w⁻¹ * ∫ y in l..(l + w), |q y - q x| ≤
      2 * ((2 * w)⁻¹ * ∫ y in (x - w)..(x + w), |q y - q x|) := by
  have hi : IntervalIntegrable (fun y => |q y - q x|) volume (x - w) (x + w) :=
    ((hq.integrableOn_isCompact isCompact_uIcc).intervalIntegrable.sub
      intervalIntegrable_const).abs
  have h3 := intervalIntegral.integral_mono_interval (show x - w ≤ l by linarith)
    (show l ≤ l + w by linarith) (show l + w ≤ x + w by linarith)
    (ae_of_all _ fun _ => abs_nonneg _) hi
  have h4 : 2 * ((2 * w)⁻¹ * ∫ y in (x - w)..(x + w), |q y - q x|) =
      w⁻¹ * ∫ y in (x - w)..(x + w), |q y - q x| := by
    field_simp
  rw [h4]
  exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hw.le)

 
theorem ae_tendsto_windowError (hq : LocallyIntegrable q) : ∀ᵐ x, Tendsto
    (fun w => (2 * w)⁻¹ * ∫ y in (x - w)..(x + w), |q y - q x|) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hq 1] with x hx
  have h1 := hx (fun _ : ℝ => x) (fun w => w) tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [one_mul]
    exact Metric.mem_closedBall_self (le_of_lt hw))
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : 0 < w := hw
  rw [setAverage_eq, Real.closedBall_eq_Icc, integral_Icc_eq_integral_Ioc, Measure.real,
    Real.volume_Icc, show x + w - (x - w) = 2 * w by ring, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← intervalIntegral.integral_of_le (by linarith)]
  simp only [Real.norm_eq_abs]



theorem integral_abs_rescaledDensity_sub_one_le (c : ℝ)
    (hi : IntervalIntegrable (fun s => q (l + w * s)) volume 0 1)
    (h0 : 0 < ∫ s in (0 : ℝ)..1, q (l + w * s)) :
    ∫ s in (0 : ℝ)..1, |rescaledDensity q l w s - 1| ≤
      (∫ s in (0 : ℝ)..1, q (l + w * s))⁻¹ * ((∫ s in (0 : ℝ)..1, |q (l + w * s) - c|) +
        |c - ∫ s in (0 : ℝ)..1, q (l + w * s)|) := by
  set d := ∫ s in (0 : ℝ)..1, q (l + w * s) with hd
  have h1 (s : ℝ) : |rescaledDensity q l w s - 1| = d⁻¹ * |q (l + w * s) - d| := by
    rw [rescaledDensity, ← hd, div_sub_one h0.ne', abs_div, abs_of_pos h0, div_eq_inv_mul]
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h0.le)
  have i1 : IntervalIntegrable (fun s => |q (l + w * s) - c|) volume 0 1 :=
    (hi.sub intervalIntegrable_const).abs
  have h2 : ∫ s in (0 : ℝ)..1, (|q (l + w * s) - c| + |c - d|) =
      (∫ s in (0 : ℝ)..1, |q (l + w * s) - c|) + |c - d| := by
    rw [intervalIntegral.integral_add i1 intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, one_smul]
  rw [← h2]
  exact intervalIntegral.integral_mono_on zero_le_one (hi.sub intervalIntegrable_const).abs
    (i1.add intervalIntegrable_const) fun s _ => abs_sub_le _ _ _

end OneCell

section Sequences

variable {q f : ℝ → ℝ} {p : ℕ → ℝ → ℝ} {l w : ℕ → ℝ} {x c : ℝ}




theorem ae_weightLimit_cells (hq : Integrable q) : ∀ᵐ x, ∀ l w : ℕ → ℝ, (∀ j, 0 < w j) →
    Tendsto w atTop (𝓝 0) → (∀ j, l j ≤ x ∧ x ≤ l j + w j) →
      WeightLimit (fun j s => q (l j + w j * s)) (q x) := by
  filter_upwards [ae_tendsto_windowError hq.locallyIntegrable] with x hx l w hw0 hw hl
  refine ⟨fun j => intervalIntegrable_cell hq _ (hw0 j).ne', ?_⟩
  have h1 := (hx.comp (tendsto_nhdsWithin_iff.2 ⟨hw, Eventually.of_forall hw0⟩)).const_mul 2
  rw [mul_zero] at h1
  refine squeeze_zero (fun j => intervalIntegral.integral_nonneg zero_le_one
    fun _ _ => abs_nonneg _) (fun j => ?_) h1
  rw [integral_unit_eq_cell (fun y => |q y - q x|) (l j) (hw0 j).ne']
  exact cellError_le_windowError hq.locallyIntegrable (hw0 j) (hl j).1 (hl j).2



theorem tendsto_integral_of_weightLimit (h : WeightLimit p c) :
    Tendsto (fun j => ∫ s in (0 : ℝ)..1, p j s) atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h.tendsto
  have h1 : (∫ s in (0 : ℝ)..1, p j s) - c = ∫ s in (0 : ℝ)..1, (p j s - c) := by
    rw [intervalIntegral.integral_sub (h.integrable j) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
  rw [h1, Real.norm_eq_abs]
  exact intervalIntegral.abs_integral_le_integral_abs zero_le_one



theorem weightLimit_rescaledDensity (hc : 0 < c)
    (hQ : WeightLimit (fun j s => q (l j + w j * s)) c) :
    WeightLimit (fun j s => rescaledDensity q (l j) (w j) s) 1 := by
  refine ⟨fun j => (hQ.integrable j).div_const _, ?_⟩
  have h1 := tendsto_integral_of_weightLimit hQ
  have h2 := (h1.inv₀ hc.ne').mul (hQ.tendsto.add (h1.const_sub c).abs)
  simp only [sub_self, abs_zero, add_zero, mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun j =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _) ?_ h2
  filter_upwards [h1.eventually_const_lt hc] with j hj
  exact integral_abs_rescaledDensity_sub_one_le c (hQ.integrable j) hj



theorem tendsto_variance_of_weightLimit (h : WeightLimit p 1) :
    Tendsto (fun j => ∫ s in (0 : ℝ)..1, s * p j s) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun j => (∫ s in (0 : ℝ)..1, s ^ 2 * p j s) -
        (∫ s in (0 : ℝ)..1, s * p j s) ^ 2) atTop (𝓝 (1 / 12)) := by
  have h1 : UnitLimit (fun _ s => s) fun s => s :=
    ⟨fun _ => continuous_id, ⟨1, Eventually.of_forall fun _ s hs => by
      rw [abs_of_nonneg hs.1]
      exact hs.2⟩, fun _ _ => tendsto_const_nhds⟩
  have h2 := h1.tendsto_integral_mul h
  have h3 := (h1.mul h1).tendsto_integral_mul h
  have e1 : ∫ s in (0 : ℝ)..1, s * (1 : ℝ) = 1 / 2 := by
    simp only [mul_one, integral_id]
    norm_num
  have e2 : ∫ s in (0 : ℝ)..1, s * s * (1 : ℝ) = 1 / 3 := by
    simp only [mul_one, ← sq, integral_pow]
    norm_num
  rw [e1] at h2
  rw [e2] at h3
  refine ⟨h2, ?_⟩
  have h4 := h3.sub (h2.pow 2)
  rw [show (1 : ℝ) / 3 - (1 / 2) ^ 2 = 1 / 12 by norm_num] at h4
  simpa only [← sq] using h4



theorem eventually_abs_remainder_le (hf : DifferentiableAt ℝ f x) (hw : Tendsto w atTop (𝓝 0))
    (hl : ∀ j, l j ≤ x ∧ x ≤ l j + w j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ y ∈ Icc (l j) (l j + w j),
      |f y - f x - deriv f x * (y - x)| ≤ ε * w j := by
  have h1 := (Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 hf.hasDerivAt)) hε
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [hw.eventually_lt_const hδ] with j hj y hy
  have h3 : |y - x| ≤ w j := by
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2, (hl j).1, (hl j).2]
  have h4 := h2 (y := y) (by
    rw [Real.dist_eq]
    exact h3.trans_lt hj)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm (y - x)] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left h3 hε.le)

end Sequences

section Dyadic

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {q : ℝ → ℝ}

omit [IsProbabilityMeasure Q₀] in
 
theorem two_pow_mul_real_dyadicCell (hq : Measurable q) (hq0 : ∀ y, 0 < q y)
    (hQ : Q₀ = volume.withDensity fun y => ENNReal.ofReal (q y)) (j : ℕ) (x : ℝ) :
    2 ^ j * Q₀.real (dyadicCell j x) =
      ∫ s in (0 : ℝ)..1, q (dyadicIndex j x * (2 ^ j)⁻¹ + (2 ^ j)⁻¹ * s) := by
  have h1 := setIntegral_dyadic_cell hq hq0 (fun _ => 1) j (dyadicIndex j x)
  rw [← hQ, setIntegral_const, smul_eq_mul, mul_one] at h1
  simp only [one_mul] at h1
  rw [dyadicCell, h1, mul_inv_cancel_left₀ (by positivity)]



theorem variance_coordinate_dyadicCell (hq : Measurable q) (hq0 : ∀ y, 0 < q y)
    (hQ : Q₀ = volume.withDensity fun y => ENNReal.ofReal (q y)) (j : ℕ) (x : ℝ) :
    Var[fun y => (y - dyadicIndex j x * (2 ^ j)⁻¹) / (2 ^ j)⁻¹; Q₀[|dyadicCell j x]] =
      (∫ s in (0 : ℝ)..1, s ^ 2 *
        rescaledDensity q (dyadicIndex j x * (2 ^ j)⁻¹) (2 ^ j)⁻¹ s) -
      (∫ s in (0 : ℝ)..1, s *
        rescaledDensity q (dyadicIndex j x * (2 ^ j)⁻¹) (2 ^ j)⁻¹ s) ^ 2 := by
  have hv : volume ≪ Q₀ := hQ ▸ volume_absolutelyContinuous hq hq0
  have hA : MeasurableSet (dyadicCell j x) :=
    measurable_dyadicIndex j (measurableSet_singleton _)
  have hQA : Q₀ (dyadicCell j x) ≠ 0 := measure_cell_ne_zero hv j _
  have : IsProbabilityMeasure Q₀[|dyadicCell j x] := cond_isProbabilityMeasure hQA
  have hw : (0 : ℝ) < (2 ^ j)⁻¹ := by positivity
  set l : ℝ := dyadicIndex j x * (2 ^ j)⁻¹ with hl
  set w : ℝ := (2 ^ j)⁻¹ with hwd
  set u : ℝ → ℝ := fun y => (y - l) / w with hu
  have hum : Measurable u := (measurable_id.sub_const _).div_const _
  have hub : ∀ᵐ y ∂Q₀[|dyadicCell j x], ‖u y‖ ≤ 1 := by
    filter_upwards [ae_cond_mem hA] with y hy
    have h1 : dyadicIndex j y = dyadicIndex j x := hy
    have h2 := dyadic_cell_bounds j y
    rw [h1, ← hl, ← hwd] at h2
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [h2.1]) hw.le), div_le_one hw]
    linarith [h2.2]
  have h1 (g : ℝ → ℝ) : ∫ y, g (u y) ∂Q₀[|dyadicCell j x] =
      ∫ s in (0 : ℝ)..1, g s * rescaledDensity q l w s := by
    have h2 : ∫ y, g (u y) ∂Q₀[|dyadicCell j x] =
        Intervention.cellMean q (fun y => g (u y)) l w :=
      integral_cellKernel_dyadic hq hq0 hQ (chargesCells_dyadicIndex hv j) (fun y => g (u y)) x
    rw [h2, cellMean_eq_integral_rescaledDensity]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hu, add_sub_cancel_left, mul_div_cancel_left₀ _ hw.ne']
  rw [variance_eq_sub (MemLp.of_bound hum.aestronglyMeasurable 1 hub)]
  have h2 := h1 fun s => s ^ 2
  have h3 := h1 fun s => s
  rw [← h2, ← h3]
  rfl








theorem ae_tendsto_dyadic_density (hq : Measurable q) (hq0 : ∀ y, 0 < q y)
    (hQ : Q₀ = volume.withDensity fun y => ENNReal.ofReal (q y)) : ∀ᵐ x,
    Tendsto (fun j => 2 ^ j * ∫ y in dyadicCell j x, |q y - q x|) atTop (𝓝 0) ∧
    Tendsto (fun j => 2 ^ j * Q₀.real (dyadicCell j x)) atTop (𝓝 (q x)) ∧
    Tendsto (fun j => ∫ s in (0 : ℝ)..1,
      |rescaledDensity q (dyadicIndex j x * (2 ^ j)⁻¹) (2 ^ j)⁻¹ s - 1|) atTop (𝓝 0) ∧
    Tendsto (fun j => Var[fun y => (y - dyadicIndex j x * (2 ^ j)⁻¹) / (2 ^ j)⁻¹;
      Q₀[|dyadicCell j x]]) atTop (𝓝 (1 / 12)) := by
  filter_upwards [ae_weightLimit_dyadic (integrable_of_law hq hq0 hQ)] with x hx
  have h1 := weightLimit_rescaledDensity (hq0 x) hx
  refine ⟨hx.tendsto.congr fun j => ?_, ?_, h1.tendsto, ?_⟩
  · have hw : (0 : ℝ) < (2 ^ j)⁻¹ := by positivity
    rw [integral_unit_eq_cell (fun y => |q y - q x|) _ hw.ne', inv_inv, dyadicCell,
      preimage_dyadicIndex, add_mul, one_mul, integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith)]
  · simp_rw [two_pow_mul_real_dyadicCell hq hq0 hQ]
    exact tendsto_integral_of_weightLimit hx
  · simp_rw [variance_coordinate_dyadicCell hq hq0 hQ]
    exact (tendsto_variance_of_weightLimit h1).2

end Dyadic

end CovarianceLoss.GaussianInterval
