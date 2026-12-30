import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence














namespace CovarianceLoss.Intervention

open MeasureTheory Filter Set
open scoped Topology



structure UnitLimit (G : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  continuous : ∀ j, Continuous (G j)
  bounded : ∃ C, ∀ᶠ j in atTop, ∀ s ∈ Icc (0 : ℝ) 1, |G j s| ≤ C
  tendsto : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun j => G j s) atTop (𝓝 (g s))

namespace UnitLimit

variable {G H : ℕ → ℝ → ℝ} {g h : ℝ → ℝ}

theorem mul (hG : UnitLimit G g) (hH : UnitLimit H h) :
    UnitLimit (fun j s => G j s * H j s) fun s => g s * h s where
  continuous j := (hG.continuous j).mul (hH.continuous j)
  bounded := by
    obtain ⟨C, hC⟩ := hG.bounded
    obtain ⟨D, hD⟩ := hH.bounded
    refine ⟨C * D, ?_⟩
    filter_upwards [hC, hD] with j h1 h2 s hs
    rw [abs_mul]
    exact mul_le_mul (h1 s hs) (h2 s hs) (abs_nonneg _) ((abs_nonneg _).trans (h1 s hs))
  tendsto s hs := (hG.tendsto s hs).mul (hH.tendsto s hs)

theorem tendsto_integral (hG : UnitLimit G g) :
    Tendsto (fun j => ∫ s in (0 : ℝ)..1, G j s) atTop (𝓝 (∫ s in (0 : ℝ)..1, g s)) := by
  obtain ⟨C, hC⟩ := hG.bounded
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun j => (hG.continuous j).aestronglyMeasurable) ?_
    intervalIntegrable_const ?_
  · filter_upwards [hC] with j hj
    refine ae_of_all _ fun s hs => ?_
    rw [uIoc_of_le zero_le_one] at hs
    exact hj s ⟨hs.1.le, hs.2⟩
  · refine ae_of_all _ fun s hs => ?_
    rw [uIoc_of_le zero_le_one] at hs
    exact hG.tendsto s ⟨hs.1.le, hs.2⟩

end UnitLimit

 
structure WeightLimit (p : ℕ → ℝ → ℝ) (c : ℝ) : Prop where
  integrable : ∀ j, IntervalIntegrable (p j) volume 0 1
  tendsto : Tendsto (fun j => ∫ s in (0 : ℝ)..1, |p j s - c|) atTop (𝓝 0)

 
theorem UnitLimit.tendsto_integral_mul {G p : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {c : ℝ} (hG : UnitLimit G g)
    (hp : WeightLimit p c) :
    Tendsto (fun j => ∫ s in (0 : ℝ)..1, G j s * p j s) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, g s * c)) := by
  obtain ⟨C, hC⟩ := hG.bounded
  have hi (j : ℕ) : IntervalIntegrable (fun s => p j s - c) volume 0 1 :=
    (hp.integrable j).sub intervalIntegrable_const
  have h1 : Tendsto (fun j => ∫ s in (0 : ℝ)..1, G j s * c) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, g s * c)) := by
    simp_rw [intervalIntegral.integral_mul_const]
    exact hG.tendsto_integral.mul_const c
  have h2 : Tendsto (fun j => ∫ s in (0 : ℝ)..1, G j s * (p j s - c)) atTop (𝓝 0) := by
    have h3 := hp.tendsto.const_mul C
    rw [mul_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hC] with j hj
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hi j).continuousOn_mul (hG.continuous j).continuousOn).norm ((hi j).abs.const_mul C)
      fun s hs => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hj s hs) (abs_nonneg _)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun j => ?_
  have i1 : IntervalIntegrable (fun s => G j s * c) volume 0 1 :=
    ((hG.continuous j).mul continuous_const).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => G j s * (p j s - c)) volume 0 1 :=
    (hi j).continuousOn_mul (hG.continuous j).continuousOn
  rw [← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_congr fun s _ => ?_
  ring

section Cells

variable {l w : ℕ → ℝ} {x : ℝ}

 
theorem eventually_mem_of_cell (hl : Tendsto l atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 0))
    {U : Set ℝ} (hU : U ∈ 𝓝 x) : ∀ᶠ j in atTop, ∀ s ∈ Icc (0 : ℝ) 1, l j + w j * s ∈ U := by
  obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 hU
  have h1 := Metric.tendsto_nhds.1 hl (ε / 2) (by positivity)
  have h2 := Metric.tendsto_nhds.1 hw (ε / 2) (by positivity)
  filter_upwards [h1, h2] with j h3 h4 s hs
  refine hU ?_
  rw [Metric.mem_ball, Real.dist_eq]
  rw [Real.dist_eq] at h3
  rw [Real.dist_eq, sub_zero] at h4
  have h5 : |w j * s| ≤ |w j| := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hs.2
  have h6 : l j + w j * s - x = l j - x + w j * s := by ring
  rw [h6]
  linarith [abs_add_le (l j - x) (w j * s)]

theorem unitLimit_comp {q : ℝ → ℝ} (hq : Continuous q) (hl : Tendsto l atTop (𝓝 x))
    (hw : Tendsto w atTop (𝓝 0)) :
    UnitLimit (fun j s => q (l j + w j * s)) fun _ => q x where
  continuous j := hq.comp (continuous_const.add (continuous_const.mul continuous_id))
  bounded := by
    refine ⟨|q x| + 1, ?_⟩
    have hU : {y | |q y| < |q x| + 1} ∈ 𝓝 x :=
      (continuous_abs.comp hq).continuousAt.eventually_lt continuousAt_const (lt_add_one _)
    filter_upwards [eventually_mem_of_cell hl hw hU] with j hj s hs using (hj s hs).le
  tendsto s _ := by
    have h1 : Tendsto (fun j => l j + w j * s) atTop (𝓝 x) := by
      simpa using hl.add (hw.mul_const s)
    exact (hq.tendsto x).comp h1

 
theorem weightLimit_comp {q : ℝ → ℝ} (hq : Continuous q) (hl : Tendsto l atTop (𝓝 x))
    (hw : Tendsto w atTop (𝓝 0)) : WeightLimit (fun j s => q (l j + w j * s)) (q x) where
  integrable j := ((unitLimit_comp hq hl hw).continuous j).intervalIntegrable _ _
  tendsto := by
    have hc : Continuous fun y => |q y - q x| := (hq.sub continuous_const).abs
    have h := (unitLimit_comp hc hl hw).tendsto_integral
    simpa only [sub_self, abs_zero, intervalIntegral.integral_zero] using h

 
noncomputable def cellSlope (f : ℝ → ℝ) (l w s : ℝ) : ℝ :=
  (f (l + w * s) - f l) / w

theorem unitLimit_cellSlope {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hl : Tendsto l atTop (𝓝 x))
    (hw : Tendsto w atTop (𝓝 0)) (hw0 : ∀ j, 0 < w j) :
    UnitLimit (fun j => cellSlope f (l j) (w j)) fun s => deriv f x * s where
  continuous j := ((hf.continuous.comp
    (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const).div_const _
  bounded := by
    obtain ⟨K, U, hU, hK⟩ :=
      ((hf.hasStrictDerivAt (x := x) one_ne_zero).hasStrictFDerivAt).exists_lipschitzOnWith
    refine ⟨K, ?_⟩
    filter_upwards [eventually_mem_of_cell hl hw hU] with j hj s hs
    have h1 := hK.dist_le_mul _ (hj s hs) _ (by simpa using hj 0 ⟨le_rfl, zero_le_one⟩)
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (hw0 j),
      abs_of_nonneg hs.1] at h1
    rw [cellSlope, abs_div, abs_of_pos (hw0 j), div_le_iff₀ (hw0 j)]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
    exact mul_le_of_le_one_right (hw0 j).le hs.2
  tendsto s hs := by
    have h1 := ((hf.hasStrictDerivAt (x := x) one_ne_zero).hasStrictFDerivAt).isLittleO
    have h2 : Tendsto (fun j => (l j + w j * s, l j)) atTop (𝓝 (x, x)) := by
      refine Tendsto.prodMk_nhds ?_ hl
      simpa using hl.add (hw.mul_const s)
    have h3 := h1.comp_tendsto h2
    have h4 : (fun j => w j * s) =O[atTop] w :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun j => by
        rw [norm_mul, one_mul, Real.norm_of_nonneg hs.1]
        exact mul_le_of_le_one_right (norm_nonneg _) hs.2)
    have h5 : (fun j => f (l j + w j * s) - f (l j) - w j * s * deriv f x) =o[atTop] w := by
      refine (Asymptotics.IsLittleO.congr h3 (fun j => ?_) fun j => ?_).trans_isBigO h4
      · simp
      · simp
    have h6 := h5.tendsto_div_nhds_zero.add_const (deriv f x * s)
    rw [zero_add] at h6
    refine h6.congr fun j => ?_
    have h7 := (hw0 j).ne'
    rw [cellSlope]
    field_simp
    ring

end Cells

 
noncomputable def cellMean (p f : ℝ → ℝ) (l w : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, f (l + w * s) * p (l + w * s)) / ∫ s in (0 : ℝ)..1, p (l + w * s)

theorem integral_unit_pos {p : ℝ → ℝ} {l w : ℝ}
    (hp : IntervalIntegrable (fun s => p (l + w * s)) volume 0 1) (h0 : ∀ y, 0 < p y) :
    0 < ∫ s in (0 : ℝ)..1, p (l + w * s) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on hp (fun _ _ => h0 _) one_pos




theorem cellMean_sub_cellMean {f q r : ℝ → ℝ} (hf : Continuous f) (hr : Continuous r)
    (hq0 : ∀ y, 0 < q y) (hr0 : ∀ y, 0 < r y) {l w : ℝ} (hw : 0 < w)
    (iq : IntervalIntegrable (fun s => q (l + w * s)) volume 0 1) :
    cellMean q f l w - cellMean (fun y => r y * q y) f l w =
      w ^ 2 * (((∫ s in (0 : ℝ)..1, cellSlope f l w s * q (l + w * s)) *
          (∫ s in (0 : ℝ)..1, cellSlope r l w s * q (l + w * s)) -
        (∫ s in (0 : ℝ)..1, cellSlope f l w s * cellSlope r l w s * q (l + w * s)) *
          ∫ s in (0 : ℝ)..1, q (l + w * s)) /
        ((∫ s in (0 : ℝ)..1, q (l + w * s)) *
          ∫ s in (0 : ℝ)..1, r (l + w * s) * q (l + w * s))) := by
  have hc : Continuous fun s : ℝ => l + w * s :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hF : Continuous (cellSlope f l w) := ((hf.comp hc).sub continuous_const).div_const _
  have hR : Continuous (cellSlope r l w) := ((hr.comp hc).sub continuous_const).div_const _
  have ef (s : ℝ) : f (l + w * s) = f l + w * cellSlope f l w s := by
    rw [cellSlope]
    field_simp
    ring
  have er (s : ℝ) : r (l + w * s) = r l + w * cellSlope r l w s := by
    rw [cellSlope]
    field_simp
    ring
  have iF : IntervalIntegrable (fun s => cellSlope f l w s * q (l + w * s)) volume (0 : ℝ) 1 :=
    iq.continuousOn_mul hF.continuousOn
  have iR : IntervalIntegrable (fun s => cellSlope r l w s * q (l + w * s)) volume (0 : ℝ) 1 :=
    iq.continuousOn_mul hR.continuousOn
  have iC : IntervalIntegrable (fun s => cellSlope f l w s * cellSlope r l w s * q (l + w * s))
      volume (0 : ℝ) 1 := iq.continuousOn_mul (hF.mul hR).continuousOn
  set A := ∫ s in (0 : ℝ)..1, cellSlope f l w s * q (l + w * s) with hA
  set B := ∫ s in (0 : ℝ)..1, cellSlope r l w s * q (l + w * s) with hB
  set C := ∫ s in (0 : ℝ)..1, cellSlope f l w s * cellSlope r l w s * q (l + w * s) with hC
  set D := ∫ s in (0 : ℝ)..1, q (l + w * s) with hD
  have h1 : ∫ s in (0 : ℝ)..1, f (l + w * s) * q (l + w * s) = f l * D + w * A := by
    rw [hD, hA, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (iq.const_mul _) (iF.const_mul _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [ef]
    ring
  have h2 : ∫ s in (0 : ℝ)..1, r (l + w * s) * q (l + w * s) = r l * D + w * B := by
    rw [hD, hB, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (iq.const_mul _) (iR.const_mul _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [er]
    ring
  have h3 : ∫ s in (0 : ℝ)..1, f (l + w * s) * (r (l + w * s) * q (l + w * s)) =
      f l * (r l * D + w * B) + w * (r l * A + w * C) := by
    have h4 : f l * (r l * D + w * B) + w * (r l * A + w * C) =
        (f l * r l) * D + (f l * w) * B + (w * r l) * A + (w * w) * C := by ring
    rw [h4, hD, hB, hA, hC]
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add (iq.const_mul _) (iR.const_mul _),
      ← intervalIntegral.integral_add ((iq.const_mul _).add (iR.const_mul _)) (iF.const_mul _),
      ← intervalIntegral.integral_add (((iq.const_mul _).add (iR.const_mul _)).add (iF.const_mul _))
        (iC.const_mul _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [ef, er]
    ring
  have hD0 : 0 < D := integral_unit_pos iq hq0
  have hE0 : 0 < r l * D + w * B := h2 ▸ integral_unit_pos (p := fun y => r y * q y)
    (iq.continuousOn_mul (hr.comp hc).continuousOn) fun y => mul_pos (hr0 y) (hq0 y)
  rw [cellMean, cellMean, h1, h2, h3, ← hD, div_sub_div _ _ hD0.ne' hE0.ne', ← mul_div_assoc]
  congr 1
  ring




theorem tendsto_cellMean_sub_of_weight {f q r : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r)
    (hq0 : ∀ y, 0 < q y) (hr0 : ∀ y, 0 < r y) {l w : ℕ → ℝ} {x c : ℝ} (hl : Tendsto l atTop (𝓝 x))
    (hw : Tendsto w atTop (𝓝 0)) (hw0 : ∀ j, 0 < w j) (hc : 0 < c)
    (hQ : WeightLimit (fun j s => q (l j + w j * s)) c) :
    Tendsto (fun j => (cellMean q f (l j) (w j) - cellMean (fun y => r y * q y) f (l j) (w j)) /
      w j ^ 2) atTop (𝓝 (-(deriv f x * (deriv r x / r x)) / 12)) := by
  have hF := unitLimit_cellSlope hf hl hw hw0
  have hR := unitLimit_cellSlope hr hl hw hw0
  have h1 := hF.tendsto_integral_mul hQ
  have h2 := hR.tendsto_integral_mul hQ
  have h3 := (hF.mul hR).tendsto_integral_mul hQ
  have h4 : Tendsto (fun j => ∫ s in (0 : ℝ)..1, q (l j + w j * s)) atTop
      (𝓝 (∫ _s in (0 : ℝ)..1, c)) := by
    have h := (unitLimit_comp (q := fun _ => 1) continuous_const hl hw).tendsto_integral_mul hQ
    simpa only [one_mul] using h
  have h5 := (unitLimit_comp hr.continuous hl hw).tendsto_integral_mul hQ
  have hr1 := hr0 x
  have h6 := ((h1.mul h2).sub (h3.mul h4)).div (h4.mul h5) (by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    positivity)
  have e1 (c d : ℝ) : ∫ s in (0 : ℝ)..1, c * s * d = c * d / 2 := by
    simp_rw [mul_right_comm c _ d]
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have e2 (c d e : ℝ) : ∫ s in (0 : ℝ)..1, c * s * (d * s) * e = c * d * e / 3 := by
    have h7 (s : ℝ) : c * s * (d * s) * e = c * d * e * s ^ 2 := by ring
    simp_rw [h7]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have h7 : -(deriv f x * (deriv r x / r x)) / 12 =
      ((∫ s in (0 : ℝ)..1, deriv f x * s * c) * (∫ s in (0 : ℝ)..1, deriv r x * s * c) -
        (∫ s in (0 : ℝ)..1, deriv f x * s * (deriv r x * s) * c) *
          ∫ _s in (0 : ℝ)..1, c) /
        ((∫ _s in (0 : ℝ)..1, c) * ∫ _s in (0 : ℝ)..1, r x * c) := by
    rw [e1, e1, e2]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    field_simp
    ring
  rw [h7]
  refine h6.congr fun j => ?_
  rw [cellMean_sub_cellMean hf.continuous hr.continuous hq0 hr0 (hw0 j) (hQ.integrable j),
    mul_div_cancel_left₀ _ (pow_ne_zero 2 (hw0 j).ne')]
  rfl

 
theorem tendsto_cellMean_sub {f q r : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hq : Continuous q)
    (hr : ContDiff ℝ 1 r) (hq0 : ∀ y, 0 < q y) (hr0 : ∀ y, 0 < r y) {l w : ℕ → ℝ} {x : ℝ}
    (hl : Tendsto l atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 0)) (hw0 : ∀ j, 0 < w j) :
    Tendsto (fun j => (cellMean q f (l j) (w j) - cellMean (fun y => r y * q y) f (l j) (w j)) /
      w j ^ 2) atTop (𝓝 (-(deriv f x * (deriv r x / r x)) / 12)) :=
  tendsto_cellMean_sub_of_weight hf hr hq0 hr0 hl hw hw0 (hq0 x) (weightLimit_comp hq hl hw)

end CovarianceLoss.Intervention
