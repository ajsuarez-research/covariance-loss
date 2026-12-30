import CovarianceLoss.Intervention.DyadicComparison



















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped Topology

section Rescaled

variable {q r : ℝ → ℝ} {l w : ℕ → ℝ} {x c : ℝ}

 
noncomputable def rescaledDensity (q : ℝ → ℝ) (l w s : ℝ) : ℝ :=
  q (l + w * s) / ∫ t in (0 : ℝ)..1, q (l + w * t)

theorem cellMean_eq_integral_rescaledDensity (q f : ℝ → ℝ) (l w : ℝ) :
    cellMean q f l w = ∫ s in (0 : ℝ)..1, f (l + w * s) * rescaledDensity q l w s := by
  simp_rw [cellMean, rescaledDensity, ← mul_div_assoc]
  rw [intervalIntegral.integral_div]



theorem tendstoUniformlyOn_rescaledDensity (hq : Continuous q) (h0 : 0 < q x)
    (hl : Tendsto l atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 0)) :
    TendstoUniformlyOn (fun j s => rescaledDensity q (l j) (w j) s) (fun _ => 1) atTop
      (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set δ := min (q x / 2) (ε * q x / 5) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hU : {y | |q y - q x| < δ} ∈ 𝓝 x := Metric.tendsto_nhds.1 (hq.tendsto x) δ hδ
  filter_upwards [eventually_mem_of_cell hl hw hU] with j hj s hs
  have hj' : ∀ t ∈ Icc (0 : ℝ) 1, |q (l j + w j * t) - q x| < δ := hj
  have hc : Continuous fun t => q (l j + w j * t) :=
    hq.comp (continuous_const.add (continuous_const.mul continuous_id))
  set d := ∫ t in (0 : ℝ)..1, q (l j + w j * t) with hd
  have h1 : |d - q x| ≤ δ := by
    have h2 : d - q x = ∫ t in (0 : ℝ)..1, (q (l j + w j * t) - q x) := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
    rw [h2, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) fun t ht => ?_).trans_eq
      (by rw [sub_zero, abs_one, mul_one])
    rw [uIoc_of_le zero_le_one] at ht
    exact (hj' t ⟨ht.1.le, ht.2⟩).le
  have h3 : δ ≤ q x / 2 := min_le_left _ _
  have h4 : δ ≤ ε * q x / 5 := min_le_right _ _
  have hd0 : q x / 2 ≤ d := by linarith [(abs_le.1 h1).1]
  have hd1 : 0 < d := lt_of_lt_of_le (by positivity) hd0
  have h5 : rescaledDensity q (l j) (w j) s - 1 = (q (l j + w j * s) - d) / d := by
    rw [rescaledDensity, ← hd, sub_div, div_self hd1.ne']
  rw [dist_comm, Real.dist_eq, h5, abs_div, abs_of_pos hd1, div_lt_iff₀ hd1]
  have h6 : |q (l j + w j * s) - d| ≤ 2 * δ := by
    have h7 := abs_sub_le (q (l j + w j * s)) (q x) d
    rw [abs_sub_comm (q x) d] at h7
    linarith [hj' s hs]
  have h8 : ε * (q x / 2) ≤ ε * d := mul_le_mul_of_nonneg_left hd0 hε.le
  have h9 : 0 < ε * q x := by positivity
  linarith

 
theorem variance_unit_interval :
    ∫ s, s ∂(volume.restrict (Icc (0 : ℝ) 1)) = 1 / 2 ∧
      Var[fun s => s; volume.restrict (Icc (0 : ℝ) 1)] = 1 / 12 := by
  have h1 : ∫ s, s ∂(volume.restrict (Icc (0 : ℝ) 1)) = 1 / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  refine ⟨h1, ?_⟩
  rw [variance_eq_integral measurable_id'.aemeasurable, h1, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h2 (s : ℝ) : (s - 1 / 2) ^ 2 = s ^ 2 - s + 1 / 4 := by ring
  simp_rw [h2]
  have i1 : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s : ℝ => s) volume 0 1 := continuous_id.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun s : ℝ => s ^ 2 - s) volume 0 1 := i1.sub i2
  rw [intervalIntegral.integral_add i3 intervalIntegrable_const,
    intervalIntegral.integral_sub i1 i2, integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num

 
theorem tendsto_cellMean_of_weight (hr : Continuous r) (hl : Tendsto l atTop (𝓝 x))
    (hw : Tendsto w atTop (𝓝 0)) (hc : 0 < c)
    (hQ : WeightLimit (fun j s => q (l j + w j * s)) c) :
    Tendsto (fun j => cellMean q r (l j) (w j)) atTop (𝓝 (r x)) := by
  have h1 := (unitLimit_comp hr hl hw).tendsto_integral_mul hQ
  have h2 := (unitLimit_comp (q := fun _ => 1) continuous_const hl hw).tendsto_integral_mul hQ
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at h1 h2
  simp only [one_mul] at h2
  have h3 := h1.div h2 hc.ne'
  rw [mul_div_cancel_right₀ _ hc.ne'] at h3
  exact h3

end Rescaled

section Limits

variable {Q₀ P : Measure ℝ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] {q ψ f : ℝ → ℝ}
  {B : ℝ}

 
noncomputable def dyadicCell (j : ℕ) (x : ℝ) : Set ℝ :=
  dyadicIndex j ⁻¹' {dyadicIndex j x}

 
theorem tendsto_dyadic_cell_limits_of_weight (hq : Measurable q) (hq0 : ∀ y, 0 < q y)
    (hQ : Q₀ = volume.withDensity fun y => ENNReal.ofReal (q y)) (hψ : ContDiff ℝ 1 ψ)
    (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (hf : ContDiff ℝ 1 f)
    (hB : ∀ y, |f y| ≤ B) {x : ℝ}
    (hx : WeightLimit (fun j s => q (dyadicIndex j x * (2 ^ j)⁻¹ + (2 ^ j)⁻¹ * s)) (q x)) :
    Tendsto (fun j => ∫ y, Real.exp (ψ y) ∂Q₀[|dyadicCell j x]) atTop (𝓝 (Real.exp (ψ x))) ∧
    Tendsto (fun j => cov[f, fun y => Real.exp (ψ y); Q₀[|dyadicCell j x]] / ((2 ^ j)⁻¹) ^ 2)
      atTop (𝓝 (deriv f x * deriv (fun y => Real.exp (ψ y)) x / 12)) ∧
    Tendsto (fun j => (∫ y, f y ∂Q₀[|dyadicCell j x] - ∫ y, f y ∂P[|dyadicCell j x]) /
      ((2 ^ j)⁻¹) ^ 2) atTop (𝓝 (-(deriv f x * deriv ψ x) / 12)) := by
  have hr : ContDiff ℝ 1 fun y => Real.exp (ψ y) := Real.contDiff_exp.comp hψ
  have hP' : P = volume.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y) * q y) := by
    rw [hP, hQ, ← withDensity_mul _ hq.ennreal_ofReal
      hr.continuous.measurable.ennreal_ofReal]
    refine congrArg _ (funext fun y => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hq0 y).le, mul_comm]
  have hrq : Measurable fun y => Real.exp (ψ y) * q y := hr.continuous.measurable.mul hq
  have hrq0 (y : ℝ) : 0 < Real.exp (ψ y) * q y := mul_pos (Real.exp_pos _) (hq0 y)
  have hvQ : volume ≪ Q₀ := hQ ▸ volume_absolutelyContinuous hq hq0
  have hvP : volume ≪ P := hP' ▸ volume_absolutelyContinuous hrq hrq0
  have hl := tendsto_dyadic_lower x
  have hw := tendsto_inv_two_pow
  have hQi (g : ℝ → ℝ) (j : ℕ) : ∫ y, g y ∂Q₀[|dyadicCell j x] =
      cellMean q g (dyadicIndex j x * (2 ^ j)⁻¹) (2 ^ j)⁻¹ :=
    integral_cellKernel_dyadic hq hq0 hQ (chargesCells_dyadicIndex hvQ j) g x
  have hPi (g : ℝ → ℝ) (j : ℕ) : ∫ y, g y ∂P[|dyadicCell j x] =
      cellMean (fun y => Real.exp (ψ y) * q y) g (dyadicIndex j x * (2 ^ j)⁻¹) (2 ^ j)⁻¹ :=
    integral_cellKernel_dyadic hrq hrq0 hP' (chargesCells_dyadicIndex hvP j) g x
  have hd : deriv (fun y => Real.exp (ψ y)) x = Real.exp (ψ x) * deriv ψ x :=
    deriv_exp ((hψ.differentiable one_ne_zero) x)
  have h1 : Tendsto (fun j => ∫ y, Real.exp (ψ y) ∂Q₀[|dyadicCell j x]) atTop
      (𝓝 (Real.exp (ψ x))) := by
    simp_rw [hQi]
    exact tendsto_cellMean_of_weight hr.continuous hl hw (hq0 x) hx
  have h3 : Tendsto (fun j => (∫ y, f y ∂Q₀[|dyadicCell j x] - ∫ y, f y ∂P[|dyadicCell j x]) /
      ((2 ^ j)⁻¹) ^ 2) atTop (𝓝 (-(deriv f x * deriv ψ x) / 12)) := by
    have h4 := tendsto_cellMean_sub_of_weight hf hr hq0 (fun y => Real.exp_pos (ψ y)) hl hw
      (fun j => by positivity) (hq0 x) hx
    rw [hd, mul_div_cancel_left₀ _ (Real.exp_pos _).ne'] at h4
    simp_rw [hQi, hPi]
    exact h4
  refine ⟨h1, ?_, h3⟩
  have h5 := (h3.mul h1).neg
  have h6 : -(-(deriv f x * deriv ψ x) / 12 * Real.exp (ψ x)) =
      deriv f x * deriv (fun y => Real.exp (ψ y)) x / 12 := by
    rw [hd]
    ring
  rw [h6] at h5
  refine h5.congr fun j => ?_
  have hA : MeasurableSet (dyadicCell j x) :=
    measurable_dyadicIndex j (measurableSet_singleton _)
  have hQA : Q₀ (dyadicCell j x) ≠ 0 := measure_cell_ne_zero hvQ j _
  have h7 := (integral_cond_sub_eq_covariance hψ.continuous.measurable hP hA hQA
    hf.continuous.measurable hB).2
  have h8 := (integral_exp_cond_pos hψ.continuous.measurable hP hQA).ne'
  rw [h7]
  field_simp




theorem tendsto_dyadic_cell_limits (hq : Continuous q) (hq0 : ∀ y, 0 < q y)
    (hQ : Q₀ = volume.withDensity fun y => ENNReal.ofReal (q y)) (hψ : ContDiff ℝ 1 ψ)
    (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (hf : ContDiff ℝ 1 f)
    (hB : ∀ y, |f y| ≤ B) (x : ℝ) :
    Tendsto (fun j => ∫ y, Real.exp (ψ y) ∂Q₀[|dyadicCell j x]) atTop (𝓝 (Real.exp (ψ x))) ∧
    Tendsto (fun j => cov[f, fun y => Real.exp (ψ y); Q₀[|dyadicCell j x]] / ((2 ^ j)⁻¹) ^ 2)
      atTop (𝓝 (deriv f x * deriv (fun y => Real.exp (ψ y)) x / 12)) ∧
    Tendsto (fun j => (∫ y, f y ∂Q₀[|dyadicCell j x] - ∫ y, f y ∂P[|dyadicCell j x]) /
      ((2 ^ j)⁻¹) ^ 2) atTop (𝓝 (-(deriv f x * deriv ψ x) / 12)) :=
  tendsto_dyadic_cell_limits_of_weight hq.measurable hq0 hQ hψ hP hf hB
    (weightLimit_comp hq (tendsto_dyadic_lower x) tendsto_inv_two_pow)

 
theorem ae_tendsto_dyadic_cell_limits (hq : Measurable q) (hq0 : ∀ y, 0 < q y)
    (hQ : Q₀ = volume.withDensity fun y => ENNReal.ofReal (q y)) (hψ : ContDiff ℝ 1 ψ)
    (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (hf : ContDiff ℝ 1 f)
    (hB : ∀ y, |f y| ≤ B) : ∀ᵐ x,
    Tendsto (fun j => ∫ y, Real.exp (ψ y) ∂Q₀[|dyadicCell j x]) atTop (𝓝 (Real.exp (ψ x))) ∧
    Tendsto (fun j => cov[f, fun y => Real.exp (ψ y); Q₀[|dyadicCell j x]] / ((2 ^ j)⁻¹) ^ 2)
      atTop (𝓝 (deriv f x * deriv (fun y => Real.exp (ψ y)) x / 12)) ∧
    Tendsto (fun j => (∫ y, f y ∂Q₀[|dyadicCell j x] - ∫ y, f y ∂P[|dyadicCell j x]) /
      ((2 ^ j)⁻¹) ^ 2) atTop (𝓝 (-(deriv f x * deriv ψ x) / 12)) :=
  (ae_weightLimit_dyadic (integrable_of_law hq hq0 hQ)).mono fun _ hx =>
    tendsto_dyadic_cell_limits_of_weight hq hq0 hQ hψ hP hf hB hx

 
theorem abs_dyadic_cell_sub_le (hQ : volume ≪ Q₀) (hψ : ContDiff ℝ 1 ψ)
    (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (hf : ContDiff ℝ 1 f)
    {L : ℝ} (hL : ∀ y, |deriv f y| ≤ L) (j : ℕ) (x : ℝ) :
    |∫ y, f y ∂Q₀[|dyadicCell j x] - ∫ y, f y ∂P[|dyadicCell j x]| ≤
      L * ((2 ^ j)⁻¹) ^ 2 * unitEnvelope (deriv ψ) x := by
  have hLip (y z : ℝ) : ‖f z - f y‖ ≤ L * |z - y| := by
    have h1 := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f) (C := L)
      (fun t _ => (hf.differentiable one_ne_zero) t) (fun t _ => hL t) (Set.mem_univ y)
      (Set.mem_univ z)
    simpa only [Real.norm_eq_abs] using h1
  have h2 := norm_dyadic_mean_sub_le hQ hψ hP hf.continuous.stronglyMeasurable hLip j
    (dyadicIndex j x)
  exact h2.1.trans (h2.2 x rfl)

end Limits

end CovarianceLoss.Intervention
