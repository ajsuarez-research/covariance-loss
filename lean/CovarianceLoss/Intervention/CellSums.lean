import CovarianceLoss.Intervention.CellDrift
import Mathlib.Probability.Distributions.Gaussian.Real
import CovarianceLoss.Intervention.GaussianTable










namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Finset

 
theorem setIntegral_gaussianReal_Ico (m : ℝ) {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in Set.Ico a b, g x ∂(gaussianReal m 1) =
      (√(2 * Real.pi))⁻¹ * ∫ y in (a - m)..(b - m), g (y + m) * Real.exp (-(y ^ 2 / 2)) := by
  have h1 := intervalIntegral.integral_comp_sub_right (a := a) (b := b)
    (fun y => g (y + m) * Real.exp (-(y ^ 2 / 2))) m
  rw [← h1, gaussianReal_of_var_ne_zero m one_ne_zero,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF m 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top) g measurableSet_Ico,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [toReal_gaussianPDF, gaussianPDFReal, smul_eq_mul, sub_add_cancel, NNReal.coe_one,
    mul_one]
  rw [neg_div]
  ring

theorem interval_sub {F : ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    ∫ y in a..b, F y = (∫ y in (0 : ℝ)..b, F y) - ∫ y in (0 : ℝ)..a, F y :=
  (intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _)).symm

 
noncomputable def normalConst : ℝ := (√(2 * Real.pi))⁻¹

theorem normalConst_pos : 0 < normalConst := by
  rw [normalConst]
  positivity

theorem setIntegral_one_gaussian (m : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal m 1).real (Set.Ico a b) = normalConst * (oneInt (b - m) - oneInt (a - m)) := by
  have h := setIntegral_gaussianReal_Ico m hab fun _ => 1
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h, interval_sub continuous_exp_half, oneInt, oneInt, normalConst]

theorem setIntegral_sin_gaussian {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ico a b, Real.sin x ∂(gaussianReal 0 1) =
      normalConst * (sinInt b - sinInt a) := by
  have h := setIntegral_gaussianReal_Ico 0 hab Real.sin
  simp only [add_zero, sub_zero] at h
  rw [h, interval_sub (F := fun y => Real.sin y * Real.exp (-(y ^ 2 / 2)))
    (Real.continuous_sin.mul continuous_exp_half), sinInt, sinInt, normalConst]

theorem setIntegral_sin_gaussian_half {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ico a b, Real.sin x ∂(gaussianReal (1 / 2) 1) =
      normalConst * (Real.cos (1 / 2) * (sinInt (b - 1 / 2) - sinInt (a - 1 / 2)) +
        Real.sin (1 / 2) * (cosInt (b - 1 / 2) - cosInt (a - 1 / 2))) := by
  have hs : Continuous fun y : ℝ => Real.sin y * Real.exp (-(y ^ 2 / 2)) :=
    Real.continuous_sin.mul continuous_exp_half
  have hc : Continuous fun y : ℝ => Real.cos y * Real.exp (-(y ^ 2 / 2)) :=
    Real.continuous_cos.mul continuous_exp_half
  have h1 : (fun y : ℝ => Real.sin (y + 1 / 2) * Real.exp (-(y ^ 2 / 2))) = fun y =>
      Real.cos (1 / 2) * (Real.sin y * Real.exp (-(y ^ 2 / 2))) +
        Real.sin (1 / 2) * (Real.cos y * Real.exp (-(y ^ 2 / 2))) := by
    funext y
    rw [Real.sin_add]
    ring
  rw [setIntegral_gaussianReal_Ico (1 / 2) hab Real.sin, h1, intervalIntegral.integral_add
    ((hs.const_mul _).intervalIntegrable _ _) ((hc.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, interval_sub hs,
    interval_sub hc, sinInt, sinInt, cosInt, cosInt, normalConst]

section Reduction

variable {Q P : Measure ℝ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {j : ℕ} {f : ℝ → ℝ}

 
noncomputable def cellAverage (Q : Measure ℝ) (f : ℝ → ℝ) (j : ℕ) (k : ℤ) : ℝ :=
  (∫ x in dyadicIndex j ⁻¹' {k}, f x ∂Q) / Q.real (dyadicIndex j ⁻¹' {k})

theorem integral_cellKernel_eq_cellAverage (hc : ChargesCells Q (dyadicIndex j)) (f : ℝ → ℝ)
    (x : ℝ) : ∫ z, f z ∂(cellKernel Q hc x) = cellAverage Q f j (dyadicIndex j x) := by
  have h : Q.real (dyadicIndex j ⁻¹' {dyadicIndex j x}) ≠ 0 :=
    (ENNReal.toReal_pos (hc.ne_zero x) (measure_ne_top _ _)).ne'
  rw [cellAverage, eq_div_iff h, mul_comm]
  exact (setIntegral_cell hc f x).symm

omit [IsProbabilityMeasure P] in
 
theorem setIntegral_biUnion_cells {g : ℝ → ℝ} (hg : Integrable g P) (j : ℕ) (k₀ : ℤ) (N : ℕ) :
    ∫ x in ⋃ i ∈ range N, dyadicIndex j ⁻¹' {k₀ + i}, g x ∂P =
      ∑ i ∈ range N, ∫ x in dyadicIndex j ⁻¹' {k₀ + (i : ℤ)}, g x ∂P := by
  refine integral_biUnion_finset _ (fun i _ => measurable_dyadicIndex j (measurableSet_singleton _))
    (fun i _ i' _ hne => ?_) fun i _ => hg.integrableOn
  refine Set.disjoint_left.2 fun x hx hx' => hne ?_
  have h1 : dyadicIndex j x = k₀ + i := hx
  have h2 : dyadicIndex j x = k₀ + i' := hx'
  lia

 
theorem biUnion_cells (j : ℕ) (k₀ : ℤ) (N : ℕ) :
    ⋃ i ∈ range N, dyadicIndex j ⁻¹' {k₀ + (i : ℤ)} =
      Set.Ico ((k₀ : ℝ) * (2 ^ j)⁻¹) (((k₀ : ℝ) + N) * (2 ^ j)⁻¹) := by
  have hw : (0 : ℝ) < 2 ^ j := by positivity
  ext x
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, mem_range, exists_prop,
    Set.mem_Ico, ← div_eq_mul_inv, div_le_iff₀' hw, lt_div_iff₀' hw]
  have h1 := Int.floor_le ((2 : ℝ) ^ j * x)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ j * x)
  constructor
  · rintro ⟨i, hi, h⟩
    have h3 : ⌊(2 : ℝ) ^ j * x⌋ = k₀ + i := h
    rw [h3] at h1 h2
    push_cast at h1 h2
    have h4 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have h5 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    constructor <;> linarith
  · rintro ⟨h3, h4⟩
    have h5 : k₀ ≤ ⌊(2 : ℝ) ^ j * x⌋ := Int.le_floor.2 h3
    have h6 : ⌊(2 : ℝ) ^ j * x⌋ < k₀ + N := Int.floor_lt.2 (by exact_mod_cast h4)
    refine ⟨(⌊(2 : ℝ) ^ j * x⌋ - k₀).toNat, by lia, ?_⟩
    change ⌊(2 : ℝ) ^ j * x⌋ = _
    lia

omit [IsProbabilityMeasure P] in
 
theorem setIntegral_cell_mul (hc : ChargesCells Q (dyadicIndex j)) (F : ℝ → ℝ) (h : ℝ → ℝ)
    (k : ℤ) :
    ∫ x in dyadicIndex j ⁻¹' {k}, F (∫ z, f z ∂(cellKernel Q hc x)) * h x ∂P =
      F (cellAverage Q f j k) * ∫ x in dyadicIndex j ⁻¹' {k}, h x ∂P := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (measurable_dyadicIndex j (measurableSet_singleton k)) fun x hx => ?_
  have h1 : dyadicIndex j x = k := hx
  rw [integral_cellKernel_eq_cellAverage, h1]

end Reduction

end CovarianceLoss.Intervention
