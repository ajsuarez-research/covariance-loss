import CovarianceLoss.Intervention.Coverage












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u



theorem half_tvDist_le {E : Type*} [MeasurableSpace E] {p q : Measure E} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {c : ℝ} (h : ∀ A, MeasurableSet A → |p.real A - q.real A| ≤ c) :
    tvDist p q / 2 ≤ c := by
  obtain ⟨A, hA⟩ := exists_isHahnDecomposition p q
  rw [hA.tvDist_eq, probReal_compl_eq_one_sub hA.measurableSet,
    probReal_compl_eq_one_sub hA.measurableSet]
  linarith [(abs_le.1 (h A hA.measurableSet)).1]

theorem tendsto_succ_div : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
  simpa only [inv_div, inv_one, Nat.cast_succ] using h

namespace Mixture

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} (M : Mixture R)
  {m : ℕ → ℝ}

 
theorem abs_smoothing_sub_dirac_le (n : ℕ) (x : Fin n → E) (y : E) (A : Set E) :
    |(R.smoothing n (x, y)).real A - (Measure.dirac y).real A| ≤ M.weight n x := by
  have h0 := M.weight_nonneg n x
  have h1 := M.weight_le_one n x
  have h2 : (R.smoothing n (x, y)).real A =
      (1 - M.weight n x) * (Measure.dirac y).real A +
        M.weight n x * (M.kernel n (x, y)).real A := by
    rw [M.smoothing_eq, measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal h0]
    rfl
  have h3 : (0 : ℝ) ≤ (Measure.dirac y).real A := measureReal_nonneg
  have h4 : (Measure.dirac y).real A ≤ 1 := measureReal_le_one
  have h5 : 0 ≤ (M.kernel n (x, y)).real A := measureReal_nonneg
  have h6 : (M.kernel n (x, y)).real A ≤ 1 := measureReal_le_one
  rw [h2, show (1 - M.weight n x) * (Measure.dirac y).real A +
    M.weight n x * (M.kernel n (x, y)).real A - (Measure.dirac y).real A =
      M.weight n x * ((M.kernel n (x, y)).real A - (Measure.dirac y).real A) by ring, abs_mul,
    abs_of_nonneg h0]
  exact mul_le_of_le_one_right h0 (abs_le.2 ⟨by linarith, by linarith⟩)

 
theorem half_tvDist_smoothing_dirac_le (n : ℕ) (x : Fin n → E) (y : E) :
    tvDist (R.smoothing n (x, y)) (Measure.dirac y) / 2 ≤ M.weight n x :=
  half_tvDist_le fun A _ => M.abs_smoothing_sub_dirac_le n x y A

 
theorem half_tvDist_smoothing_succ_le (n : ℕ) (ω : ℕ → E) (y : E) :
    tvDist (R.smoothing (n + 1) (samplePrefix (n + 1) ω, y))
        (R.smoothing n (samplePrefix n ω, y)) / 2 ≤
      M.weight (n + 1) (samplePrefix (n + 1) ω) + M.weight n (samplePrefix n ω) :=
  half_tvDist_le fun A _ => by
    have h1 := M.abs_smoothing_sub_dirac_le (n + 1) (samplePrefix (n + 1) ω) y A
    have h2 := M.abs_smoothing_sub_dirac_le n (samplePrefix n ω) y A
    rw [abs_sub_comm] at h2
    exact (abs_sub_le _ ((Measure.dirac y).real A) _).trans (add_le_add h1 h2)

 
noncomputable def kernelChange (_ : Mixture R) (n : ℕ) (ω : ℕ → E) : ℝ :=
  ⨆ y, tvDist (R.smoothing (n + 1) (samplePrefix (n + 1) ω, y))
    (R.smoothing n (samplePrefix n ω, y)) / 2

theorem kernelChange_nonneg (n : ℕ) (ω : ℕ → E) : 0 ≤ M.kernelChange n ω :=
  Real.iSup_nonneg fun _ => div_nonneg tvDist_nonneg zero_le_two

theorem kernelChange_le (n : ℕ) (ω : ℕ → E) : M.kernelChange n ω ≤
    M.weight (n + 1) (samplePrefix (n + 1) ω) + M.weight n (samplePrefix n ω) :=
  Real.iSup_le (M.half_tvDist_smoothing_succ_le n ω)
    (add_nonneg (M.weight_nonneg _ _) (M.weight_nonneg _ _))

 
theorem sum_kernelChange_le (hm : M.WithinBudget m) (n : ℕ) (ω : ℕ → E) :
    ∑ i ∈ range n, M.kernelChange i ω ≤ 2 * m (n + 1) := by
  have h1 := hm (n + 1) (samplePrefix (n + 1) ω)
  rw [used_samplePrefix] at h1
  have h2 : ∑ i ∈ range n, M.weight (i + 1) (samplePrefix (i + 1) ω) ≤
      ∑ i ∈ range (n + 1), M.weight i (samplePrefix i ω) := by
    rw [sum_range_succ']
    exact le_add_of_nonneg_right (M.weight_nonneg _ _)
  have h3 : ∑ i ∈ range n, M.weight i (samplePrefix i ω) ≤
      ∑ i ∈ range (n + 1), M.weight i (samplePrefix i ω) := by
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (M.weight_nonneg _ _)
  calc ∑ i ∈ range n, M.kernelChange i ω
      ≤ ∑ i ∈ range n, (M.weight (i + 1) (samplePrefix (i + 1) ω) +
          M.weight i (samplePrefix i ω)) := sum_le_sum fun i _ => M.kernelChange_le i ω
    _ ≤ 2 * m (n + 1) := by
        rw [sum_add_distrib]
        linarith



theorem tendsto_sum_kernelChange_div (hm : M.WithinBudget m) {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n)
    (hmr : Tendsto (fun n : ℕ => m (n + 1) / r n) atTop (𝓝 0)) (ω : ℕ → E) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, M.kernelChange i ω) / r n) atTop (𝓝 0) := by
  have h1 := hmr.const_mul 2
  rw [mul_zero] at h1
  refine squeeze_zero (fun n => div_nonneg (sum_nonneg fun i _ => M.kernelChange_nonneg i ω)
    (hr n)) (fun n => ?_) h1
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (M.sum_kernelChange_le hm n ω) (hr n)

 
theorem tendsto_sum_kernelChange_div_nat (hm : M.WithinBudget m)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (ω : ℕ → E) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, M.kernelChange i ω) / n) atTop (𝓝 0) := by
  refine M.tendsto_sum_kernelChange_div hm (fun n => Nat.cast_nonneg n) ?_ ω
  have h1 := ((tendsto_add_atTop_iff_nat 1).2 hmn).mul tendsto_succ_div
  rw [zero_mul] at h1
  refine h1.congr fun n => ?_
  rw [div_mul_div_cancel₀ (by positivity)]



theorem tendsto_sum_kernelChange_div_sqrt (hm : M.WithinBudget m)
    (hmr : Tendsto (fun n : ℕ => m n / √n) atTop (𝓝 0)) (ω : ℕ → E) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, M.kernelChange i ω) / √n) atTop (𝓝 0) := by
  refine M.tendsto_sum_kernelChange_div hm (fun n => Real.sqrt_nonneg n) ?_ ω
  have h1 := ((tendsto_add_atTop_iff_nat 1).2 hmr).mul tendsto_succ_div.sqrt
  rw [zero_mul] at h1
  refine h1.congr fun n => ?_
  rw [Real.sqrt_div (Nat.cast_nonneg _), div_mul_div_cancel₀ (by positivity)]

end Mixture

end CovarianceLoss.Intervention
