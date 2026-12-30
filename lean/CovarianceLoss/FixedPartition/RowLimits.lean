import CovarianceLoss.GaussianInterval.CellCoverage
import CovarianceLoss.GaussianInterval.LocalExpansion
import CovarianceLoss.SpectralCollapse.ScalarInterval

















namespace CovarianceLoss.FixedPartition

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

section Empirical

variable {E : Type*} [MeasurableSpace E] {φ : E → ℝ} {C : ℝ}



theorem measure_le_abs_empMean_sub_le {R : Measure E} [IsProbabilityMeasure R] (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => R) {x | δ ≤ |empMean φ n x - ∫ y, φ y ∂R|} ≤
      ENNReal.ofReal (C ^ 2 / δ ^ 2 * (n : ℝ)⁻¹) := by
  have hL : MemLp φ 2 R := memLp_two_of_abs_le hφ hC
  refine (measure_le_abs_empMean_sub_le_variance hφ hL hn hδ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h2 := variance_le_sq_of_abs_le (P := R) hφ hC
  gcongr

 
theorem tendsto_measure_empMean_rows (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (R : ℕ → Measure E)
    [∀ n, IsProbabilityMeasure (R n)] {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => R n)
      {x | δ ≤ |empMean φ n x - ∫ y, φ y ∂(R n)|}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C ^ 2 / δ ^ 2 * (n : ℝ)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => C ^ 2 / δ ^ 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C ^ 2 / δ ^ 2)
    simpa using ENNReal.tendsto_ofReal h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact measure_le_abs_empMean_sub_le hφ hC hn hδ

end Empirical

section Rule

variable {E : Type u} [MeasurableSpace E] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} (ha : 0 < a) (hK : IsCellKernel Q₀ K) {f : E → ℝ}
  {B : ℝ}

theorem abs_sq_cellMean_le (hB : ∀ x, |f x| ≤ B) (x : E) : |cellMean K f x ^ 2| ≤ B ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_cellMean_le hB x) 2



theorem abs_variance_opinion_sub_le (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (R : Measure E)
    [IsProbabilityMeasure R] (n : ℕ) (x : Fin n → E) :
    |Var[cellMean K f; (HarmonicRule.ofCellKernel ha hK).opinion n x] - Var[cellMean K f; R]| ≤
      |empMean (fun y => cellMean K f y ^ 2) n x - ∫ y, cellMean K f y ^ 2 ∂R| +
        2 * B * |empMean (cellMean K f) n x - ∫ y, cellMean K f y ∂R| +
          6 * a * B ^ 2 / (a + n) := by
  have hm := measurable_cellMean (K := K) hf
  have hmB := abs_cellMean_le (K := K) hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_integral_le_of_abs_le (q := Q₀) hB)
  have hQ : IsProbabilityMeasure ((HarmonicRule.ofCellKernel ha hK).opinion n x) :=
    ((HarmonicRule.ofCellKernel ha hK).markov_opinion n).isProbabilityMeasure x
  have h1 := HarmonicRule.abs_integral_ofCellKernel_sub_le ha hK hm hmB n x
  have h2 := HarmonicRule.abs_integral_ofCellKernel_sub_le ha hK (hm.pow_const 2)
    (abs_sq_cellMean_le (K := K) hB) n x
  rw [hK.cellMean_cellMean] at h1
  rw [hK.cellMean_sq_cellMean] at h2
  rw [variance_eq_sub (memLp_two_of_abs_le hm hmB), variance_eq_sub (memLp_two_of_abs_le hm hmB)]
  simp only [Pi.pow_apply]
  have h3 : |∫ y, cellMean K f y ∂((HarmonicRule.ofCellKernel ha hK).opinion n x)| ≤ B :=
    abs_integral_le_of_abs_le hmB
  have h4 : |∫ y, cellMean K f y ∂R| ≤ B := abs_integral_le_of_abs_le hmB
  set q₁ := ∫ y, cellMean K f y ∂((HarmonicRule.ofCellKernel ha hK).opinion n x)
  set q₂ := ∫ y, cellMean K f y ^ 2 ∂((HarmonicRule.ofCellKernel ha hK).opinion n x)
  set r₁ := ∫ y, cellMean K f y ∂R
  set r₂ := ∫ y, cellMean K f y ^ 2 ∂R
  set e₁ := empMean (cellMean K f) n x
  set e₂ := empMean (fun y => cellMean K f y ^ 2) n x
  have h5 : q₂ - q₁ ^ 2 - (r₂ - r₁ ^ 2) =
      (q₂ - e₂) + (e₂ - r₂) - (q₁ + r₁) * ((q₁ - e₁) + (e₁ - r₁)) := by ring
  have h6 : |q₁ + r₁| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
  have h7 : |(q₁ + r₁) * ((q₁ - e₁) + (e₁ - r₁))| ≤
      2 * B * (2 * a * B / (a + n) + |e₁ - r₁|) := by
    rw [abs_mul]
    exact mul_le_mul h6 ((abs_add_le _ _).trans (add_le_add h1 le_rfl)) (abs_nonneg _)
      (by positivity)
  have h8 : 6 * a * B ^ 2 / (a + n) =
      2 * a * B ^ 2 / (a + n) + 2 * B * (2 * a * B / (a + n)) := by ring
  rw [h5]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) h7).trans ?_)
  rw [h8]
  linarith

variable (R : ℕ → Measure E) [∀ n, IsProbabilityMeasure (R n)] {v : ℝ}

 
theorem tendsto_measure_variance_opinion (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hV : Tendsto (fun n => Var[cellMean K f; R n]) atTop (𝓝 v)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => R n) {x |
      δ ≤ |Var[cellMean K f; (HarmonicRule.ofCellKernel ha hK).opinion n x] - v|}) atTop
        (𝓝 0) := by
  have hm := measurable_cellMean (K := K) hf
  have hmB := abs_cellMean_le (K := K) hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_integral_le_of_abs_le (q := Q₀) hB)
  have h1 := tendsto_measure_empMean_rows (hm.pow_const 2) (abs_sq_cellMean_le (K := K) hB) R
    (δ := δ / 4) (by positivity)
  have h2 := tendsto_measure_empMean_rows hm hmB R (δ := δ / (8 * (B + 1))) (by positivity)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Metric.tendsto_nhds.1 hV (δ / 4) (by positivity),
    (tendsto_const_div_add_nat (a := a) (6 * a * B ^ 2)).eventually_lt_const
      (show 0 < δ / 4 by positivity)] with n hn1 hn2
  refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon hx
  have h4 := abs_variance_opinion_sub_le ha hK hf hB (R n) n x
  rw [Real.dist_eq] at hn1
  have h5 : 2 * B * |empMean (cellMean K f) n x - ∫ y, cellMean K f y ∂(R n)| ≤ δ / 4 := by
    have h6 : 2 * B * (δ / (8 * (B + 1))) ≤ δ / 4 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hcon.2.le (by positivity)).trans h6
  have h6 := abs_sub_le Var[cellMean K f; (HarmonicRule.ofCellKernel ha hK).opinion n x]
    Var[cellMean K f; R n] v
  linarith [hcon.1]




theorem tendsto_measure_opinion_sub (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < v)
    (hV : Tendsto (fun n => Var[cellMean K f; R n]) atTop (𝓝 v)) {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => √n * (∫ y, cellMean K f y ∂(R n) - ∫ y, f y ∂(R n))) atTop (𝓝 β))
    (s t : ℝ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => R n) {x |
      √n * (∫ y, f y ∂((HarmonicRule.ofCellKernel ha hK).opinion n x) - ∫ y, f y ∂(R n)) ∈
        Icc s t}) atTop (𝓝 (gaussianReal β v.toNNReal (Icc s t))) := by
  have hm := measurable_cellMean (K := K) hf
  have hmB := abs_cellMean_le (K := K) hB
  have hv0 : v.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have hna := nullSingletonClass_gaussianReal (μ := 0) hv0
  rw [← Real.coe_toNNReal v hv.le] at hV
  have hclt : ∀ s t : ℝ, Tendsto (fun n => (Measure.pi fun _ : Fin n => R n) {x |
      √n * (empMean (cellMean K f) n x - ∫ y, cellMean K f y ∂(R n)) ∈ Icc s t}) atTop
      (𝓝 (gaussianReal 0 v.toNNReal (Icc s t))) := fun s t => by
    have hfr : gaussianReal 0 v.toNNReal (frontier (Icc s t)) = 0 := by
      refine measure_mono_null (t := {s, t}) (fun y hy => ?_) ((Set.toFinite _).measure_zero _)
      rcases lt_or_ge t s with hts | hst
      · rw [Icc_eq_empty (not_le.mpr hts), frontier_empty] at hy
        exact absurd hy (notMem_empty _)
      · rwa [frontier_Icc hst] at hy
    have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (tendsto_empMean_rows hm hmB hV) (E := Icc s t) hfr
    refine hlim.congr fun n => ?_
    have hmeas : Measurable fun x : Fin n → E =>
        √n * (empMean (cellMean K f) n x - ∫ y, cellMean K f y ∂(R n)) :=
      ((measurable_empMean hm n).sub_const _).const_mul _
    rw [Measure.coe_toProbabilityMeasure, Measure.map_apply hmeas measurableSet_Icc]
    rfl
  have hdet : ∀ (c η : ℝ), 0 < η → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => R n) {x |
        η ≤ |c - (√n * (∫ y, f y ∂((HarmonicRule.ofCellKernel ha hK).opinion n x) -
          empMean (cellMean K f) n x) + √n * (∫ y, cellMean K f y ∂(R n) - ∫ y, f y ∂(R n))) -
            (c - β)|}) atTop (𝓝 0) := by
    intro c η hη
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_const_mul_sqrt_div ha (2 * a * B)).eventually_lt_const (half_pos hη),
      Metric.tendsto_nhds.1 hβ (η / 2) (half_pos hη)] with n hn1 hn2
    rw [eq_comm, ← nonpos_iff_eq_zero, ← measure_empty
      (μ := Measure.pi fun _ : Fin n => R n)]
    refine measure_mono fun x hx => ?_
    rw [mem_ofPred_eq] at hx
    rw [Real.dist_eq] at hn2
    have h1 := HarmonicRule.abs_sqrt_mul_integral_ofCellKernel_sub_le ha hK hf hB n x
    set e := √n * (∫ y, f y ∂((HarmonicRule.ofCellKernel ha hK).opinion n x) -
      empMean (cellMean K f) n x)
    set b := √n * (∫ y, cellMean K f y ∂(R n) - ∫ y, f y ∂(R n))
    have h2 : c - (e + b) - (c - β) = -(e + (b - β)) := by ring
    rw [h2, abs_neg] at hx
    have h3 := abs_add_le e (b - β)
    exact absurd hx (not_le.2 (by linarith))
  have hlim := tendsto_measure_between hclt (hdet s) (hdet t)
  rw [gaussianReal_Icc_sub] at hlim
  refine hlim.congr fun n => ?_
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_Icc]
  constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith



theorem tendsto_coverage_zero_of_ne [StandardBorelSpace E] [Nonempty E] (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) {R : Measure E} [IsProbabilityMeasure R]
    (hne : ∫ y, cellMean K f y ∂R ≠ ∫ y, f y ∂R) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => R) {x |
      ∫ y, f y ∂R ∈ equalTailed ((HarmonicRule.ofCellKernel ha hK).terminalLaw f n x) α}) atTop
        (𝓝 0) := by
  have hm := measurable_cellMean (K := K) hf
  have hmB := abs_cellMean_le (K := K) hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_integral_le_of_abs_le (q := Q₀) hB)
  have hB1 (x : E) : |f x| ≤ B + 1 := (hB x).trans (by linarith)
  set Δ := |∫ y, cellMean K f y ∂R - ∫ y, f y ∂R| with hΔ
  have hΔ0 : 0 < Δ := abs_pos.2 (sub_ne_zero.2 hne)
  have hinv : Tendsto (fun n : ℕ => (B + 1) / √(α / 2) * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul ((B + 1) / √(α / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_empMean_rows hm hmB (fun _ => R) (δ := Δ / 3) (by positivity))
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hinv.eventually_lt_const (show 0 < Δ / 3 by positivity),
    (tendsto_const_div_add_nat (a := a) (2 * a * B)).eventually_lt_const
      (show 0 < Δ / 3 by positivity), eventually_gt_atTop 0] with n hn1 hn2 hn3
  refine measure_mono fun x hx => ?_
  rw [mem_ofPred_eq] at hx ⊢
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn3)
  have h1 := (HarmonicRule.ofCellKernel ha hK).sqrt_mul_abs_sub_le_of_mem_equalTailed ha hf
    (by linarith : 0 < B + 1) hB1 hα n x hx
  have h2 := HarmonicRule.abs_integral_ofCellKernel_sub_le ha hK hf hB n x
  set e := empMean (cellMean K f) n x
  set q := ∫ y, f y ∂((HarmonicRule.ofCellKernel ha hK).opinion n x)
  set r := ∫ y, f y ∂R
  set r' := ∫ y, cellMean K f y ∂R
  have h3 : |r - q| < Δ / 3 := by
    refine lt_of_le_of_lt ?_ hn1
    rw [← div_eq_mul_inv, le_div_iff₀ hs, mul_comm]
    exact h1
  have h4 : r' - r = -(e - r') + -(q - e) + -(r - q) := by ring
  have h5 : Δ ≤ |e - r'| + |q - e| + |r - q| := by
    rw [hΔ, h4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg (r - q)]
    refine add_le_add ((abs_add_le _ _).trans ?_) le_rfl
    rw [abs_neg, abs_neg]
  linarith

variable [StandardBorelSpace E] [Nonempty E]




theorem tendsto_measure_wassersteinTwo (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hV : Tendsto (fun n => Var[cellMean K f; R n]) atTop (𝓝 v)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => R n) {x |
      ε ≤ wassersteinTwo (centredErrorLaw ((HarmonicRule.ofCellKernel ha hK).terminalLaw f) n x)
        (gaussianReal 0 v.toNNReal)}) atTop (𝓝 0) := by
  have hm := measurable_cellMean (K := K) hf
  have hmB := abs_cellMean_le (K := K) hB
  have hv0 : 0 ≤ v := ge_of_tendsto' hV fun n => variance_nonneg _ _
  have hvB : ((v.toNNReal : ℝ≥0) : ℝ) ≤ B ^ 2 := by
    rw [Real.coe_toNNReal _ hv0]
    exact le_of_tendsto' hV fun n => variance_le_sq_of_abs_le hm hmB
  have hmk : ∀ n, IsMarkovKernel ((HarmonicRule.ofCellKernel ha hK).terminalLaw (cellMean K f) n) :=
    (HarmonicRule.ofCellKernel ha hK).isMarkovKernel_terminalLaw hm
  obtain ⟨δ, hδ, N, hN⟩ := exists_wassersteinTwo_lt ha.le
    ((HarmonicRule.ofCellKernel ha hK).terminalBounds ha hm hmB) hvB hε
  rw [Real.coe_toNNReal _ hv0] at hN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_variance_opinion ha hK R hf hB hV hδ)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine measure_mono fun x hx => ?_
  by_contra h1
  rw [mem_ofPred_eq, not_le] at h1
  have h2 := hN n hn x h1.le (by
    rw [HarmonicRule.futureLoss_cellMean]
    exact hδ.le)
  rw [centredErrorLaw, HarmonicRule.terminalLaw_cellMean ha hK hf hB] at h2
  exact absurd h2 (not_lt.2 hx)




theorem tendsto_coverage_rows (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < v)
    (hV : Tendsto (fun n => Var[cellMean K f; R n]) atTop (𝓝 v)) {β : ℝ}
    (hβ : Tendsto (fun n : ℕ => √n * (∫ y, cellMean K f y ∂(R n) - ∫ y, f y ∂(R n))) atTop (𝓝 β))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => R n) {x | ∫ y, f y ∂(R n) ∈
      equalTailed ((HarmonicRule.ofCellKernel ha hK).terminalLaw f n x) α}) atTop
        (𝓝 (gaussianReal (β / √v) 1
          (Icc (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2))))) := by
  have hmk : ∀ n, IsMarkovKernel ((HarmonicRule.ofCellKernel ha hK).terminalLaw f n) :=
    (HarmonicRule.ofCellKernel ha hK).isMarkovKernel_terminalLaw hf
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have hna := nullSingletonClass_gaussianReal (μ := -(β / √v)) one_ne_zero
  rw [← gaussianReal_neg_Icc]
  refine tendsto_coverage_of_limits (μ := fun n => Measure.pi fun _ : Fin n => R n)
    (ν := fun n x => (HarmonicRule.ofCellKernel ha hK).terminalLaw f n x)
    (c := fun n x => ∫ y, f y ∂((HarmonicRule.ofCellKernel ha hK).opinion n x))
    (θ := fun n _ => ∫ y, f y ∂(R n)) (r := fun n => √n / √v) ?_ (fun δ hδ => ?_)
    (fun s t => ?_) hα
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos (Real.sqrt_pos.2 (by exact_mod_cast hn)) hs
  · have hs' : ENNReal.ofReal √v ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_measure_wassersteinTwo ha hK R hf hB hV (ENNReal.mul_pos hs' hδ.ne'))
      (fun _ => zero_le) fun n => measure_mono fun x hx => ?_
    rw [mem_ofPred_eq] at hx ⊢
    rw [centredErrorLaw, wassersteinTwo_rescale _ hv,
      (HarmonicRule.ofCellKernel ha hK).integral_terminalLaw ha hf hB]
    exact mul_le_mul_right hx _
  · rw [← gaussianReal_Icc_div _ hv]
    refine (tendsto_measure_opinion_sub ha hK R hf hB hv hV hβ _ _).congr fun n => ?_
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_Icc]
    set e := ∫ y, f y ∂((HarmonicRule.ofCellKernel ha hK).opinion n x)
    set θ := ∫ y, f y ∂(R n)
    have h1 : √n / √v * (θ - e) = -(√n * (e - θ)) / √v := by ring
    rw [h1, le_div_iff₀ hs, div_le_iff₀ hs]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

end Rule

end CovarianceLoss.FixedPartition
