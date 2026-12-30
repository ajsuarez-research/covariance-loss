import CovarianceLoss.GaussianInterval.CellCoverage
import CovarianceLoss.GaussianInterval.IntervalTransfer











namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

section Limit

variable {α ρ : ℝ}

 
noncomputable def limitCoverage (α ρ : ℝ) : ℝ := 2 * stdCDF (normalQuantile (1 - α / 2) * √ρ) - 1

theorem limitCoverage_one (hα : α ∈ Ioo (0 : ℝ) 1) : limitCoverage α 1 = 1 - α := by
  rw [limitCoverage, Real.sqrt_one, mul_one,
    stdCDF_normalQuantile (by linarith [hα.2]) (by linarith [hα.1])]
  ring

theorem limitCoverage_zero (α : ℝ) : limitCoverage α 0 = 0 := by
  rw [limitCoverage, Real.sqrt_zero, mul_zero, stdCDF_zero]
  norm_num

theorem strictMonoOn_limitCoverage (hα : α ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (limitCoverage α) (Ici 0) := by
  intro x hx y _ hxy
  have h1 := strictMono_stdCDF (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx hxy)
    (gaussianReal_Icc_normalQuantile hα).2)
  rw [limitCoverage, limitCoverage]
  linarith

theorem limitCoverage_pos (hα : α ∈ Ioo (0 : ℝ) 1) (hρ : 0 < ρ) : 0 < limitCoverage α ρ := by
  rw [← limitCoverage_zero α]
  exact strictMonoOn_limitCoverage hα self_mem_Ici hρ.le hρ

 
theorem limitCoverage_le (hα : α ∈ Ioo (0 : ℝ) 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    limitCoverage α ρ ≤ 1 - α := by
  rw [← limitCoverage_one hα]
  exact (strictMonoOn_limitCoverage hα).monotoneOn h0 (mem_Ici.2 zero_le_one) h1

 
theorem limitCoverage_eq_iff (hα : α ∈ Ioo (0 : ℝ) 1) (h0 : 0 ≤ ρ) :
    limitCoverage α ρ = 1 - α ↔ ρ = 1 := by
  rw [← limitCoverage_one hα]
  exact (strictMonoOn_limitCoverage hα).injOn.eq_iff h0 (mem_Ici.2 zero_le_one)

theorem limitCoverage_lt_iff (hα : α ∈ Ioo (0 : ℝ) 1) (h0 : 0 ≤ ρ) :
    limitCoverage α ρ < 1 - α ↔ ρ < 1 := by
  rw [← limitCoverage_one hα]
  exact (strictMonoOn_limitCoverage hα).lt_iff_lt h0 (mem_Ici.2 zero_le_one)

end Limit

section Gaussian

variable {g v : ℝ}

 
theorem gaussianReal_Icc_scaled (hg : 0 < g) (hv : 0 < v) (s t : ℝ) :
    gaussianReal 0 v.toNNReal (Icc (-(√g * t)) (-(√g * s))) =
      gaussianReal 0 (v / g).toNNReal (Icc s t) := by
  have hs : 0 < √g := Real.sqrt_pos.mpr hg
  have h1 : gaussianReal 0 (v / g).toNNReal =
      (gaussianReal 0 v.toNNReal).map fun x => -(√g)⁻¹ * x := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    push_cast
    rw [Real.coe_toNNReal _ hv.le, Real.coe_toNNReal _ (div_pos hv hg).le, neg_sq, inv_pow,
      Real.sq_sqrt hg.le, inv_mul_eq_div]
  rw [h1, Measure.map_apply (by fun_prop) measurableSet_Icc]
  congr 1
  ext x
  simp only [mem_preimage, mem_Icc]
  obtain ⟨y, rfl⟩ : ∃ y, x = √g * y := ⟨x / √g, by field_simp⟩
  rw [neg_mul, inv_mul_cancel_left₀ hs.ne']
  constructor <;> rintro ⟨h2, h3⟩
  · exact ⟨le_of_mul_le_mul_left (by linarith) hs, le_of_mul_le_mul_left (by linarith) hs⟩
  · have h4 := mul_le_mul_of_nonneg_left h2 hs.le
    have h5 := mul_le_mul_of_nonneg_left h3 hs.le
    constructor <;> linarith

theorem gaussianReal_Icc_limitCoverage {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hg : 0 < g) (hv : 0 < v) :
    gaussianReal 0 (v / g).toNNReal
        (Icc (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2))) =
      ENNReal.ofReal (limitCoverage α (g / v)) := by
  have hz := (gaussianReal_Icc_normalQuantile hα).2
  have h0 : 0 < v / g := div_pos hv hg
  have h1 := gaussianReal_real_Icc_centered 0 (v := (v / g).toNNReal)
    (Real.toNNReal_pos.2 h0).ne' hz.le
  rw [zero_sub, zero_add, Real.coe_toNNReal _ h0.le] at h1
  rw [← ofReal_measureReal (measure_ne_top _ _), h1, limitCoverage, ← inv_div v g, Real.sqrt_inv,
    div_eq_mul_inv]

end Gaussian






theorem tendsto_equalTailed_of_gaussian_limits {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
    {μ : ∀ n, Measure (𝒳 n)} {ν : ∀ n, 𝒳 n → Measure ℝ} [∀ n x, IsProbabilityMeasure (ν n x)]
    {c θ : ∀ n, 𝒳 n → ℝ} {g v : ℝ} (hg : 0 < g) (hv : 0 < v)
    (hpost : ∀ δ : ℝ≥0∞, 0 < δ → Tendsto (fun n => μ n {x | δ ≤ wassersteinTwo
      ((ν n x).map fun y => √n * (y - c n x)) (gaussianReal 0 g.toNNReal)}) atTop (𝓝 0))
    (hsamp : ∀ s t : ℝ, Tendsto (fun n => μ n {x | √n * (c n x - θ n x) ∈ Icc s t}) atTop
      (𝓝 (gaussianReal 0 v.toNNReal (Icc s t)))) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => μ n {x | θ n x ∈ equalTailed (ν n x) α}) atTop
      (𝓝 (ENNReal.ofReal (limitCoverage α (g / v)))) := by
  have hs : 0 < √g := Real.sqrt_pos.2 hg
  have hvg : (v / g).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (div_pos hv hg)).ne'
  have hna : NullSingletonClass (gaussianReal 0 (v / g).toNNReal) := nullSingletonClass_gaussianReal hvg
  rw [← gaussianReal_Icc_limitCoverage hα hg hv]
  refine tendsto_coverage_of_limits (c := c) (r := fun n : ℕ => √n / √g) ?_ (fun δ hδ => ?_) (fun s t => ?_)
    hα
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos (Real.sqrt_pos.2 (by exact_mod_cast hn)) hs
  · have hc : ENNReal.ofReal √g ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
    refine (hpost (ENNReal.ofReal √g * δ) (ENNReal.mul_pos hc hδ.ne')).congr fun n => ?_
    congr 1
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, wassersteinTwo_rescale (ν n x) hg n (c n x),
      ENNReal.mul_le_mul_iff_right hc ENNReal.ofReal_ne_top]
  · rw [← gaussianReal_Icc_scaled hg hv]
    refine (hsamp (-(√g * t)) (-(√g * s))).congr fun n => ?_
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_Icc]
    have h1 : √(n : ℝ) / √g * (θ n x - c n x) = -(√n * (c n x - θ n x)) / √g := by ring
    rw [h1, le_div_iff₀ hs, div_le_iff₀ hs]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

end CovarianceLoss.PersistentCoverage
