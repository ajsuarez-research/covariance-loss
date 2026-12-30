import CovarianceLoss.ContinuationLimit.HilbertLimit
import CovarianceLoss.ContinuationLimit.WithinCellCovariance
import CovarianceLoss.ConditionalGaussian
















namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open TopologicalSpace (denseSeq denseRange_denseSeq)
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

variable {E : Type u} [MeasurableSpace E] {a : ℝ}

section Settle

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]



theorem SettlesAt.of_continuousAt {R : HarmonicRule E a} {f : E → ℝ} {Ψ : E → G} {ψ : G}
    {F : G → ℝ} (hF : ContinuousAt F ψ)
    (h : ∀ n (x : Fin n → E), smoothedVariance R f n x = F (∫ z, Ψ z ∂R.opinion n x)) :
    SettlesAt R f Ψ ψ (F ψ) := by
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 hF ε hε
  refine ⟨δ / 2, half_pos hδ, 0, fun n _ x hx => ?_⟩
  have h2 := h1 (x := ∫ z, Ψ z ∂R.opinion n x) (by
    rw [dist_eq_norm]
    linarith)
  rw [Real.dist_eq] at h2
  rw [h n x]
  exact h2.le

end Settle

section Dense




theorem tendsto_integral_of_dense {T : Type*} [TopologicalSpace T] {φ : T → E → ℝ}
    {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)] {p : Measure E} [IsProbabilityMeasure p]
    (hi : ∀ (t : T) (μ : Measure E) [IsProbabilityMeasure μ], Integrable (φ t) μ) {b : T → T → ℝ}
    (hb : ∀ t, Tendsto (b t) (𝓝 t) (𝓝 0)) (hφ : ∀ t s y, |φ t y - φ s y| ≤ b t s) {D : Set T}
    (hD : Dense D)
    (h : ∀ t ∈ D, Tendsto (fun n => ∫ y, φ t y ∂q n) atTop (𝓝 (∫ y, φ t y ∂p))) (t : T) :
    Tendsto (fun n => ∫ y, φ t y ∂q n) atTop (𝓝 (∫ y, φ t y ∂p)) := by
  have h1 (μ : Measure E) [IsProbabilityMeasure μ] (t s : T) :
      dist (∫ y, φ t y ∂μ) (∫ y, φ s y ∂μ) ≤ b t s := by
    rw [Real.dist_eq, ← integral_sub (hi t μ) (hi s μ)]
    exact abs_integral_le_of_abs_le (hφ t s)
  have h2 : Equicontinuous fun (n : ℕ) t => ∫ y, φ t y ∂q n := fun t =>
    Metric.equicontinuousAt_of_continuity_modulus (b t) (hb t) _
      (Eventually.of_forall fun s n => h1 (q n) t s)
  have h3 : Continuous fun t => ∫ y, φ t y ∂p := by
    refine continuous_iff_continuousAt.2 fun t => tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) (hb t)
    rw [dist_comm]
    exact h1 p t s
  exact (h2.isClosed_setOfPred_tendsto (l := atTop) h3).closure_subset_iff.2 h (hD t)

end Dense

section Mean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}





theorem ae_tendsto_integral_feature {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {p : Measure E} [IsProbabilityMeasure p] {q : ℕ → Ω → Measure E}
    [∀ n ω, IsProbabilityMeasure (q n ω)] (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (h : ∀ g : E → ℝ, Measurable g → (∃ C, ∀ y, |g y| ≤ C) →
      ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, g y ∂(q n ω)) atTop (𝓝 (∫ y, g y ∂p))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, Φ y ∂(q n ω)) atTop (𝓝 (∫ y, Φ y ∂p)) := by
  have hi (ν : Measure E) [IsProbabilityMeasure ν] : MemLp Φ 2 ν := memLp_two_of_norm_le hΦ hB ν
  have hi1 (ν : Measure E) [IsProbabilityMeasure ν] : Integrable Φ ν :=
    integrable_of_norm_le hΦ hB ν
  filter_upwards [Intervention.ae_tendsto_traceNorm_featureCovariance (p := p) hΦ hB h,
    h (fun y => ‖Φ y‖ ^ 2) (hΦ.norm.measurable.pow_const 2) ⟨B ^ 2, fun y => by
      rw [abs_pow, abs_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB y) 2⟩,
    h (fun y => ⟪∫ z, Φ z ∂p, Φ y⟫) (stronglyMeasurable_inner_left hΦ _).measurable
      ⟨_, abs_inner_le_of_norm_le hB _⟩] with ω h1 h2 h3
  have h4 := (tendsto_featureVariance_of_trace (fun n => hi (q n ω)) (hi p) h1).1
  have h5 : Tendsto (fun n => ‖∫ y, Φ y ∂(q n ω) - ∫ y, Φ y ∂p‖ ^ 2) atTop (𝓝 0) := by
    have h6 := ((h2.sub h4).sub (h3.const_mul 2)).add_const (‖∫ y, Φ y ∂p‖ ^ 2)
    have h7 : ∫ y, ‖Φ y‖ ^ 2 ∂p - featureVariance p Φ - 2 * ∫ y, ⟪∫ z, Φ z ∂p, Φ y⟫ ∂p +
        ‖∫ y, Φ y ∂p‖ ^ 2 = 0 := by
      rw [integral_inner (hi1 p), real_inner_self_eq_norm_sq, featureVariance]
      ring
    rw [h7] at h6
    refine h6.congr fun n => ?_
    rw [integral_inner (hi1 (q n ω)), featureVariance, norm_sub_sq_real, real_inner_comm]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h8 := h5.sqrt
  rw [Real.sqrt_zero] at h8
  exact h8.congr fun n => Real.sqrt_sq (norm_nonneg _)

end Mean

section Statistic

variable {J : Type v} [Fintype J] {cell : E → J}



noncomputable def cellStatistic (cell : E → J) (f : E → ℝ) (y : E) :
    EuclideanSpace ℝ (J ⊕ J ⊕ Unit) :=
  WithLp.toLp 2 (Sum.elim (fun j => (cell ⁻¹' {j}).indicator (fun _ => 1) y)
    (Sum.elim (fun j => (cell ⁻¹' {j}).indicator f y) fun _ => f y ^ 2))



noncomputable def cellVarianceMap (J : Type v) [Fintype J] (c : ℝ)
    (v : EuclideanSpace ℝ (J ⊕ J ⊕ Unit)) : ℝ :=
  c ^ 2 * v (Sum.inr (Sum.inr ())) +
    (1 - c ^ 2) * ∑ j : J, v (Sum.inr (Sum.inl j)) ^ 2 / v (Sum.inl j) -
      (∑ j : J, v (Sum.inr (Sum.inl j))) ^ 2

theorem continuousAt_cellVarianceMap (c : ℝ) {v : EuclideanSpace ℝ (J ⊕ J ⊕ Unit)}
    (hv : ∀ j : J, v (Sum.inl j) ≠ 0) : ContinuousAt (cellVarianceMap J c) v := by
  have h (i : J ⊕ J ⊕ Unit) : Continuous fun v : EuclideanSpace ℝ (J ⊕ J ⊕ Unit) => v i := by
    fun_prop
  refine ((continuousAt_const.mul (h _).continuousAt).add (continuousAt_const.mul ?_)).sub ?_
  · exact tendsto_finsetSum _ fun j _ =>
      ((h (Sum.inr (Sum.inl j))).continuousAt.pow 2).div (h (Sum.inl j)).continuousAt (hv j)
  · exact ((continuous_finsetSum _ fun j _ => h (Sum.inr (Sum.inl j))).pow 2).continuousAt

variable [MeasurableSpace J] [MeasurableSingletonClass J] (hcell : Measurable cell) {f : E → ℝ}
  (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
include hcell hf

theorem stronglyMeasurable_cellStatistic : StronglyMeasurable (cellStatistic cell f) := by
  have hA (j : J) : MeasurableSet (cell ⁻¹' {j}) := hcell (measurableSet_singleton j)
  refine Measurable.stronglyMeasurable ((WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun i => ?_))
  rcases i with j | j | _
  · exact measurable_const.indicator (hA j)
  · exact hf.indicator (hA j)
  · exact hf.pow_const 2

include hB

omit hcell hf [MeasurableSpace E] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem exists_norm_cellStatistic_le : ∃ C : ℝ, ∀ y, ‖cellStatistic cell f y‖ ≤ C := by
  refine ⟨√(∑ i : J ⊕ J ⊕ Unit,
    Sum.elim (fun _ => (1 : ℝ)) (Sum.elim (fun _ => B) fun _ => B ^ 2) i ^ 2), fun y => ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y)
  rcases i with j | j | _
  · change |(cell ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) y| ≤ 1
    by_cases hy : y ∈ cell ⁻¹' {j}
    · rw [Set.indicator_of_mem hy, abs_one]
    · rw [Set.indicator_of_notMem hy, abs_zero]
      exact zero_le_one
  · change |(cell ⁻¹' {j}).indicator f y| ≤ B
    by_cases hy : y ∈ cell ⁻¹' {j}
    · rw [Set.indicator_of_mem hy]
      exact hB y
    · rwa [Set.indicator_of_notMem hy, abs_zero]
  · change |f y ^ 2| ≤ B ^ 2
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2

 
theorem integral_cellStatistic (μ : Measure E) [IsProbabilityMeasure μ] :
    (∀ j, (∫ y, cellStatistic cell f y ∂μ) (Sum.inl j) = μ.real (cell ⁻¹' {j})) ∧
    (∀ j, (∫ y, cellStatistic cell f y ∂μ) (Sum.inr (Sum.inl j)) =
      ∫ y in cell ⁻¹' {j}, f y ∂μ) ∧
    (∫ y, cellStatistic cell f y ∂μ) (Sum.inr (Sum.inr ())) = ∫ y, f y ^ 2 ∂μ := by
  have hA (j : J) : MeasurableSet (cell ⁻¹' {j}) := hcell (measurableSet_singleton j)
  obtain ⟨C, hC⟩ := exists_norm_cellStatistic_le (cell := cell) hB
  have hi := integrable_of_norm_le (stronglyMeasurable_cellStatistic hcell hf) hC μ
  have h (i : J ⊕ J ⊕ Unit) : (∫ y, cellStatistic cell f y ∂μ) i =
      ∫ y, cellStatistic cell f y i ∂μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi).symm
  refine ⟨fun j => ?_, fun j => ?_, h _⟩
  · rw [h]
    change ∫ y, (cell ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) y ∂μ = _
    rw [integral_indicator_const _ (hA j), smul_eq_mul, mul_one]
  · rw [h]
    exact integral_indicator (hA j)

 
theorem variance_cellSmoothing (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : ∀ j, μ (cell ⁻¹' {j}) ≠ 0) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Var[cellSmoothing cell μ c f; μ] = cellVarianceMap J c (∫ y, cellStatistic cell f y ∂μ) := by
  obtain ⟨h1, h2, h3⟩ := integral_cellStatistic hcell hf hB μ
  have hff : ∀ y, |f y * f y| ≤ B * B := fun y => by
    rw [abs_mul]
    exact mul_le_mul (hB y) (hB y) (abs_nonneg _) ((abs_nonneg _).trans (hB y))
  have hsb : ∀ y, |cellSmoothing cell μ c f y| ≤ B := fun y =>
    norm_cellSmoothing_le (Φ := f) hμ hc0 hc1 (fun z => (Real.norm_eq_abs _).trans_le (hB z)) y
  have hsm := (stronglyMeasurable_cellSmoothing hcell μ c hf.stronglyMeasurable).measurable
  rw [variance_eq_sub (memLp_two_of_abs_le hsm hsb)]
  simp only [Pi.pow_apply, pow_two (cellSmoothing cell μ c f _)]
  rw [integral_cellSmoothing_mul hcell hμ c hf hf hB hB, integral_cellSmoothing hcell hμ c hf hB,
    cellVarianceMap, h3]
  simp only [h1, h2]
  have h4 : ∫ y, f y ∂μ = ∑ j, ∫ y in cell ⁻¹' {j}, f y ∂μ := by
    rw [integral_eq_sum_cond hcell μ hμ
      (Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB))]
    exact Finset.sum_congr rfl fun j _ => measureReal_mul_integral_cond (hμ j) f
  have h5 : ∫ y, f y ^ 2 ∂μ = ∑ j, μ.real (cell ⁻¹' {j}) * ∫ y, f y * f y ∂μ[|cell ⁻¹' {j}] := by
    simp only [pow_two]
    exact integral_eq_sum_cond hcell μ hμ
      (Integrable.of_bound (hf.mul hf).aestronglyMeasurable _ (ae_of_all _ hff))
  rw [h4, h5, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h6 := (measureReal_cell_pos (hμ j)).ne'
  rw [← measureReal_mul_integral_cond (hμ j) f]
  field_simp

end Statistic

section Limit

variable {J : Type v} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {cell : E → J}
  {c : ℝ} {R : HarmonicRule E a}

namespace SmoothsWithinCells

 
theorem smoothedVariance_eq (h : SmoothsWithinCells R cell c) (hcell : Measurable cell)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (n : ℕ) (x : Fin n → E) : smoothedVariance R f n x =
      cellVarianceMap J c (∫ y, cellStatistic cell f y ∂R.opinion n x) := by
  rw [← variance_cellSmoothing hcell hf hB (R.opinion n x) (h.cell_pos n x) hc0 hc1,
    smoothedVariance]
  congr 1
  funext y
  rw [h.integral_smoothing hc0 hc1 hf hB]
  rfl



theorem settlesAt (h : SmoothsWithinCells R cell c) (hcell : Measurable cell) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) (P : Measure E)
    [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) :
    SettlesAt R f (cellStatistic cell f) (∫ y, cellStatistic cell f y ∂P)
      Var[cellSmoothing cell P c f; P] := by
  rw [variance_cellSmoothing hcell hf hB P hP hc0 hc1]
  refine SettlesAt.of_continuousAt (continuousAt_cellVarianceMap c fun j => ?_)
    (h.smoothedVariance_eq hcell hc0 hc1 hf hB)
  rw [(integral_cellStatistic hcell hf hB P).1 j]
  exact (measureReal_cell_pos (hP j)).ne'

end SmoothsWithinCells

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {B : ℝ}

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem inner_cellSmoothing [CompleteSpace H] {P : Measure E} [IsProbabilityMeasure P]
    (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) (c : ℝ) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (t : H) (y : E) :
    ⟪t, cellSmoothing cell P c Φ y⟫ = cellSmoothing cell P c (fun z => ⟪t, Φ z⟫) y := by
  have := cond_isProbabilityMeasure (hP (cell y))
  rw [cellSmoothing, cellSmoothing, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    integral_inner (integrable_of_norm_le hΦ hB _), smul_eq_mul, smul_eq_mul]

variable (h : SmoothsWithinCells R cell c) (hcell : Measurable cell) (hc0 : 0 < c) (hc1 : c ≤ 1)
  (ha : 0 < a) {P : Measure E} [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0)
  [SecondCountableTopology H] (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
include h hcell hc0 hc1 ha hP hΦ hB

 
theorem SmoothsWithinCells.ae_tendsto_cellStatistic :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P), ∀ t : H,
      Tendsto (fun n => ∫ y, cellStatistic cell (fun z => ⟪t, Φ z⟫) y
        ∂R.opinion n (samplePrefix n x)) atTop
          (𝓝 (∫ y, cellStatistic cell (fun z => ⟪t, Φ z⟫) y ∂P)) := by
  have hA (j : J) : MeasurableSet (cell ⁻¹' {j}) := hcell (measurableSet_singleton j)
  have hm (t : H) : Measurable fun z => ⟪t, Φ z⟫ := (stronglyMeasurable_inner_left hΦ t).measurable
  have hb (t : H) : ∀ z, |⟪t, Φ z⟫| ≤ ‖t‖ * B := abs_inner_le_of_norm_le hB t
  have hb1 (t : H) (j : J) (z : E) :
      |(cell ⁻¹' {j}).indicator (fun z => ⟪t, Φ z⟫) z| ≤ ‖t‖ * B := by
    by_cases hz : z ∈ cell ⁻¹' {j}
    · rw [Set.indicator_of_mem hz]
      exact hb t z
    · rw [Set.indicator_of_notMem hz, abs_zero]
      exact (abs_nonneg _).trans (hb t z)
  have hb2 (t : H) (z : E) : |⟪t, Φ z⟫ ^ 2| ≤ (‖t‖ * B) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb t z) 2
  have h1 : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P), ∀ (k : ℕ) (j : J),
      Tendsto (fun n => ∫ y, (cell ⁻¹' {j}).indicator (fun z => ⟪denseSeq H k, Φ z⟫) y
        ∂R.opinion n (samplePrefix n x)) atTop
          (𝓝 (∫ y, (cell ⁻¹' {j}).indicator (fun z => ⟪denseSeq H k, Φ z⟫) y ∂P)) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun j => h.ae_tendsto_integral hcell hc0 hc1 ha hP
      ((hm _).indicator (hA j)) (hb1 _ j)
  have h2 : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P), ∀ k : ℕ,
      Tendsto (fun n => ∫ y, ⟪denseSeq H k, Φ y⟫ ^ 2 ∂R.opinion n (samplePrefix n x)) atTop
        (𝓝 (∫ y, ⟪denseSeq H k, Φ y⟫ ^ 2 ∂P)) :=
    ae_all_iff.2 fun k => h.ae_tendsto_integral hcell hc0 hc1 ha hP ((hm _).pow_const 2) (hb2 _)
  have h3 := ae_all_iff.2 fun j => h.ae_tendsto_cell hcell hc0 hc1 ha hP
    (measurable_const (a := (1 : ℝ))) (B := 1) (fun _ => by simp) j
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 t
  have hi {φ : E → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) (ν : Measure E)
      [IsProbabilityMeasure ν] : Integrable φ ν :=
    Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hC)
  have hsub (t s : H) (y : E) : |⟪t, Φ y⟫ - ⟪s, Φ y⟫| ≤ ‖t - s‖ * B := by
    rw [← inner_sub_left]
    exact hb _ y
  have hlim (t : H) : Tendsto (fun s : H => ‖t - s‖ * B) (𝓝 t) (𝓝 0) := by
    have h4 : Continuous fun s : H => ‖t - s‖ * B := by fun_prop
    have h5 := h4.tendsto t
    rwa [sub_self, norm_zero, zero_mul] at h5
  have hlim2 (t : H) : Tendsto (fun s : H => ‖t - s‖ * B * (‖t + s‖ * B)) (𝓝 t) (𝓝 0) := by
    have h4 : Continuous fun s : H => ‖t - s‖ * B * (‖t + s‖ * B) := by fun_prop
    have h5 := h4.tendsto t
    rwa [sub_self, norm_zero, zero_mul, zero_mul] at h5
  have hy1 (j : J) := tendsto_integral_of_dense
    (φ := fun (t : H) y => (cell ⁻¹' {j}).indicator (fun z => ⟪t, Φ z⟫) y)
    (q := fun n => R.opinion n (samplePrefix n x)) (p := P)
    (fun t ν _ => hi ((hm t).indicator (hA j)) (hb1 t j) ν) (b := fun t s => ‖t - s‖ * B) hlim
    (fun t s y => by
      by_cases hy : y ∈ cell ⁻¹' {j}
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        exact hsub t s y
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, sub_self, abs_zero]
        exact (abs_nonneg _).trans (hsub t s y)) (denseRange_denseSeq H)
    (by
      rintro _ ⟨k, rfl⟩
      exact hx1 k j) t
  have hy2 := tendsto_integral_of_dense (φ := fun (t : H) y => ⟪t, Φ y⟫ ^ 2)
    (q := fun n => R.opinion n (samplePrefix n x)) (p := P)
    (fun t ν _ => hi ((hm t).pow_const 2) (hb2 t) ν)
    (b := fun t s => ‖t - s‖ * B * (‖t + s‖ * B)) hlim2
    (fun t s y => by
      have h6 : ⟪t, Φ y⟫ ^ 2 - ⟪s, Φ y⟫ ^ 2 = ⟪t - s, Φ y⟫ * ⟪t + s, Φ y⟫ := by
        rw [inner_sub_left, inner_add_left]
        ring
      rw [h6, abs_mul]
      exact mul_le_mul (hb _ y) (hb _ y) (abs_nonneg _) ((abs_nonneg _).trans (hb _ y)))
    (denseRange_denseSeq H)
    (by
      rintro _ ⟨k, rfl⟩
      exact hx2 k) t
  have hc (ν : Measure E) [IsProbabilityMeasure ν] :=
    integral_cellStatistic hcell (hm t) (hb t) ν
  have hv (ν : Measure E) : ∫ y, cellStatistic cell (fun z => ⟪t, Φ z⟫) y ∂ν =
      WithLp.toLp 2 fun i => (∫ y, cellStatistic cell (fun z => ⟪t, Φ z⟫) y ∂ν) i := rfl
  rw [hv P]
  refine Tendsto.congr (fun n => (hv _).symm)
    (((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_))
  rcases i with j | j | _
  · rw [(hc P).1 j]
    exact (hx3 j).1.congr fun n => ((hc _).1 j).symm
  · rw [(hc P).2.1 j]
    refine Tendsto.congr (fun n => ((hc _).2.1 j).symm) ?_
    simpa only [integral_indicator (hA j)] using hy1 j
  · rw [(hc P).2.2]
    exact hy2.congr fun n => ((hc _).2.2).symm

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]

omit [Fintype J] in


theorem SmoothsWithinCells.ae_tendsto_cell_feature (j : J) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => ∫ z, Φ z ∂(R.opinion n (samplePrefix n x))[|cell ⁻¹' {j}]) atTop
          (𝓝 (∫ z, Φ z ∂P[|cell ⁻¹' {j}])) ∧
        Tendsto (fun n => traceNorm
          (featureCovariance (R.opinion n (samplePrefix n x))[|cell ⁻¹' {j}] Φ -
            featureCovariance P[|cell ⁻¹' {j}] Φ)) atTop (𝓝 0) := by
  have := cond_isProbabilityMeasure (hP j)
  have (n : ℕ) (x : ℕ → E) := cond_isProbabilityMeasure (h.cell_pos n (samplePrefix n x) j)
  have h1 : ∀ g : E → ℝ, Measurable g → (∃ C, ∀ y, |g y| ≤ C) →
      ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P),
        Tendsto (fun n => ∫ y, g y ∂(R.opinion n (samplePrefix n x))[|cell ⁻¹' {j}]) atTop
          (𝓝 (∫ y, g y ∂P[|cell ⁻¹' {j}])) := fun g hg ⟨C, hC⟩ =>
    (h.ae_tendsto_cell hcell hc0 hc1 ha hP hg hC j).mono fun _ hx => hx.2
  exact (ae_tendsto_integral_feature
      (q := fun n x => (R.opinion n (samplePrefix n x))[|cell ⁻¹' {j}]) hΦ hB h1).and
    (Intervention.ae_tendsto_traceNorm_featureCovariance
      (q := fun n x => (R.opinion n (samplePrefix n x))[|cell ⁻¹' {j}]) hΦ hB h1)

 
theorem SmoothsWithinCells.ae_tendsto_feature :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => ∫ z, Φ z ∂R.opinion n (samplePrefix n x)) atTop (𝓝 (∫ z, Φ z ∂P)) ∧
        Tendsto (fun n => traceNorm (featureCovariance (R.opinion n (samplePrefix n x)) Φ -
          featureCovariance P Φ)) atTop (𝓝 0) := by
  have h1 : ∀ g : E → ℝ, Measurable g → (∃ C, ∀ y, |g y| ≤ C) →
      ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P),
        Tendsto (fun n => ∫ y, g y ∂R.opinion n (samplePrefix n x)) atTop (𝓝 (∫ y, g y ∂P)) :=
    fun g hg ⟨C, hC⟩ => h.ae_tendsto_integral hcell hc0 hc1 ha hP hg hC
  exact (ae_tendsto_integral_feature
      (q := fun n x => R.opinion n (samplePrefix n x)) hΦ hB h1).and
    (Intervention.ae_tendsto_traceNorm_featureCovariance
      (q := fun n x => R.opinion n (samplePrefix n x)) hΦ hB h1)

variable [StandardBorelSpace E] [Nonempty E]




theorem SmoothsWithinCells.ae_tendsto_wassersteinTwo {N : ProbabilityMeasure H}
    [IsGaussian (N : Measure H)] (hN0 : (∫ z, z ∂(N : Measure H)) = 0)
    (hN : featureCovariance (N : Measure H) id =
      betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => wassersteinTwo (R.scaledFeatureLaw Φ n (samplePrefix n x) : Measure H)
        (N : Measure H)) atTop (𝓝 0) := by
  have hm (t : H) : Measurable fun z => ⟪t, Φ z⟫ := (stronglyMeasurable_inner_left hΦ t).measurable
  have hb (t : H) : ∀ z, |⟪t, Φ z⟫| ≤ ‖t‖ * B := abs_inner_le_of_norm_le hB t
  have hsm := stronglyMeasurable_cellSmoothing hcell P c hΦ
  have hsb := norm_cellSmoothing_le hP hc0.le hc1 hB
  choose C hC using fun t : H => exists_norm_cellStatistic_le (cell := cell) (hb t)
  filter_upwards [h.ae_tendsto_feature hcell hc0 hc1 ha hP hΦ hB,
    h.ae_tendsto_cellStatistic hcell hc0 hc1 ha hP hΦ hB] with x h1 h2
  refine tendsto_wassersteinTwo_of_settlesAt R ha hΦ hB
    (Ψ := fun t => cellStatistic cell fun z => ⟪t, Φ z⟫)
    (fun t => stronglyMeasurable_cellStatistic hcell (hm t)) hC
    (v := fun t => Var[cellSmoothing cell P c fun z => ⟪t, Φ z⟫; P]) (fun t => variance_nonneg _ _)
    (fun t => h.settlesAt hcell hc0.le hc1 (hm t) (hb t) P hP) tendsto_id
    (fun n => samplePrefix n x) h2 h1.2 fun t => ?_
  rw [HarmonicRule.inner_feature_gaussian (memLp_two_of_norm_le hsm hsb P) hN0
    (by rw [hN, featureCovariance_cellSmoothing hcell hP hΦ hB hc0.le hc1]) t,
    featureVariance_eq_variance ((memLp_two_of_norm_le hsm hsb P).const_inner t)]
  simp only [inner_cellSmoothing hP c hΦ hB]

omit h hc0 ha [SecondCountableTopology H] in
 
theorem exists_within_cell_gaussian [SecondCountableTopology H] (hc0 : 0 ≤ c) :
    ∃ N : ProbabilityMeasure H, IsGaussian (N : Measure H) ∧ (∫ z, z ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id =
        betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ := by
  obtain ⟨N, h1, h2, h3, -⟩ := HarmonicRule.exists_feature_gaussian P
    (stronglyMeasurable_cellSmoothing hcell P c hΦ) (norm_cellSmoothing_le hP hc0 hc1 hB)
  exact ⟨N, h1, h2, h3.trans (featureCovariance_cellSmoothing hcell hP hΦ hB hc0 hc1)⟩

omit h ha in





theorem withinCellRule_conditional_limit (ha : 0 < a) (q₀ : ProbabilityMeasure E)
    (h0 : ∀ j, (q₀ : Measure E) (cell ⁻¹' {j}) ≠ 0) :
    ∃ N : ProbabilityMeasure H, IsGaussian (N : Measure H) ∧ (∫ z, z ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id =
        betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ ∧
      ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P),
        Tendsto (fun n => wassersteinTwo ((withinCellRule ha q₀ hcell hc0.le hc1).scaledFeatureLaw
          Φ n (samplePrefix n x) : Measure H) (N : Measure H)) atTop (𝓝 0) := by
  obtain ⟨N, h1, h2, h3⟩ := exists_within_cell_gaussian hcell hc1 hP hΦ hB hc0.le
  exact ⟨N, h1, h2, h3, (smoothsWithinCells_withinCellRule ha q₀ hcell hc0.le hc1
    h0).ae_tendsto_wassersteinTwo hcell hc0 hc1 ha hP hΦ hB h2 h3⟩

end Limit

end CovarianceLoss.ContinuationLimit
