import CovarianceLoss.ContinuationLimit.WithinCellConsistency
import CovarianceLoss.Intervention.CovarianceConsistency














namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

variable {E : Type u} [MeasurableSpace E] {J : Type v} {cell : E → J} {μ : Measure E}

section Smoothing

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

 
noncomputable def cellSmoothing (cell : E → J) (μ : Measure E) (c : ℝ) (Φ : E → F) (y : E) : F :=
  c • Φ y + (1 - c) • ∫ z, Φ z ∂μ[|cell ⁻¹' {cell y}]

theorem cellSmoothing_one (cell : E → J) (μ : Measure E) (Φ : E → F) :
    cellSmoothing cell μ 1 Φ = Φ := by
  funext y
  rw [cellSmoothing, sub_self, zero_smul, add_zero, one_smul]

variable [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

theorem stronglyMeasurable_cellSmoothing (hcell : Measurable cell) (μ : Measure E) (c : ℝ)
    {Φ : E → F} (hΦ : StronglyMeasurable Φ) : StronglyMeasurable (cellSmoothing cell μ c Φ) := by
  refine (hΦ.const_smul c).add (StronglyMeasurable.const_smul ?_ _)
  exact (StronglyMeasurable.of_discrete
    (f := fun j => ∫ z, Φ z ∂μ[|cell ⁻¹' {j}])).comp_measurable hcell

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem norm_cellSmoothing_le [IsFiniteMeasure μ] (hμ : ∀ j, μ (cell ⁻¹' {j}) ≠ 0) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {Φ : E → F} {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B) (y : E) :
    ‖cellSmoothing cell μ c Φ y‖ ≤ B := by
  have := cond_isProbabilityMeasure (hμ (cell y))
  have h1 : ‖∫ z, Φ z ∂μ[|cell ⁻¹' {cell y}]‖ ≤ B := by
    have h2 := norm_integral_le_of_norm_le_const (μ := μ[|cell ⁻¹' {cell y}]) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h2
  calc ‖cellSmoothing cell μ c Φ y‖
      ≤ c * ‖Φ y‖ + (1 - c) * ‖∫ z, Φ z ∂μ[|cell ⁻¹' {cell y}]‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc0, Real.norm_of_nonneg (sub_nonneg.2 hc1)]
    _ ≤ c * B + (1 - c) * B := add_le_add (mul_le_mul_of_nonneg_left (hB y) hc0)
        (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hc1))
    _ = B := by ring

end Smoothing

section Scalar

variable [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (hcell : Measurable cell)
  [IsProbabilityMeasure μ] (hμ : ∀ j, μ (cell ⁻¹' {j}) ≠ 0) (c : ℝ)
include hcell hμ



theorem integral_cellSmoothing_mul {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g) {B D : ℝ}
    (hB : ∀ y, |f y| ≤ B) (hD : ∀ y, |g y| ≤ D) :
    ∫ y, cellSmoothing cell μ c f y * cellSmoothing cell μ c g y ∂μ =
      ∑ j, μ.real (cell ⁻¹' {j}) * (c ^ 2 * ∫ y, f y * g y ∂μ[|cell ⁻¹' {j}] +
        (1 - c ^ 2) * ((∫ y, f y ∂μ[|cell ⁻¹' {j}]) * ∫ y, g y ∂μ[|cell ⁻¹' {j}])) := by
  have hA (j : J) : MeasurableSet (cell ⁻¹' {j}) := hcell (measurableSet_singleton j)
  have hi {φ : E → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) (ν : Measure E)
      [IsFiniteMeasure ν] : Integrable φ ν :=
    Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hC)
  have hfg : ∀ y, |f y * g y| ≤ B * D := fun y => by
    rw [abs_mul]
    exact mul_le_mul (hB y) (hD y) (abs_nonneg _) ((abs_nonneg _).trans (hB y))
  have hS (φ : E → ℝ) (j : J) : ∀ᵐ y ∂μ[|cell ⁻¹' {j}], cellSmoothing cell μ c φ y =
      c * φ y + (1 - c) * ∫ z, φ z ∂μ[|cell ⁻¹' {j}] := by
    filter_upwards [ae_cond_mem (hA j)] with y hy
    have h1 : cell y = j := hy
    rw [cellSmoothing, h1, smul_eq_mul, smul_eq_mul]
  have hcl (φ : E → ℝ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) :
      ∃ C', ∀ y, |cellSmoothing cell μ c φ y| ≤ C' := by
    refine ⟨|c| * C + |1 - c| * C, fun y => ?_⟩
    have := cond_isProbabilityMeasure (hμ (cell y))
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg _)
    · rw [smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_of_abs_le hC) (abs_nonneg _)
  obtain ⟨B', hB'⟩ := hcl f hB
  obtain ⟨D', hD'⟩ := hcl g hD
  have hmf := (stronglyMeasurable_cellSmoothing hcell μ c hf.stronglyMeasurable).measurable
  have hmg := (stronglyMeasurable_cellSmoothing hcell μ c hg.stronglyMeasurable).measurable
  have hprod : Integrable (fun y => cellSmoothing cell μ c f y * cellSmoothing cell μ c g y) μ :=
    hi (hmf.mul hmg) (C := B' * D') (fun y => by
      rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul (hB' y) (hD' y) (abs_nonneg _) ((abs_nonneg _).trans (hB' y))) μ
  rw [integral_eq_sum_cond hcell μ hμ hprod]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := cond_isProbabilityMeasure (hμ j)
  congr 1
  set mf := ∫ z, f z ∂μ[|cell ⁻¹' {j}]
  set mg := ∫ z, g z ∂μ[|cell ⁻¹' {j}]
  have h1 : ∫ y, cellSmoothing cell μ c f y * cellSmoothing cell μ c g y ∂μ[|cell ⁻¹' {j}] =
      ∫ y, (c ^ 2 * (f y * g y) + (c * (1 - c) * mg) * f y + (c * (1 - c) * mf) * g y +
        (1 - c) ^ 2 * (mf * mg)) ∂μ[|cell ⁻¹' {j}] := by
    refine integral_congr_ae ?_
    filter_upwards [hS f j, hS g j] with y h2 h3
    rw [h2, h3]
    ring
  have i1 : Integrable (fun y => c ^ 2 * (f y * g y)) μ[|cell ⁻¹' {j}] :=
    (hi (hf.mul hg) hfg _).const_mul _
  have i2 : Integrable (fun y => c * (1 - c) * mg * f y) μ[|cell ⁻¹' {j}] :=
    (hi hf hB _).const_mul _
  have i3 : Integrable (fun y => c * (1 - c) * mf * g y) μ[|cell ⁻¹' {j}] :=
    (hi hg hD _).const_mul _
  have i4 : Integrable (fun y => c ^ 2 * (f y * g y) + c * (1 - c) * mg * f y)
    μ[|cell ⁻¹' {j}] := i1.add i2
  have i5 : Integrable (fun y => c ^ 2 * (f y * g y) + c * (1 - c) * mg * f y +
    c * (1 - c) * mf * g y) μ[|cell ⁻¹' {j}] := i4.add i3
  rw [h1, integral_add i5 (integrable_const _), integral_add i4 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    one_smul]
  ring

 
theorem integral_cellSmoothing {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) :
    ∫ y, cellSmoothing cell μ c f y ∂μ = ∫ y, f y ∂μ := by
  have hi (ν : Measure E) [IsFiniteMeasure ν] : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 := integral_cellSmoothing_mul hcell hμ c hf (measurable_const (a := (1 : ℝ))) hB
    (D := 1) (fun _ => by simp)
  have h2 (y : E) : cellSmoothing cell μ c (fun _ => (1 : ℝ)) y = 1 := by
    have := cond_isProbabilityMeasure (hμ (cell y))
    rw [cellSmoothing, integral_const, probReal_univ]
    simp
  simp only [h2, mul_one] at h1
  rw [h1, integral_eq_sum_cond hcell μ hμ (hi μ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := cond_isProbabilityMeasure (hμ j)
  rw [integral_const, probReal_univ, one_smul]
  ring

end Scalar

section Covariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem inner_integral_left {ν : Measure E} {Φ : E → H} (hi : Integrable Φ ν) (u : H) :
    ⟪∫ z, Φ z ∂ν, u⟫ = ∫ z, ⟪Φ z, u⟫ ∂ν := by
  rw [real_inner_comm, ← integral_inner hi]
  simp only [real_inner_comm]

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [Fintype J]
  {Φ : E → H} {B : ℝ}

 
noncomputable def betweenCovariance (cell : E → J) (P : Measure E) (Φ : E → H) : H →L[ℝ] H :=
  ∑ j, P.real (cell ⁻¹' {j}) • rankOne ℝ (∫ z, Φ z ∂P[|cell ⁻¹' {j}] - ∫ z, Φ z ∂P)
    (∫ z, Φ z ∂P[|cell ⁻¹' {j}] - ∫ z, Φ z ∂P)

 
noncomputable def withinCovariance (cell : E → J) (P : Measure E) (Φ : E → H) : H →L[ℝ] H :=
  ∑ j, P.real (cell ⁻¹' {j}) • featureCovariance P[|cell ⁻¹' {j}] Φ

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem inner_betweenCovariance (cell : E → J) (P : Measure E) (Φ : E → H) (u v : H) :
    ⟪betweenCovariance cell P Φ u, v⟫ = ∑ j, P.real (cell ⁻¹' {j}) *
      (⟪∫ z, Φ z ∂P[|cell ⁻¹' {j}] - ∫ z, Φ z ∂P, u⟫ *
        ⟪∫ z, Φ z ∂P[|cell ⁻¹' {j}] - ∫ z, Φ z ∂P, v⟫) := by
  simp only [betweenCovariance, sum_apply, smul_apply, sum_inner, real_inner_smul_left,
    Intervention.inner_rankOne]

omit [SecondCountableTopology H] in
theorem inner_withinCovariance (cell : E → J) (P : Measure E) (Φ : E → H) (u v : H) :
    ⟪withinCovariance cell P Φ u, v⟫ = ∑ j, P.real (cell ⁻¹' {j}) *
      ⟪featureCovariance P[|cell ⁻¹' {j}] Φ u, v⟫ := by
  simp only [withinCovariance, sum_apply, smul_apply, sum_inner, real_inner_smul_left]

variable [MeasurableSpace J] [MeasurableSingletonClass J] (hcell : Measurable cell)
  {P : Measure E} [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0)
  (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
include hcell hP hΦ hB



theorem featureCovariance_cellSmoothing {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    featureCovariance P (cellSmoothing cell P c Φ) =
      betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ := by
  have hi (ν : Measure E) [IsProbabilityMeasure ν] : Integrable Φ ν := integrable_of_norm_le hΦ hB ν
  have hsm := stronglyMeasurable_cellSmoothing hcell P c hΦ
  have hsb := norm_cellSmoothing_le hP hc0 hc1 hB
  have hm (u : H) : Measurable fun z => ⟪Φ z, u⟫ := (hΦ.inner stronglyMeasurable_const).measurable
  have hb (u : H) (z : E) : |⟪Φ z, u⟫| ≤ B * ‖u‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _))
  have hs (u : H) (y : E) : ⟪cellSmoothing cell P c Φ y, u⟫ =
      cellSmoothing cell P c (fun z => ⟪Φ z, u⟫) y := by
    have := cond_isProbabilityMeasure (hP (cell y))
    rw [cellSmoothing, cellSmoothing, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_integral_left (hi _), smul_eq_mul, smul_eq_mul]
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
  rw [Intervention.inner_featureCovariance (memLp_two_of_norm_le hsm hsb P),
    inner_integral_left (integrable_of_norm_le hsm hsb P),
    inner_integral_left (integrable_of_norm_le hsm hsb P)]
  simp only [hs]
  rw [integral_cellSmoothing_mul hcell hP c (hm u) (hm v) (hb u) (hb v),
    integral_cellSmoothing hcell hP c (hm u) (hb u),
    integral_cellSmoothing hcell hP c (hm v) (hb v), add_apply, smul_apply, inner_add_left,
    real_inner_smul_left, inner_betweenCovariance, inner_withinCovariance]
  have h1 (j : J) (w : H) : ⟪∫ z, Φ z ∂P[|cell ⁻¹' {j}] - ∫ z, Φ z ∂P, w⟫ =
      ∫ z, ⟪Φ z, w⟫ ∂P[|cell ⁻¹' {j}] - ∫ z, ⟪Φ z, w⟫ ∂P := by
    have := cond_isProbabilityMeasure (hP j)
    rw [inner_sub_left, inner_integral_left (hi _), inner_integral_left (hi _)]
  have h2 (j : J) : ⟪featureCovariance P[|cell ⁻¹' {j}] Φ u, v⟫ =
      ∫ z, ⟪Φ z, u⟫ * ⟪Φ z, v⟫ ∂P[|cell ⁻¹' {j}] -
        (∫ z, ⟪Φ z, u⟫ ∂P[|cell ⁻¹' {j}]) * ∫ z, ⟪Φ z, v⟫ ∂P[|cell ⁻¹' {j}] := by
    have := cond_isProbabilityMeasure (hP j)
    rw [Intervention.inner_featureCovariance (memLp_two_of_norm_le hΦ hB _),
      inner_integral_left (hi _), inner_integral_left (hi _)]
  have h3 (w : H) := integral_eq_sum_cond hcell P hP
    (Integrable.of_bound (μ := P) (hm w).aestronglyMeasurable _ (ae_of_all _ (hb w)))
  have h4 : ∑ j, P.real (cell ⁻¹' {j}) = 1 := by
    have h5 := integral_eq_sum_cond hcell P hP (integrable_const (1 : ℝ))
    rw [integral_const, probReal_univ, one_smul] at h5
    rw [h5]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := cond_isProbabilityMeasure (hP j)
    rw [integral_const, probReal_univ, one_smul, mul_one]
  simp only [h1, h2]
  set U := ∫ z, ⟪Φ z, u⟫ ∂P with hU
  set V := ∫ z, ⟪Φ z, v⟫ ∂P with hV
  have h6 (j : J) : P.real (cell ⁻¹' {j}) * (c ^ 2 * ∫ y, ⟪Φ y, u⟫ * ⟪Φ y, v⟫ ∂P[|cell ⁻¹' {j}] +
      (1 - c ^ 2) * ((∫ y, ⟪Φ y, u⟫ ∂P[|cell ⁻¹' {j}]) * ∫ y, ⟪Φ y, v⟫ ∂P[|cell ⁻¹' {j}])) =
      P.real (cell ⁻¹' {j}) * ((∫ z, ⟪Φ z, u⟫ ∂P[|cell ⁻¹' {j}] - U) *
        (∫ z, ⟪Φ z, v⟫ ∂P[|cell ⁻¹' {j}] - V)) +
      c ^ 2 * (P.real (cell ⁻¹' {j}) * (∫ z, ⟪Φ z, u⟫ * ⟪Φ z, v⟫ ∂P[|cell ⁻¹' {j}] -
        (∫ z, ⟪Φ z, u⟫ ∂P[|cell ⁻¹' {j}]) * ∫ z, ⟪Φ z, v⟫ ∂P[|cell ⁻¹' {j}])) +
      V * (P.real (cell ⁻¹' {j}) * ∫ z, ⟪Φ z, u⟫ ∂P[|cell ⁻¹' {j}]) +
      U * (P.real (cell ⁻¹' {j}) * ∫ z, ⟪Φ z, v⟫ ∂P[|cell ⁻¹' {j}]) -
      U * V * P.real (cell ⁻¹' {j}) := by ring
  rw [Finset.sum_congr rfl fun j _ => h6 j, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, h4, ← h3 u, ← h3 v, ← hU, ← hV]
  ring

 
theorem featureCovariance_eq_between_add_within :
    featureCovariance P Φ = betweenCovariance cell P Φ + withinCovariance cell P Φ := by
  have h1 := featureCovariance_cellSmoothing hcell hP hΦ hB zero_le_one le_rfl
  rwa [cellSmoothing_one, one_pow, one_smul] at h1

omit [MeasurableSpace J] [MeasurableSingletonClass J] hcell hP hΦ hB [IsProbabilityMeasure P]
  [SecondCountableTopology H] in
theorem isPositive_withinCovariance (cell : E → J) (P : Measure E) (Φ : E → H) :
    (withinCovariance cell P Φ).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ fun _ _ =>
    (featureCovariance_positive _ Φ).smul_of_nonneg measureReal_nonneg

omit [MeasurableSpace J] [MeasurableSingletonClass J] hcell hP hΦ hB [IsProbabilityMeasure P]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [CompleteSpace H] in
theorem isPositive_betweenCovariance (cell : E → J) (P : Measure E) (Φ : E → H) :
    (betweenCovariance cell P Φ).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ fun _ _ =>
    (isPositive_rankOne_self _).smul_of_nonneg measureReal_nonneg




theorem covariance_order {c : ℝ} (hc : 1 / 2 < c) (hc1 : c ≤ 1) :
    betweenCovariance cell P Φ + (c ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ -
        featureCovariance P Φ = ((1 - c) ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ ∧
      featureCovariance P Φ - (betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ) =
        (1 - c ^ 2) • withinCovariance cell P Φ ∧
      (betweenCovariance cell P Φ + (c ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ -
        featureCovariance P Φ).IsPositive ∧
      (featureCovariance P Φ -
        (betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ)).IsPositive := by
  have h0 : 0 < 2 * c - 1 := by linarith
  have h1 : betweenCovariance cell P Φ + (c ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ -
      featureCovariance P Φ = ((1 - c) ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ := by
    rw [featureCovariance_eq_between_add_within hcell hP hΦ hB, add_sub_add_left_eq_sub]
    nth_rewrite 2 [← one_smul ℝ (withinCovariance cell P Φ)]
    rw [← sub_smul]
    congr 1
    rw [eq_div_iff h0.ne', sub_mul, div_mul_cancel₀ _ h0.ne']
    ring
  have h2 : featureCovariance P Φ -
      (betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ) =
        (1 - c ^ 2) • withinCovariance cell P Φ := by
    rw [featureCovariance_eq_between_add_within hcell hP hΦ hB, add_sub_add_left_eq_sub, sub_smul,
      one_smul]
  have h3 : 0 ≤ 1 - c ^ 2 := by nlinarith
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1]
    exact (isPositive_withinCovariance cell P Φ).smul_of_nonneg (by positivity)
  · rw [h2]
    exact (isPositive_withinCovariance cell P Φ).smul_of_nonneg h3

end Covariance

end CovarianceLoss.ContinuationLimit
