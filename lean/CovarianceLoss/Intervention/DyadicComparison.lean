import CovarianceLoss.Intervention.CellComparison

















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

section Oscillation

variable {ψ : ℝ → ℝ} {j : ℕ} {k : ℤ}

 
noncomputable def cellOscillation (ψ : ℝ → ℝ) (A : Set ℝ) : ℝ :=
  Metric.diam (ψ '' A)

theorem abs_sub_le_of_mem_cell (hψ : ContDiff ℝ 1 ψ) {x y z : ℝ} (hx : x ∈ dyadicIndex j ⁻¹' {k})
    (hy : y ∈ dyadicIndex j ⁻¹' {k}) (hz : z ∈ dyadicIndex j ⁻¹' {k}) :
    |ψ z - ψ y| ≤ (2 ^ j)⁻¹ * unitEnvelope (deriv ψ) x := by
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hy hz
  exact abs_sub_le_mul_unitEnvelope_of_mem hψ (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
    (abs_sub_le_of_dyadicIndex_eq (hx.trans hy.symm))
    (abs_sub_le_of_dyadicIndex_eq (hx.trans hz.symm))
    (abs_sub_le_of_dyadicIndex_eq (hy.trans hz.symm))

theorem unitEnvelope_deriv_nonneg (hψ : ContDiff ℝ 1 ψ) (x : ℝ) : 0 ≤ unitEnvelope (deriv ψ) x :=
  (abs_nonneg _).trans (abs_le_unitEnvelope (hψ.continuous_deriv le_rfl) (x := x) (y := x)
    (by simp))

 
theorem cellOscillation_le (hψ : ContDiff ℝ 1 ψ) {x : ℝ} (hx : x ∈ dyadicIndex j ⁻¹' {k}) :
    cellOscillation ψ (dyadicIndex j ⁻¹' {k}) ≤ (2 ^ j)⁻¹ * unitEnvelope (deriv ψ) x := by
  refine Metric.diam_le_of_forall_dist_le
    (mul_nonneg (by positivity) (unitEnvelope_deriv_nonneg hψ x)) ?_
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  rw [Real.dist_eq]
  exact abs_sub_le_of_mem_cell hψ hx hz hy

theorem abs_sub_le_cellOscillation (hψ : ContDiff ℝ 1 ψ) :
    ∀ y ∈ dyadicIndex j ⁻¹' {k}, ∀ z ∈ dyadicIndex j ⁻¹' {k},
      |ψ z - ψ y| ≤ cellOscillation ψ (dyadicIndex j ⁻¹' {k}) := by
  intro y hy z hz
  have hb : Bornology.IsBounded (ψ '' (dyadicIndex j ⁻¹' {k})) := by
    refine Metric.isBounded_iff.2 ⟨(2 ^ j)⁻¹ * unitEnvelope (deriv ψ) y, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [Real.dist_eq]
    exact abs_sub_le_of_mem_cell hψ hy ht hs
  rw [← Real.dist_eq]
  exact Metric.dist_le_diam_of_mem hb (Set.mem_image_of_mem ψ hz) (Set.mem_image_of_mem ψ hy)

end Oscillation

section GeneralRule

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} {P : Measure E}
  [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Φ : E → H} {B : ℝ} {w : ℕ → ℝ}

 
theorem nextVariance_le_integral_sq {g : ∀ n, (Fin n → E) → E → H} {n : ℕ} {x : Fin n → E}
    (hg : MemLp (g n x) 2 P) : nextVariance P g n x ≤ ∫ y, ‖g n x y‖ ^ 2 ∂P := by
  have h1 : nextVariance P g n x = featureVariance P (g n x) := (featureVariance_eq hg).symm
  rw [h1, featureVariance]
  exact sub_le_self _ (sq_nonneg _)

omit [CompleteSpace H] in
 
theorem memLp_displacement (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ)
    (x : Fin n → E) : MemLp (R.displacement Φ n x) 2 P := by
  have h1 : StronglyMeasurable fun y => R.displacement Φ n x y :=
    (R.stronglyMeasurable_displacement hΦ n).comp_measurable
      (g := fun y : E => (x, y)) measurable_prodMk_left
  exact MemLp.of_bound h1.aestronglyMeasurable (2 * B)
    (ae_of_all _ fun y => R.norm_displacement_le hB n x y)

 
theorem MovesAtMost.integral_sq_displacement_le (h : MovesAtMost R Φ w)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : ∀ n, 0 ≤ w n) (n : ℕ)
    (x : Fin n → E) : ∫ y, ‖R.displacement Φ n x y‖ ^ 2 ∂P ≤ w n ^ 2 := by
  have h1 : ∀ y, ‖R.displacement Φ n x y‖ ^ 2 ≤ w n ^ 2 := fun y =>
    pow_le_pow_left₀ (norm_nonneg _) (h.norm_displacement_le hΦ hB hw n x y) 2
  have h2 : ∫ y, ‖R.displacement Φ n x y‖ ^ 2 ∂P ≤ ∫ _, w n ^ 2 ∂P :=
    integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (integrable_const _)
      (ae_of_all _ h1)
  rwa [integral_const, probReal_univ, one_smul] at h2

end GeneralRule

section Comparison

variable {Q₀ P : Measure ℝ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] {ψ : ℝ → ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : ℝ → H}
  {B L : ℝ}

omit [IsProbabilityMeasure Q₀] in
theorem measure_cell_ne_zero (hQ : volume ≪ Q₀) (j : ℕ) (k : ℤ) :
    Q₀ (dyadicIndex j ⁻¹' {k}) ≠ 0 := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have h1 : dyadicIndex j ((k : ℝ) * (2 ^ j)⁻¹) = k := by
    rw [dyadicIndex, mul_comm, inv_mul_cancel_right₀ hp.ne', Int.floor_intCast]
  have h2 := (chargesCells_dyadicIndex hQ j).ne_zero ((k : ℝ) * (2 ^ j)⁻¹)
  rwa [h1] at h2




theorem half_tvDist_dyadic_le (hQ : volume ≪ Q₀) (hψ : ContDiff ℝ 1 ψ)
    (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (j : ℕ) (k : ℤ) :
    tvDist P[|dyadicIndex j ⁻¹' {k}] Q₀[|dyadicIndex j ⁻¹' {k}] / 2 ≤
        1 - Real.exp (-cellOscillation ψ (dyadicIndex j ⁻¹' {k})) ∧
      ∀ x ∈ dyadicIndex j ⁻¹' {k}, 1 - Real.exp (-cellOscillation ψ (dyadicIndex j ⁻¹' {k})) ≤
        (2 ^ j)⁻¹ * unitEnvelope (deriv ψ) x :=
  ⟨half_tvDist_cond_le hψ.continuous.measurable hP
    (measurable_dyadicIndex j (measurableSet_singleton k)) (measure_cell_ne_zero hQ j k)
    (abs_sub_le_cellOscillation hψ),
    fun _ hx => (one_sub_exp_neg_le _).trans (cellOscillation_le hψ hx)⟩



theorem norm_dyadic_mean_sub_le (hQ : volume ≪ Q₀) (hψ : ContDiff ℝ 1 ψ)
    (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y)))
    (hΦ : StronglyMeasurable Φ) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) (j : ℕ) (k : ℤ) :
    ‖∫ y, Φ y ∂Q₀[|dyadicIndex j ⁻¹' {k}] - ∫ y, Φ y ∂P[|dyadicIndex j ⁻¹' {k}]‖ ≤
        L * (2 ^ j)⁻¹ *
          (tvDist P[|dyadicIndex j ⁻¹' {k}] Q₀[|dyadicIndex j ⁻¹' {k}] / 2) ∧
      ∀ x ∈ dyadicIndex j ⁻¹' {k}, L * (2 ^ j)⁻¹ *
          (tvDist P[|dyadicIndex j ⁻¹' {k}] Q₀[|dyadicIndex j ⁻¹' {k}] / 2) ≤
        L * ((2 ^ j)⁻¹) ^ 2 * unitEnvelope (deriv ψ) x := by
  have hA : MeasurableSet (dyadicIndex j ⁻¹' {k}) :=
    measurable_dyadicIndex j (measurableSet_singleton k)
  have hQP : Q₀ ≪ P := by
    rw [hP]
    exact withDensity_absolutelyContinuous' (Real.measurable_exp.comp
      hψ.continuous.measurable).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun y => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  have h1 := cond_isProbabilityMeasure (measure_cell_ne_zero hQ j k)
  have h2 := cond_isProbabilityMeasure (measure_cell_ne_zero (hQ.trans hQP) j k)
  have hL0 := lipschitz_nonneg hL
  have hw : (0 : ℝ) < (2 ^ j)⁻¹ := by positivity
  constructor
  · rw [tvDist_comm]
    refine norm_integral_sub_le_oscillation hΦ hA (ae_cond_mem hA) (ae_cond_mem hA)
      fun y hy z hz => (hL y z).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hy hz
    exact abs_sub_le_of_dyadicIndex_eq (hy.trans hz.symm)
  · intro x hx
    have h3 := half_tvDist_dyadic_le hQ hψ hP j k
    refine (mul_le_mul_of_nonneg_left (h3.1.trans (h3.2 x hx)) (by positivity)).trans_eq ?_
    ring

 
theorem norm_dyadic_mean_sub_le_integral (hQ : volume ≪ Q₀) (hψ : ContDiff ℝ 1 ψ)
    (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y)))
    (hM : Integrable (unitEnvelope (deriv ψ)) P) (hΦ : StronglyMeasurable Φ)
    (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) (j : ℕ) (k : ℤ) :
    ‖∫ y, Φ y ∂Q₀[|dyadicIndex j ⁻¹' {k}] - ∫ y, Φ y ∂P[|dyadicIndex j ⁻¹' {k}]‖ ≤
      L * ((2 ^ j)⁻¹) ^ 2 * ∫ x, unitEnvelope (deriv ψ) x ∂P[|dyadicIndex j ⁻¹' {k}] := by
  have hA : MeasurableSet (dyadicIndex j ⁻¹' {k}) :=
    measurable_dyadicIndex j (measurableSet_singleton k)
  have hQP : Q₀ ≪ P := by
    rw [hP]
    exact withDensity_absolutelyContinuous' (Real.measurable_exp.comp
      hψ.continuous.measurable).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun y => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  have hPA := measure_cell_ne_zero (hQ.trans hQP) j k
  have h2 := cond_isProbabilityMeasure hPA
  have h3 := norm_dyadic_mean_sub_le hQ hψ hP hΦ hL j k
  have hMi : Integrable (unitEnvelope (deriv ψ)) P[|dyadicIndex j ⁻¹' {k}] :=
    hM.restrict.smul_measure (ENNReal.inv_ne_top.2 hPA)
  set D := ‖∫ y, Φ y ∂Q₀[|dyadicIndex j ⁻¹' {k}] - ∫ y, Φ y ∂P[|dyadicIndex j ⁻¹' {k}]‖ with hD
  have h4 : D = ∫ _, D ∂P[|dyadicIndex j ⁻¹' {k}] := by
    rw [integral_const, probReal_univ, one_smul]
  rw [← integral_const_mul, h4]
  refine integral_mono_ae (integrable_const _) (hMi.const_mul _) ?_
  filter_upwards [ae_cond_mem hA] with x hx
  exact h3.1.trans (h3.2 x hx)

omit [CompleteSpace H] in
 
theorem integral_cellKernel_feature {c : ℝ → ℤ} (hc : ChargesCells P c) (hΦ : Integrable Φ P) :
    ∫ x, ∫ z, Φ z ∂(cellKernel P hc x) ∂P = ∫ x, Φ x ∂P := by
  have h1 := (isReversible_cellKernel hc (Q₀ := P) measurable_one fun _ _ _ => rfl).invariant
  rw [withDensity_one] at h1
  exact invariant_average h1 hΦ



theorem norm_drift_le_of_cells (hQ : volume ≪ Q₀) (hψ : ContDiff ℝ 1 ψ)
    (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y)))
    (hM : Integrable (unitEnvelope (deriv ψ)) P) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) (j : ℕ) :
    ‖∫ x, (∫ z, Φ z ∂(cellKernel Q₀ (chargesCells_dyadicIndex hQ j) x) - Φ x) ∂P‖ ≤
      L * ((2 ^ j)⁻¹) ^ 2 * ∫ x, unitEnvelope (deriv ψ) x ∂P := by
  have hQP : Q₀ ≪ P := by
    rw [hP]
    exact withDensity_absolutelyContinuous' (Real.measurable_exp.comp
      hψ.continuous.measurable).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun y => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  have hcP := chargesCells_dyadicIndex (hQ.trans hQP) j
  have hΦP : Integrable Φ P := Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have hiK {Q : Measure ℝ} [IsProbabilityMeasure Q] (hc : ChargesCells Q (dyadicIndex j)) :
      Integrable (fun x => ∫ z, Φ z ∂(cellKernel Q hc x)) P := by
    refine Integrable.of_bound hΦ.integral_kernel.aestronglyMeasurable B (ae_of_all _ fun x => ?_)
    have h1 := norm_integral_le_of_norm_le_const (μ := cellKernel Q hc x) (f := Φ) (C := B)
      (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h1
  have h1 : ∫ x, (∫ z, Φ z ∂(cellKernel Q₀ (chargesCells_dyadicIndex hQ j) x) - Φ x) ∂P =
      ∫ x, (∫ z, Φ z ∂(cellKernel Q₀ (chargesCells_dyadicIndex hQ j) x) -
        ∫ z, Φ z ∂(cellKernel P hcP x)) ∂P := by
    rw [integral_sub (hiK _) hΦP, integral_sub (hiK _) (hiK hcP),
      integral_cellKernel_feature hcP hΦP]
  rw [h1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hM.const_mul _) (ae_of_all _ fun x => ?_)
  have h2 := norm_dyadic_mean_sub_le hQ hψ hP hΦ hL j (dyadicIndex j x)
  exact h2.1.trans (h2.2 x rfl)

omit [CompleteSpace H] in
 
theorem displacement_dyadicGrid {J : ℕ → ℕ} {a : ℝ} (ha : 0 < a) (hQ : volume ≪ Q₀)
    (hJ : Monotone J) (n : ℕ) (x : Fin n → ℝ) (y : ℝ) :
    ((dyadicGrid hQ hJ).rule ha).displacement Φ n x y =
      ∫ z, Φ z ∂(cellKernel Q₀ (chargesCells_dyadicIndex hQ (J n)) y) - Φ y :=
  rfl



theorem grid_smooth_drift_bound {J : ℕ → ℕ} {a : ℝ} (ha : 0 < a) (hQ : volume ≪ Q₀)
    (hJ : Monotone J) (hψ : ContDiff ℝ 1 ψ)
    (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y)))
    (hM : Integrable (unitEnvelope (deriv ψ)) P) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) (n : ℕ) (x : Fin n → ℝ) :
    ‖nextMean P (((dyadicGrid hQ hJ).rule ha).displacement Φ) n x‖ ≤
        L * cellWidth J n ^ 2 * ∫ y, unitEnvelope (deriv ψ) y ∂P ∧
      nextVariance P (((dyadicGrid hQ hJ).rule ha).displacement Φ) n x ≤
        ∫ y, ‖((dyadicGrid hQ hJ).rule ha).displacement Φ n x y‖ ^ 2 ∂P ∧
      ∫ y, ‖((dyadicGrid hQ hJ).rule ha).displacement Φ n x y‖ ^ 2 ∂P ≤
        L ^ 2 * cellWidth J n ^ 2 := by
  have h1 := (movesAtMost_dyadicGrid (a := a) ha hQ hJ hL).integral_sq_displacement_le (P := P)
    hΦ hB (fun i => mul_nonneg (lipschitz_nonneg hL) (cellWidth_pos J i).le) n x
  rw [mul_pow] at h1
  refine ⟨?_, nextVariance_le_integral_sq (memLp_displacement hΦ hB n x), h1⟩
  rw [nextMean]
  simp only [displacement_dyadicGrid, cellWidth]
  exact norm_drift_le_of_cells hQ hψ hP hM hΦ hB hL (J n)

end Comparison

end CovarianceLoss.Intervention
