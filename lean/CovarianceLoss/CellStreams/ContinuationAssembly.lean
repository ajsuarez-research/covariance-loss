import CovarianceLoss.CellStreams.ContinuationSplit
import CovarianceLoss.CellStreams.ProductSlutsky
import CovarianceLoss.CellStreams.SamplingLimit
import CovarianceLoss.CellStreams.WeightLimit




















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit CovarianceLoss.HilbertCoupling
  CovarianceLoss.Intervention CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.Dirichlet (gammaNormalizedLaw)
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

section Mass

variable {E : Type u} [MeasurableSpace E] {J : Type v} [DecidableEq J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {cell : E → J} {a c : ℝ} {R : HarmonicRule E a}
  (h : SmoothsWithinCells R cell c) (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
  (ha : 0 < a) (x : ℕ → E)
include h hcell hc0 hc1 ha

 
theorem currentMass_prefix (n : ℕ) (j : J) : currentMass R cell (samplePrefix n x) j =
    cellMass R cell j + visits (fun i => cell (x i)) j n := by
  have h1 := h.measureReal_opinion_prefix hcell hc0 hc1 ha x j n
  rw [currentMass, h1, cellMass, ← sum_indicator_labels, Subsingleton.elim (samplePrefix 0 x)
    (Fin.elim0 : Fin 0 → E)]
  rfl

end Mass

section Path

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {J : Type v}
  [Fintype J] [DecidableEq J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {cell : E → J} {a c : ℝ} {R : HarmonicRule E a} (h : SmoothsWithinCells R cell c)
  (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}
  (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)

omit [Fintype J] [DecidableEq J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] in
include hΦ hB in
 
theorem ae_tendsto_processTerminal_cell {n : ℕ} (x : Fin n → E) (j : J) :
    ∀ᵐ y ∂processLaw (currentMass_pos h ha x j) hc0 hc1 (currentLaw h x j),
      Tendsto (fun m => ∫ z, Φ z ∂localState (currentMass R cell x j) c (currentLaw h x j) y m)
        atTop (𝓝 (processTerminal h hc0 hc1 ha x Φ j y)) := by
  have hb := currentMass_pos h ha x j
  have h1 := (processRule hb hc0 hc1 (currentLaw h x j)).tendsto_terminalFeature hb 0 Fin.elim0 hΦ
    (integrable_of_norm_le hΦ hB _)
  rw [← workingLaw_eq_continuation] at h1
  filter_upwards [h1] with y hy
  refine hy.congr fun m => ?_
  rw [future_elim0, processRule_opinion]

variable {P : Measure E} [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) (x : ℕ → E)
  (hm : ∀ j, Tendsto (fun n : ℕ => (visits (fun i => cell (x i)) j n : ℝ) / n) atTop
    (𝓝 (P.real (cell ⁻¹' {j}))))

omit [StandardBorelSpace E] [Nonempty E] [Fintype J] [Nonempty J] [MeasurableSpace J]
  [MeasurableSingletonClass J] in
include hP hm in
 
theorem tendsto_visits_path (j : J) : Tendsto (visits (fun i => cell (x i)) j) atTop atTop :=
  tendsto_visits (measureReal_cell_pos (hP j)) (hm j)

omit [StandardBorelSpace E] [Nonempty E] [Fintype J] [Nonempty J] [IsProbabilityMeasure P] in
include h hcell hc0 hc1 ha hm in
 
theorem tendsto_currentMass_div (j : J) :
    Tendsto (fun n : ℕ => currentMass R cell (samplePrefix n x) j / (a + n)) atTop
      (𝓝 (P.real (cell ⁻¹' {j}))) := by
  have h1 : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h2 := ((h1.const_div_atTop (cellMass R cell j)).add
    ((hm j).mul ((tendsto_div_add_self a).comp tendsto_natCast_atTop_atTop)))
  rw [zero_add, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h3 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : 0 < a + n := by positivity
  rw [currentMass_prefix h hcell hc0 hc1 ha]
  simp only [Function.comp_apply]
  field_simp

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
include hP hm h hcell hc0 hc1 ha hΦ hB in


theorem tendsto_charFun_between
    (hS : ∀ j, Tendsto (fun n => ∫ z, Φ z ∂(currentLaw h (samplePrefix n x) j : Measure E)) atTop
      (𝓝 (∫ z, Φ z ∂P[|cell ⁻¹' {j}]))) (u : H) :
    Tendsto (fun n : ℕ => charFun ((urnLaw (R := R) hcell ha (samplePrefix n x)).map fun l =>
      ∑ j, (√(n : ℝ) * (limitWeight (R := R) hcell ha (samplePrefix n x) l j -
        (R.opinion n (samplePrefix n x)).real (cell ⁻¹' {j}))) •
          ∫ z, Φ z ∂(currentLaw h (samplePrefix n x) j : Measure E)) u) atTop
      (𝓝 (Complex.exp (-(⟪betweenCovariance cell P Φ u, u⟫ / 2 : ℝ)))) := by
  have hs : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hs0 (n : ℕ) : 0 < a + (n : ℝ) := by positivity
  have h1 := tendsto_integral_cexp_weights
    (α := fun n j => currentMass R cell (samplePrefix n x) j)
    (β := fun n j => ⟪∫ z, Φ z ∂(currentLaw h (samplePrefix n x) j : Measure E), u⟫)
    (s := fun n => a + n) (ρ := fun n => √(n : ℝ)) (p := fun j => P.real (cell ⁻¹' {j}))
    (β₀ := fun j => ⟪∫ z, Φ z ∂P[|cell ⁻¹' {j}], u⟫)
    (fun n j => (currentMass_pos h ha (samplePrefix n x) j).le)
    (fun n => sum_currentMass hcell (samplePrefix n x)) hs0 hs
    (((tendsto_div_add_self a).comp tendsto_natCast_atTop_atTop).congr fun n => by
      simp only [Function.comp_apply, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)])
    (tendsto_currentMass_div h hcell hc0 hc1 ha x hm)
    (fun j => (hS j).inner tendsto_const_nhds)
  have h2 : ∑ j, P.real (cell ⁻¹' {j}) * (⟪∫ z, Φ z ∂P[|cell ⁻¹' {j}], u⟫ -
      ∑ i, P.real (cell ⁻¹' {i}) * ⟪∫ z, Φ z ∂P[|cell ⁻¹' {i}], u⟫) ^ 2 =
        ⟪betweenCovariance cell P Φ u, u⟫ := by
    have h3 : ⟪∫ z, Φ z ∂P, u⟫ =
        ∑ i, P.real (cell ⁻¹' {i}) * ⟪∫ z, Φ z ∂P[|cell ⁻¹' {i}], u⟫ := by
      rw [integral_eq_sum_smul_cond hcell P hP (integrable_of_norm_le hΦ hB P), sum_inner]
      exact Finset.sum_congr rfl fun j _ => real_inner_smul_left _ _ _
    rw [inner_betweenCovariance, ← h3]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sub_left, sq]
  rw [h2] at h1
  refine h1.congr fun n => ?_
  have hW := measurable_limitWeight (R := R) hcell ha (samplePrefix n x)
  have hW' (j : J) : Measurable fun l => limitWeight (R := R) hcell ha (samplePrefix n x) l j :=
    (measurable_pi_apply j).comp hW
  rw [← map_limitWeight hcell ha, integral_map hW.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop)), charFun_apply,
    integral_map (Finset.measurable_fun_sum _ fun j _ =>
      (((hW' j).sub_const _).const_mul _).smul_const _).aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun l => ?_)
  beta_reduce
  congr 3
  rw [sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, currentMass, mul_div_cancel_left₀ _ (hs0 n).ne']
  ring

omit [StandardBorelSpace E] [Nonempty E] in
include hP hm h hc0 hc1 in
 
theorem tendsto_integral_abs_factor_sub (j : J) :
    Tendsto (fun n : ℕ => ∫ l, |√((n : ℝ) / visits (fun i => cell (x i)) j n) *
      limitWeight (R := R) hcell ha (samplePrefix n x) l j - √(P.real (cell ⁻¹' {j}))|
        ∂urnLaw (R := R) hcell ha (samplePrefix n x)) atTop (𝓝 0) := by
  have hp : 0 < P.real (cell ⁻¹' {j}) := measureReal_cell_pos (hP j)
  have hs : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hs0 (n : ℕ) : 0 < a + (n : ℝ) := by positivity
  have h1 : Tendsto (fun n : ℕ => √((n : ℝ) / visits (fun i => cell (x i)) j n)) atTop
      (𝓝 √(P.real (cell ⁻¹' {j}))⁻¹) := by
    refine ((Real.continuous_sqrt.tendsto _).comp ((hm j).inv₀ hp.ne')).congr fun n => ?_
    simp only [Function.comp_apply, inv_div]
  have h2 : Tendsto (fun n : ℕ => √((n : ℝ) / visits (fun i => cell (x i)) j n) *
      (currentMass R cell (samplePrefix n x) j / (a + n))) atTop
        (𝓝 √(P.real (cell ⁻¹' {j}))) := by
    have h3 := h1.mul (tendsto_currentMass_div h hcell hc0 hc1 ha x hm j)
    have h4 : √(P.real (cell ⁻¹' {j}))⁻¹ * P.real (cell ⁻¹' {j}) = √(P.real (cell ⁻¹' {j})) := by
      rw [Real.sqrt_inv, inv_mul_eq_div, Real.div_sqrt]
    rwa [h4] at h3
  have h5 : ∀ᶠ n : ℕ in atTop, |√((n : ℝ) / visits (fun i => cell (x i)) j n)| ≤
      √(P.real (cell ⁻¹' {j}))⁻¹ + 1 := by
    filter_upwards [h1.eventually (ge_mem_nhds (lt_add_one _))] with n hn
    rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h6 := tendsto_integral_abs_weight_sub
    (α := fun n j => currentMass R cell (samplePrefix n x) j) (s := fun n => a + n)
    (fun n j => (currentMass_pos h ha (samplePrefix n x) j).le)
    (fun n => sum_currentMass hcell (samplePrefix n x)) hs0 hs h5 j h2
  refine h6.congr fun n => ?_
  rw [← map_limitWeight hcell ha, integral_map
    (measurable_limitWeight (R := R) hcell ha (samplePrefix n x)).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]

include hΦ hB in



theorem scaledFeatureLaw_eq_map_factored {n : ℕ} (x : Fin n → E) {m : J → ℕ}
    (hm : ∀ j, 0 < m j) : (R.scaledFeatureLaw Φ n x : Measure H) =
      ((urnLaw (R := R) hcell ha x).prod (processesLaw h hc0 hc1 ha x)).map fun q =>
        ∑ j, (√(n : ℝ) * (limitWeight (R := R) hcell ha x q.1 j -
            (R.opinion n x).real (cell ⁻¹' {j}))) • ∫ z, Φ z ∂(currentLaw h x j : Measure E) +
          ∑ j, (√((n : ℝ) / m j) * limitWeight (R := R) hcell ha x q.1 j) •
            (√(m j : ℝ) • (processTerminal h hc0 hc1 ha x Φ j (q.2 j) -
              ∫ z, Φ z ∂(currentLaw h x j : Measure E))) := by
  rw [scaledFeatureLaw_eq_map h hcell hc0 hc1 ha x hΦ hB]
  congr 1
  funext q
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (0 : ℝ) < m j := by exact_mod_cast hm j
  rw [smul_smul, mul_right_comm, ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ h1.ne']

omit [StandardBorelSpace E] [Nonempty E] [Nonempty J] [MeasurableSingletonClass J]
  [MeasurableSpace J] [DecidableEq J] [IsProbabilityMeasure P] [CompleteSpace H]
  [SecondCountableTopology H] in
 
theorem exp_mul_prod_exp_eq (cell : E → J) (P : Measure E) (Φ : E → H) (c : ℝ) (u : H)
    [CompleteSpace H] :
    Complex.exp (-(⟪betweenCovariance cell P Φ u, u⟫ / 2 : ℝ)) *
        ∏ j, Complex.exp (-(⟪(c ^ 2 • featureCovariance P[|cell ⁻¹' {j}] Φ)
          (√(P.real (cell ⁻¹' {j})) • u), √(P.real (cell ⁻¹' {j})) • u⟫ / 2 : ℝ)) =
      Complex.exp (-(⟪(betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ) u, u⟫ /
        2 : ℝ)) := by
  have h1 (j : J) : ⟪(c ^ 2 • featureCovariance P[|cell ⁻¹' {j}] Φ)
      (√(P.real (cell ⁻¹' {j})) • u), √(P.real (cell ⁻¹' {j})) • u⟫ =
        c ^ 2 * (P.real (cell ⁻¹' {j}) * ⟪featureCovariance P[|cell ⁻¹' {j}] Φ u, u⟫) := by
    have h2 : √(P.real (cell ⁻¹' {j})) * √(P.real (cell ⁻¹' {j})) = P.real (cell ⁻¹' {j}) :=
      Real.mul_self_sqrt measureReal_nonneg
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, smul_apply, real_inner_smul_left,
      ← mul_assoc, h2]
    ring
  simp only [h1]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  simp only [add_apply, inner_add_left, smul_apply, real_inner_smul_left, inner_withinCovariance,
    Finset.mul_sum]
  push_cast
  rw [Finset.sum_neg_distrib, add_div, Finset.sum_div]
  ring

variable (hS : ∀ j, Tendsto (fun n => ∫ z, Φ z ∂(currentLaw h (samplePrefix n x) j : Measure E))
    atTop (𝓝 (∫ z, Φ z ∂P[|cell ⁻¹' {j}])))
  (hC : ∀ j, Tendsto (fun n => traceNorm (featureCovariance
    (currentLaw h (samplePrefix n x) j : Measure E) Φ - featureCovariance P[|cell ⁻¹' {j}] Φ)) atTop
      (𝓝 0))

include hP hm h hcell hc0 hc1 ha hΦ hB hS hC in



theorem tendsto_charFun_continuation (u : H) :
    Tendsto (fun n : ℕ => charFun (R.scaledFeatureLaw Φ n (samplePrefix n x) : Measure H) u) atTop
      (𝓝 (Complex.exp (-(⟪(betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ) u, u⟫ /
        2 : ℝ)))) := by
  have hPj (j : J) : IsProbabilityMeasure P[|cell ⁻¹' {j}] := cond_isProbabilityMeasure (hP j)
  have hvis := tendsto_visits_path hP x hm
  have hα (j : J) : 0 ≤ cellMass R cell j := (cellMass_pos h ha j).le
  have hb (j : J) (n : ℕ) := currentMass_pos h ha (samplePrefix n x) j
  have hbm (j : J) (n : ℕ) := currentMass_prefix h hcell hc0 hc1 ha x n j
  have hT (j : J) (n : ℕ) :=
    ae_tendsto_processTerminal_cell h hc0 hc1 ha hΦ hB (samplePrefix n x) j
  have hTm (j : J) (n : ℕ) :=
    stronglyMeasurable_processTerminal h hc0 hc1 ha (samplePrefix n x) hΦ j
  have h1 (j : J) := tendsto_charFun_process hΦ hB (hα j) hc0 hc1 (hvis j) (hb j) (hbm j)
    (fun n => currentLaw h (samplePrefix n x) j) (hS j) (hC j) (hTm j) (hT j)
      (√(P.real (cell ⁻¹' {j})) • u)
  have h2 (j : J) (n : ℕ) := integral_norm_sq_clm_process_le hΦ hB (hα j) hc0 hc1 (hb j) (hbm j)
    (fun n => currentLaw h (samplePrefix n x) j) (hT j) (ContinuousLinearMap.id ℝ H) n
  have hW (n : ℕ) (j : J) : Measurable fun l =>
      limitWeight (R := R) hcell ha (samplePrefix n x) l j :=
    (measurable_pi_apply j).comp (measurable_limitWeight (R := R) hcell ha (samplePrefix n x))
  have hWi (n : ℕ) (j : J) : Integrable (fun l =>
      limitWeight (R := R) hcell ha (samplePrefix n x) l j)
        (urnLaw (R := R) hcell ha (samplePrefix n x)) := by
    have hs : 0 < ∑ i, currentMass R cell (samplePrefix n x) i := by
      rw [sum_currentMass hcell]
      positivity
    have := isProbabilityMeasure_gammaNormalizedLaw fun i =>
      (currentMass_pos h ha (samplePrefix n x) i).le
    have h3 := ((integral_sq_weight_sub (fun i => (currentMass_pos h ha (samplePrefix n x) i).le) hs
      j).1.integrable one_le_two).add (integrable_const
        (currentMass R cell (samplePrefix n x) j / ∑ i, currentMass R cell (samplePrefix n x) i))
    simp only [Pi.add_def, sub_add_cancel] at h3
    rw [← map_limitWeight hcell ha] at h3
    exact h3.comp_measurable (measurable_limitWeight (R := R) hcell ha (samplePrefix n x))
  have h4 := tendsto_charFun_slutsky (μ := fun n => urnLaw (R := R) hcell ha (samplePrefix n x))
    (ν := fun n j => processLaw (hb j n) hc0 hc1 (currentLaw h (samplePrefix n x) j))
    (D := fun n l => ∑ j, (√(n : ℝ) * (limitWeight (R := R) hcell ha (samplePrefix n x) l j -
      (R.opinion n (samplePrefix n x)).real (cell ⁻¹' {j}))) •
        ∫ z, Φ z ∂(currentLaw h (samplePrefix n x) j : Measure E))
    (V := fun n j l => √((n : ℝ) / visits (fun i => cell (x i)) j n) *
      limitWeight (R := R) hcell ha (samplePrefix n x) l j)
    (Z := fun n j y => √(visits (fun i => cell (x i)) j n : ℝ) •
      (processTerminal h hc0 hc1 ha (samplePrefix n x) Φ j y -
        ∫ z, Φ z ∂(currentLaw h (samplePrefix n x) j : Measure E)))
    (fun n => Finset.measurable_fun_sum _ fun j _ =>
      (((hW n j).sub_const _).const_mul _).smul_const _)
    (fun n j => (hW n j).const_mul _)
    (fun n j => (((hTm j n).sub stronglyMeasurable_const).const_smul _).measurable)
    (v := fun j => √(P.real (cell ⁻¹' {j})))
    (fun n j => ((hWi n j).const_mul _).sub (integrable_const _))
    (fun n j => (h2 j n).1.integrable one_le_two)
    (tendsto_integral_abs_factor_sub h hcell hc0 hc1 ha hP x hm)
    (C := √(c ^ 2 * B ^ 2)) (fun n j => by
      have h5 := CovarianceLoss.GaussianInterval.integral_abs_le_sqrt (h2 j n).1.norm
        ((h2 j n).2.trans (mul_le_mul_of_nonneg_left (featureVariance_le hB _) (sq_nonneg c)))
      simp only [abs_norm] at h5
      exact h5)
    (tendsto_charFun_between h hcell hc0 hc1 ha hΦ hB hP x hm hS u) h1
  rw [exp_mul_prod_exp_eq] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_all.2 fun j => (hvis j).eventually_gt_atTop 0] with n hn
  rw [scaledFeatureLaw_eq_map_factored h hcell hc0 hc1 ha hΦ hB (samplePrefix n x) hn]
  rfl

omit [StandardBorelSpace E] [Nonempty E] [Nonempty J] in
include hP hm h hcell hc0 hc1 ha hΦ hB hS hC in


theorem tendsto_traceNorm_opinion_of_cells :
    Tendsto (fun n => traceNorm (featureCovariance (R.opinion n (samplePrefix n x)) Φ -
      featureCovariance P Φ)) atTop (𝓝 0) := by
  have hPj (j : J) : IsProbabilityMeasure P[|cell ⁻¹' {j}] := cond_isProbabilityMeasure (hP j)
  obtain ⟨U, -, hfin, hU⟩ := exists_projections H
  refine tendsto_traceNorm_of_coordinates hΦ hB U hU fun g hg => ?_
  obtain ⟨hgm, C, hgC⟩ := of_mem_coordinateTests hΦ hB hg
  have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable g q :=
    Integrable.of_bound hgm.aestronglyMeasurable C (ae_of_all _ hgC)
  rw [integral_eq_sum_smul_cond hcell P hP (hi P)]
  refine (tendsto_finsetSum _ fun j _ => (tendsto_currentMass_div h hcell hc0 hc1 ha x hm j).smul
    (tendsto_integral_coordinateTests hΦ hB (hS j) (hC j) U hg)).congr fun n => ?_
  have hn : 0 < a + (n : ℝ) := by positivity
  rw [integral_eq_sum_smul_cond hcell _ (h.cell_pos n _) (hi _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [currentMass, mul_div_cancel_left₀ _ hn.ne']
  rfl

include hP hm h hcell hc0 hc1 ha hΦ hB hS hC in





theorem exists_continuation_limit_of_path :
    ∃ N : ProbabilityMeasure H, IsGaussian (N : Measure H) ∧ (∫ z, z ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id =
        betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ ∧
      Tendsto (fun n => R.scaledFeatureLaw Φ n (samplePrefix n x)) atTop (𝓝 N) ∧
      Tendsto (fun n => wassersteinTwo (R.scaledFeatureLaw Φ n (samplePrefix n x) : Measure H)
        (N : Measure H)) atTop (𝓝 0) := by
  have hi (q : Measure E) [IsProbabilityMeasure q] : MemLp Φ 2 q := memLp_two_of_norm_le hΦ hB q
  have h4 (n : ℕ) := (R.scaledFeature_fourth ha n (samplePrefix n x) hΦ hB).1
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℝ H
  have hw : Countable w := countable_orthonormal e.orthonormal
  have ht : IsTightMeasureSet
      (Set.range fun n => (R.scaledFeatureLaw Φ n (samplePrefix n x) : Measure H)) := by
    refine tight_of_projection_tails e.orthonormal (fun n => memLp_two_of_fourth (h4 n))
      ⟨B ^ 2, Eventually.of_forall fun n => (integral_norm_sq_scaledFeatureLaw_le R ha hΦ _ _
        (hi _)).trans (HarmonicRule.featureVariance_le_sq hB)⟩ fun t ht => ?_
    obtain ⟨s, hs⟩ := exists_residual_le_of_traceNorm hΦ hB
      (tendsto_traceNorm_opinion_of_cells h hcell hc0 hc1 ha hΦ hB hP x hm hS hC) e ht
    refine ⟨s, hs.mono fun n hn => le_trans (le_of_eq ?_)
      ((integral_norm_sq_scaledFeatureLaw_le R ha
        ((residualMap e s).continuous.comp_stronglyMeasurable hΦ) n (samplePrefix n x)
          ((residualMap e s).comp_memLp' (hi _))).trans hn)⟩
    rw [scaledFeatureLaw_clm R ha hΦ hB, integral_map (residualMap e s).continuous.aemeasurable
      (by fun_prop)]
    simp only [residualMap_apply]
  obtain ⟨N, h5, h6, h7, h8⟩ := exists_gaussian_limit_of_charFun
    ((isPositive_betweenCovariance cell P Φ).add
      ((isPositive_withinCovariance cell P Φ).smul_of_nonneg (sq_nonneg c))) ht
    (tendsto_charFun_continuation h hcell hc0 hc1 ha hΦ hB hP x hm hS hC)
  exact ⟨N, h5, h6, h7, h8, tendsto_wassersteinTwo_of_fourth h8 h4⟩

end Path

end CovarianceLoss.CellStreams
