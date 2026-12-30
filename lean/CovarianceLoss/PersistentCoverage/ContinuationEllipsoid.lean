import CovarianceLoss.ContinuationLimit.ConditionalLimit
import CovarianceLoss.Interior.BallCoverage
import CovarianceLoss.Interior.KernelGap
import CovarianceLoss.PersistentCoverage.WeightedChiSquare
import CovarianceLoss.PersistentCoverage.Whitening



















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.ContinuationLimit CovarianceLoss.CovarianceOrder CovarianceLoss.Interior
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {a : ℝ} {m : Type*} [Fintype m]

section Terminal



theorem ae_terminalVec [Nonempty E] (R : HarmonicRule E a) (ha : 0 < a) (W : Matrix E m ℝ) (n : ℕ)
    (x : Fin n → E) : ∀ᵐ y ∂(continuation (R.future n) x),
      (∀ i, 0 ≤ terminalVec R n x y i) ∧ ∑ i, terminalVec R n x y i = 1 ∧
        R.terminalFeature (coordFeature W) n x y = tangentCoord W (terminalVec R n x y) := by
  filter_upwards [R.tendsto_terminalFeature ha n x
    (Φ := fun z => EuclideanSpace.single z (1 : ℝ)) StronglyMeasurable.of_discrete
    Integrable.of_finite] with y hy
  have h1 : Tendsto (fun k => massVec (R.future n k (withStart x k y))) atTop
      (𝓝 (terminalVec R n x y)) := by
    refine hy.congr fun k => ?_
    rw [massVec_eq_integral]
  have h2 (i : E) : Tendsto (fun k => massVec (R.future n k (withStart x k y)) i) atTop
      (𝓝 (terminalVec R n x y i)) :=
    ((PiLp.continuous_apply 2 (fun _ : E => ℝ) i).tendsto _).comp h1
  refine ⟨fun i => ge_of_tendsto' (h2 i) fun k => massVec_nonneg _ i, ?_, ?_⟩
  · refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun i _ => h2 i) ?_
    simp only [sum_massVec]
    exact tendsto_const_nhds
  · refine Tendsto.limUnder_eq ?_
    refine (((tangentCoord W).continuous.tendsto _).comp h1).congr fun k => ?_
    rw [Function.comp_apply, integral_coordFeature]

theorem measurable_terminalVec (R : HarmonicRule E a) (n : ℕ) (x : Fin n → E) :
    Measurable (terminalVec R n x) :=
  (R.stronglyMeasurable_terminalFeature StronglyMeasurable.of_discrete n x).measurable

omit [Fintype m] [DecidableEq E] in
theorem sum_stateVec (R : HarmonicRule E a) (n : ℕ) (x : Fin n → E) :
    ∑ i, R.stateVec n x i = 1 :=
  sum_massVec _

end Terminal

section Definition

variable [DecidableEq m]

 
noncomputable def shapeForm (U : Matrix E m ℝ) (G : Matrix m m ℝ) (v : EuclideanSpace ℝ E) : ℝ :=
  (tangentCoord U v).ofLp ⬝ᵥ (G⁻¹ *ᵥ (tangentCoord U v).ofLp)

 
noncomputable def ellipsoidQuantile (R : HarmonicRule E a) (U : Matrix E m ℝ)
    (G : ∀ n, (Fin n → E) → Matrix m m ℝ) (α : ℝ) (n : ℕ) (x : Fin n → E) : ℝ :=
  lawQuantile ((continuation (R.future n) x).map fun y =>
    n * shapeForm U (G n x) (terminalVec R n x y - R.stateVec n x)) (1 - α)



def continuationEllipsoid (R : HarmonicRule E a) (U : Matrix E m ℝ)
    (G : ∀ n, (Fin n → E) → Matrix m m ℝ) (α : ℝ) (n : ℕ) (x : Fin n → E) :
    Set (EuclideanSpace ℝ E) :=
  {q | ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) ∧
    n * shapeForm U (G n x) (q - R.stateVec n x) ≤ ellipsoidQuantile R U G α n x}

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem continuous_shapeForm (U : Matrix E m ℝ) (G : Matrix m m ℝ) :
    Continuous (shapeForm U G) := by
  unfold shapeForm
  simp only [dotProduct, mulVec]
  fun_prop

variable (R : HarmonicRule E a) (U : Matrix E m ℝ) (G : ∀ n, (Fin n → E) → Matrix m m ℝ) {α : ℝ}

theorem measurable_shapeForm_terminalVec (n : ℕ) (x : Fin n → E) :
    Measurable fun y => n * shapeForm U (G n x) (terminalVec R n x y - R.stateVec n x) :=
  ((continuous_shapeForm U (G n x)).measurable.comp
    ((measurable_terminalVec R n x).sub_const _)).const_mul _



theorem content_ellipsoid [Nonempty E] (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    (continuation (R.future n) x).real {y | terminalVec R n x y ∈ continuationEllipsoid R U G α n x} =
      ((continuation (R.future n) x).map fun y =>
        n * shapeForm U (G n x) (terminalVec R n x y - R.stateVec n x)).real
          (Set.Iic (ellipsoidQuantile R U G α n x)) := by
  rw [map_measureReal_apply (measurable_shapeForm_terminalVec R U G n x) measurableSet_Iic]
  refine measureReal_congr ?_
  filter_upwards [ae_terminalVec R ha U n x] with y hy
  exact ⟨fun h => h.2, fun h => ⟨⟨hy.1, hy.2.1⟩, h⟩⟩



theorem one_sub_le_content_ellipsoid [Nonempty E] (ha : 0 < a) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ)
    (x : Fin n → E) : 1 - α ≤ (continuation (R.future n) x).real
      {y | terminalVec R n x y ∈ continuationEllipsoid R U G α n x} := by
  have h1 : IsProbabilityMeasure ((continuation (R.future n) x).map fun y =>
      n * shapeForm U (G n x) (terminalVec R n x y - R.stateVec n x)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_shapeForm_terminalVec R U G n x).aemeasurable).2 inferInstance
  rw [content_ellipsoid R U G ha]
  exact (lawQuantile_le_iff _ (by linarith [hα.2]) (by linarith [hα.1])).1 le_rfl

end Definition

section Whitened

variable [DecidableEq m] (R : HarmonicRule E a) (U : Matrix E m ℝ)
  (G : ∀ n, (Fin n → E) → Matrix m m ℝ) {α : ℝ}

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
 
theorem shapeForm_eq {G : Matrix m m ℝ} (hG : G.PosDef) (n : ℕ) (v : EuclideanSpace ℝ E) :
    n * shapeForm U G v = ‖whitening G (√n • tangentCoord U v)‖ ^ 2 := by
  rw [map_smul, norm_smul, mul_pow, norm_whitening_sq hG, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg n)]
  rfl

 
noncomputable def tangentLaw (n : ℕ) (x : Fin n → E) : Measure (EuclideanSpace ℝ m) :=
  (continuation (R.future n) x).map fun y =>
    √n • tangentCoord U (terminalVec R n x y - R.stateVec n x)

omit [DecidableEq m] in
theorem measurable_scaled_terminalVec (n : ℕ) (x : Fin n → E) :
    Measurable fun y => √n • tangentCoord U (terminalVec R n x y - R.stateVec n x) :=
  ((tangentCoord U).continuous.measurable.comp
    ((measurable_terminalVec R n x).sub_const _)).const_smul (√(n : ℝ))

omit [DecidableEq m] in
instance (n : ℕ) (x : Fin n → E) : IsProbabilityMeasure (tangentLaw R U n x) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_scaled_terminalVec R U n x).aemeasurable).2 inferInstance



theorem normCDF_tangentLaw {n : ℕ} {x : Fin n → E} (hG : (G n x).PosDef) {r : ℝ} (hr : 0 ≤ r) :
    normCDF ((tangentLaw R U n x).map (whitening (G n x))) r =
      ((continuation (R.future n) x).map fun y =>
        n * shapeForm U (G n x) (terminalVec R n x y - R.stateVec n x)).real (Set.Iic (r ^ 2)) := by
  have hW : Measurable (whitening (G n x)) := (whitening (G n x)).continuous.measurable
  have hm := measurable_scaled_terminalVec R U n x
  have hs : MeasurableSet {z : EuclideanSpace ℝ m | ‖z‖ ≤ r} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  rw [map_measureReal_apply (measurable_shapeForm_terminalVec R U G n x) measurableSet_Iic, normCDF,
    tangentLaw, Measure.map_map hW hm, map_measureReal_apply (hW.comp hm) hs]
  congr 1
  ext y
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, shapeForm_eq U hG,
    sq_le_sq₀ (norm_nonneg _) hr]
  rfl



theorem ellipsoidQuantile_eq {n : ℕ} {x : Fin n → E} (hG : (G n x).PosDef)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : ellipsoidQuantile R U G α n x =
      normQuantile ((tangentLaw R U n x).map (whitening (G n x))) α ^ 2 := by
  have h1 : IsProbabilityMeasure ((continuation (R.future n) x).map fun y =>
      n * shapeForm U (G n x) (terminalVec R n x y - R.stateVec n x)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_shapeForm_terminalVec R U G n x).aemeasurable).2 inferInstance
  have h2 : IsProbabilityMeasure ((tangentLaw R U n x).map (whitening (G n x))) :=
    (Measure.isProbabilityMeasure_map_iff (whitening (G n x)).continuous.aemeasurable).2
      inferInstance
  refine lawQuantile_eq_normQuantile_sq (fun r hr => normCDF_tangentLaw R U G hG hr)
    (fun t ht => ?_) hα
  rw [map_measureReal_apply (measurable_shapeForm_terminalVec R U G n x) measurableSet_Iic]
  have h3 : (fun y => n * shapeForm U (G n x) (terminalVec R n x y - R.stateVec n x)) ⁻¹'
      Set.Iic t = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun y hy => ?_
    rw [Set.mem_preimage, Set.mem_Iic, shapeForm_eq U hG] at hy
    exact absurd (hy.trans_lt ht) (not_lt.2 (sq_nonneg _))
  rw [h3, measureReal_empty]

 
theorem mem_ellipsoid_iff {n : ℕ} {x : Fin n → E} (hG : (G n x).PosDef)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {q : EuclideanSpace ℝ E} (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i = 1) : q ∈ continuationEllipsoid R U G α n x ↔
      ‖whitening (G n x) (√n • tangentCoord U (R.stateVec n x - q))‖ ≤
        normQuantile ((tangentLaw R U n x).map (whitening (G n x))) α := by
  have h1 : ‖whitening (G n x) (√n • tangentCoord U (R.stateVec n x - q))‖ =
      ‖whitening (G n x) (√n • tangentCoord U (q - R.stateVec n x))‖ := by
    rw [← neg_sub q, map_neg, smul_neg, map_neg, norm_neg]
  rw [continuationEllipsoid, Set.mem_ofPred_eq, shapeForm_eq U hG, ellipsoidQuantile_eq R U G hG hα,
    h1, sq_le_sq₀ (norm_nonneg _) (normQuantile_nonneg _ _)]
  exact ⟨fun h => h.2, fun h => ⟨⟨hq0, hq1⟩, h⟩⟩

 
theorem content_ellipsoid_eq [Nonempty E] (ha : 0 < a) {n : ℕ} {x : Fin n → E}
    (hG : (G n x).PosDef) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (continuation (R.future n) x).real {y | terminalVec R n x y ∈ continuationEllipsoid R U G α n x} =
      normCDF ((tangentLaw R U n x).map (whitening (G n x)))
        (normQuantile ((tangentLaw R U n x).map (whitening (G n x))) α) := by
  rw [content_ellipsoid R U G ha, normCDF_tangentLaw R U G hG (normQuantile_nonneg _ _),
    ellipsoidQuantile_eq R U G hG hα]

end Whitened

section Ball

variable [DecidableEq m] {U : Matrix E m ℝ}

omit [DecidableEq m] in


theorem credibleRadius_coordinate [Nonempty E] (R : HarmonicRule E a) (ha : 0 < a)
    (hP : U * Uᵀ = simplexProjector E) (α : ℝ) (n : ℕ) (x : Fin n → E) :
    R.credibleRadius (coordinate E) α n x = R.credibleRadius (coordFeature U) α n x := by
  rw [credibleRadius, credibleRadius]
  congr 1
  ext u
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  have h1 : (continuation (R.future n) x).real
      {y | ‖R.terminalFeature (coordinate E) n x y - ∫ z, coordinate E z ∂R.opinion n x‖ ≤ u} =
      (continuation (R.future n) x).real
      {y | ‖R.terminalFeature (coordFeature U) n x y - ∫ z, coordFeature U z ∂R.opinion n x‖ ≤ u} := by
    refine measureReal_congr ?_
    filter_upwards [ae_terminalVec R ha U n x] with y hy
    have h2 : ‖R.terminalFeature (coordFeature U) n x y -
        ∫ z, coordFeature U z ∂R.opinion n x‖ =
        ‖R.terminalFeature (coordinate E) n x y - ∫ z, coordinate E z ∂R.opinion n x‖ := by
      rw [hy.2.2, integral_coordFeature, ← map_sub, integral_coordinate]
      refine norm_tangentCoord hP ?_
      simp only [PiLp.sub_apply, Finset.sum_sub_distrib]
      rw [hy.2.1, sum_massVec, sub_self]
    rw [h2]
  rw [h1]

end Ball

end CovarianceLoss.PersistentCoverage
