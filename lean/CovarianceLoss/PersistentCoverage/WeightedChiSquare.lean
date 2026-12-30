import CovarianceLoss.PersistentCoverage.GaussianComparison












namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Matrix
open CovarianceLoss.GaussianInterval CovarianceLoss.Interior
open scoped Topology RealInnerProductSpace MatrixOrder

section Quantile

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] {L : Measure H}
  {α : ℝ}

omit [BorelSpace H] in
theorem normQuantile_nonneg (L : Measure H) (α : ℝ) : 0 ≤ normQuantile L α :=
  Real.sInf_nonneg fun _ h => h.1



theorem lawQuantile_eq_normQuantile_sq [IsProbabilityMeasure L] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h : ∀ r, 0 ≤ r → normCDF L r = ν.real (Set.Iic (r ^ 2)))
    (h0 : ∀ t < 0, ν.real (Set.Iic t) = 0) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    lawQuantile ν (1 - α) = normQuantile L α ^ 2 := by
  refine eq_of_forall_ge_iff fun t => ?_
  rw [lawQuantile_le_iff _ (by linarith [hα.2]) (by linarith [hα.1])]
  rcases lt_or_ge t 0 with ht | ht
  · rw [h0 t ht]
    exact ⟨fun h1 => absurd h1 (by linarith [hα.2]), fun h1 =>
      absurd (h1.trans_lt ht) (not_lt.2 (sq_nonneg _))⟩
  · conv_lhs => rw [← Real.sq_sqrt ht, ← h _ (Real.sqrt_nonneg t)]
    rw [← normQuantile_le_iff hα, Real.le_sqrt (normQuantile_nonneg L α)]
    exact ht

end Quantile

variable {m : Type*} [Fintype m]

 
noncomputable def weightedChiSq (w : m → ℝ) : Measure ℝ :=
  (Measure.pi fun _ : m => gaussianReal 0 1).map fun z => ∑ j, w j * z j ^ 2

theorem measurable_weightedSum (w : m → ℝ) : Measurable fun z : m → ℝ => ∑ j, w j * z j ^ 2 := by
  refine Finset.measurable_sum _ fun j _ => ?_
  have h : Measurable fun z : m → ℝ => z j ^ 2 := (measurable_pi_apply j).pow_const 2
  exact h.const_mul (w j)

instance (w : m → ℝ) : IsProbabilityMeasure (weightedChiSq w) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_weightedSum w).aemeasurable).2 inferInstance

theorem weightedChiSq_real_Iic (w : m → ℝ) (c : ℝ) : (weightedChiSq w).real (Set.Iic c) =
    (Measure.pi fun _ : m => gaussianReal 0 1).real {z | ∑ j, w j * z j ^ 2 ≤ c} := by
  rw [weightedChiSq, map_measureReal_apply (measurable_weightedSum w) measurableSet_Iic]
  rfl

theorem weightedChiSq_real_Iic_of_neg {w : m → ℝ} (hw : ∀ j, 0 ≤ w j) {c : ℝ} (hc : c < 0) :
    (weightedChiSq w).real (Set.Iic c) = 0 := by
  rw [weightedChiSq_real_Iic]
  have h : {z : m → ℝ | ∑ j, w j * z j ^ 2 ≤ c} = ∅ :=
    Set.eq_empty_of_forall_notMem fun z hz => not_lt.2
      (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg (z j))) (lt_of_le_of_lt hz hc)
  rw [h, measureReal_empty]

variable [DecidableEq m] {S G V : Matrix m m ℝ} {α : ℝ}

 
theorem normCDF_eq_weightedChiSq (hS : S.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    normCDF (multivariateGaussian 0 S) r =
      (weightedChiSq hS.isHermitian.eigenvalues).real (Set.Iic (r ^ 2)) := by
  rw [normCDF_eq_weighted hS hr, weightedChiSq_real_Iic]

 
theorem normCDF_one_eq_chiSq {r : ℝ} (hr : 0 ≤ r) :
    normCDF (multivariateGaussian 0 (1 : Matrix m m ℝ)) r =
      (weightedChiSq fun _ : m => 1).real (Set.Iic (r ^ 2)) := by
  have hm : MeasurableSet {x : EuclideanSpace ℝ m | ‖x‖ ≤ r} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  rw [weightedChiSq_real_Iic, multivariateGaussian_zero_one, normCDF, ← map_pi_eq_stdGaussian,
    map_measureReal_apply (by fun_prop) hm]
  congr 1
  ext z
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sq_le_sq₀ (norm_nonneg _) hr,
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, one_mul]



theorem lawQuantile_weightedChiSq (hS : S.PosSemidef) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    lawQuantile (weightedChiSq hS.isHermitian.eigenvalues) (1 - α) =
      normQuantile (multivariateGaussian 0 S) α ^ 2 :=
  lawQuantile_eq_normQuantile_sq (fun _ hr => normCDF_eq_weightedChiSq hS hr)
    (fun _ ht => weightedChiSq_real_Iic_of_neg (fun j => hS.eigenvalues_nonneg j) ht) hα



theorem lawQuantile_chiSq (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    lawQuantile (weightedChiSq fun _ : m => 1) (1 - α) =
      normQuantile (multivariateGaussian 0 (1 : Matrix m m ℝ)) α ^ 2 :=
  lawQuantile_eq_normQuantile_sq (fun _ hr => normCDF_one_eq_chiSq hr)
    (fun _ ht => weightedChiSq_real_Iic_of_neg (fun _ => zero_le_one) ht) hα




theorem normCDF_normQuantile_le [Nonempty m] (hG : G.PosDef) (h : (V - G).PosSemidef)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    normCDF (multivariateGaussian 0 V) (normQuantile (multivariateGaussian 0 G) α) ≤ 1 - α ∧
      (normCDF (multivariateGaussian 0 V) (normQuantile (multivariateGaussian 0 G) α) < 1 - α ↔
        V ≠ G) := by
  have h0 := multivariateGaussian_ne_dirac_of_posDef hG
  have h1 := normCDF_normQuantile (γ := multivariateGaussian 0 G) integral_id_multivariateGaussian
    h0 hα
  have h2 := normQuantile_pos (γ := multivariateGaussian 0 G) integral_id_multivariateGaussian h0 hα
  refine ⟨(normCDF_le_of_le hG.posSemidef h _).trans h1.le, fun h3 h4 => ?_, fun h3 => ?_⟩
  · rw [h4, h1] at h3
    exact lt_irrefl _ h3
  · exact (normCDF_lt_of_ne hG.posSemidef h h3 h2).trans_eq h1



theorem normCDF_normQuantile_eq_weightedChiSq (hG : G.PosDef) (hV : V.PosSemidef)
    (hGh : G.IsHermitian) (hVh : V.IsHermitian) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    normCDF (multivariateGaussian 0 V) (normQuantile (multivariateGaussian 0 G) α) =
      (weightedChiSq hVh.eigenvalues).real
        (Set.Iic (lawQuantile (weightedChiSq hGh.eigenvalues) (1 - α))) := by
  rw [lawQuantile_weightedChiSq hG.posSemidef hα,
    normCDF_eq_weightedChiSq hV (normQuantile_nonneg _ _)]




theorem weightedChiSq_le [Nonempty m] (hG : G.PosDef) (h : (V - G).PosSemidef)
    (hGh : G.IsHermitian) (hVh : V.IsHermitian) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (weightedChiSq hVh.eigenvalues).real
        (Set.Iic (lawQuantile (weightedChiSq hGh.eigenvalues) (1 - α))) ≤ 1 - α ∧
      ((weightedChiSq hVh.eigenvalues).real
        (Set.Iic (lawQuantile (weightedChiSq hGh.eigenvalues) (1 - α))) < 1 - α ↔ V ≠ G) := by
  have hV : V.PosSemidef := by
    have h1 := h.add hG.posSemidef
    rwa [sub_add_cancel] at h1
  rw [← normCDF_normQuantile_eq_weightedChiSq hG hV hGh hVh hα]
  exact normCDF_normQuantile_le hG h hα




theorem weightedChiSq_le_of_one [Nonempty m] {N : Matrix m m ℝ} (h : (N - 1).PosSemidef)
    (hN : N.IsHermitian) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (weightedChiSq hN.eigenvalues).real
        (Set.Iic (lawQuantile (weightedChiSq fun _ : m => 1) (1 - α))) ≤ 1 - α ∧
      ((weightedChiSq hN.eigenvalues).real
        (Set.Iic (lawQuantile (weightedChiSq fun _ : m => 1) (1 - α))) < 1 - α ↔ N ≠ 1) := by
  have hNp : N.PosSemidef := by
    have h1 := h.add (PosDef.one (n := m) (R := ℝ)).posSemidef
    rwa [sub_add_cancel] at h1
  rw [lawQuantile_chiSq hα, ← normCDF_eq_weightedChiSq hNp (normQuantile_nonneg _ _)]
  exact normCDF_normQuantile_le PosDef.one h hα

end CovarianceLoss.PersistentCoverage
