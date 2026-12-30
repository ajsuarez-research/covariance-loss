import CovarianceLoss.PersistentCoverage.AlmostSureRadius
import CovarianceLoss.PersistentCoverage.EigenvalueOrder
import CovarianceLoss.PersistentCoverage.UniformDistribution






















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix ContinuousLinearMap
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit CovarianceLoss.Interior
open CovarianceLoss.ExternalLimit
open scoped Topology ENNReal NNReal RealInnerProductSpace InnerProduct Ring

universe u

section Quantile

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Measure Ω} {L : ℕ → Ω → Measure ℝ}
  [∀ n ω, IsProbabilityMeasure (L n ω)] {ν : Measure ℝ} [IsProbabilityMeasure ν] {u c : ℝ}

omit [IsProbabilityMeasure ν] in


theorem tendstoInMeasure_lawQuantile (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ ε > 0, ν.real (Set.Iic (c - ε)) < u ∧ u < ν.real (Set.Iic (c + ε)))
    (h : ∀ t, TendstoInMeasure S (fun n ω => (L n ω).real (Set.Iic t)) atTop
      fun _ => ν.real (Set.Iic t)) :
    TendstoInMeasure S (fun n ω => lawQuantile (L n ω) u) atTop fun _ => c := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  obtain ⟨h1, h2⟩ := hc (ε / 2) (half_pos hε)
  have h3 := (tendstoInMeasure_iff_norm.1 (h (c - ε / 2)) _ (sub_pos.2 h1)).add
    (tendstoInMeasure_iff_norm.1 (h (c + ε / 2)) _ (sub_pos.2 h2))
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hcon hω
  obtain ⟨h4, h5⟩ := hcon
  rw [abs_lt] at h4 h5
  have h6 : c - ε / 2 < lawQuantile (L n ω) u := not_le.1 fun h7 =>
    absurd ((lawQuantile_le_iff _ hu.1 hu.2).1 h7) (not_le.2 (by linarith [h4.2]))
  have h7 : lawQuantile (L n ω) u ≤ c + ε / 2 :=
    (lawQuantile_le_iff _ hu.1 hu.2).2 (by linarith [h5.1])
  have h8 : |lawQuantile (L n ω) u - c| < ε := by
    rw [abs_lt]
    constructor <;> linarith
  exact absurd hω (not_le.2 h8)




theorem tendstoInMeasure_real_Iic_of_uniform (hν : Continuous fun t => ν.real (Set.Iic t))
    (h : ∀ t, TendstoInMeasure S (fun n ω => (L n ω).real (Set.Iic t)) atTop
      fun _ => ν.real (Set.Iic t)) {ρ : ℕ → Ω → ℝ} (hρ : TendstoInMeasure S ρ atTop fun _ => c) :
    TendstoInMeasure S (fun n ω => (L n ω).real (Set.Iic (ρ n ω))) atTop
      fun _ => ν.real (Set.Iic c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  obtain ⟨δ, hδ, hF⟩ := Metric.tendsto_nhds_nhds.1 (hν.tendsto c) (ε / 2) (half_pos hε)
  have h3 := (tendsto_measure_exists_abs_sub (S := S) (L := L) hν h (half_pos hε)).add
    (tendstoInMeasure_iff_norm.1 hρ δ hδ)
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists, Real.norm_eq_abs]
    at hcon hω
  have h4 := abs_lt.1 (hcon.1 (ρ n ω))
  have h5 := hF (x := ρ n ω) (by rw [Real.dist_eq]; exact hcon.2)
  rw [Real.dist_eq, abs_lt] at h5
  have h6 : |(L n ω).real (Set.Iic (ρ n ω)) - ν.real (Set.Iic c)| < ε := by
    rw [abs_lt]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  exact absurd hω (not_le.2 h6)

 
theorem measure_singleton_of_continuous (hν : Continuous fun t => ν.real (Set.Iic t)) (t : ℝ) :
    ν {t} = 0 := by
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) measureReal_nonneg
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhds_nhds.1 (hν.tendsto t) ε hε
  have h1 := h (x := t - δ / 2) (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  rw [Real.dist_eq, abs_lt] at h1
  have h2 : ν.real {t} + ν.real (Set.Iic (t - δ / 2)) ≤ ν.real (Set.Iic t) := by
    rw [← measureReal_union (by
      rw [Set.disjoint_singleton_left, Set.mem_Iic]
      linarith) measurableSet_Iic]
    refine measureReal_mono (Set.union_subset (by simp) (Set.Iic_subset_Iic.2 (by linarith)))
  linarith [h1.1]




theorem tendsto_measureReal_le_threshold [IsProbabilityMeasure S] {X ρ : ℕ → Ω → ℝ}
    (hν : Continuous fun t => ν.real (Set.Iic t))
    (hX : TendstoInDistribution X atTop id (fun _ => S) ν)
    (hρ : TendstoInMeasure S ρ atTop fun _ => c) :
    Tendsto (fun n => S.real {ω | X n ω ≤ ρ n ω}) atTop (𝓝 (ν.real (Set.Iic c))) := by
  have hF (t : ℝ) : Tendsto (fun n => S.real {ω | X n ω ≤ t}) atTop (𝓝 (ν.real (Set.Iic t))) := by
    have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hX.tendsto
      (E := Set.Iic t) (by
        rw [Measure.coe_toProbabilityMeasure, Measure.map_id]
        exact measure_mono_null (frontier_Iic_subset t) (measure_singleton_of_continuous hν t))
    simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at h1
    refine ((ENNReal.tendsto_toReal (measure_ne_top ν _)).comp h1).congr fun n => ?_
    rw [Function.comp_apply, Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n)
      measurableSet_Iic]
    rfl
  have hc := hν.tendsto c
  rw [Metric.tendsto_nhds_nhds] at hc
  rw [Metric.tendsto_atTop]
  intro τ hτ
  obtain ⟨ε, hε, hF'⟩ := hc (τ / 2) (half_pos hτ)
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendstoInMeasure_iff_norm.1 hρ (ε / 2) (half_pos hε))
  rw [ENNReal.toReal_zero] at h3
  have h4 := hF' (x := c + ε / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have h5 := hF' (x := c - ε / 2) (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  rw [Real.dist_eq, abs_lt] at h4 h5
  have hq1 : ν.real (Set.Iic (c + ε / 2)) < ν.real (Set.Iic c) + τ / 2 := by linarith
  have hq2 : ν.real (Set.Iic c) - τ / 2 < ν.real (Set.Iic (c - ε / 2)) := by linarith
  have h6 := ((hF (c + ε / 2)).eventually_lt_const hq1).and
    (((hF (c - ε / 2)).eventually_const_lt hq2).and (h3.eventually_lt_const (half_pos hτ)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h6
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h7, h8, h9⟩ := hN n hn
  rw [Function.comp_apply, ← measureReal_def] at h9
  have h10 : S.real {ω | X n ω ≤ ρ n ω} ≤
      S.real {ω | X n ω ≤ c + ε / 2} + S.real {ω | ε / 2 ≤ ‖ρ n ω - c‖} := by
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at h hω
    linarith [h.1, le_abs_self (ρ n ω - c)]
  have h11 : S.real {ω | X n ω ≤ c - ε / 2} ≤
      S.real {ω | X n ω ≤ ρ n ω} + S.real {ω | ε / 2 ≤ ‖ρ n ω - c‖} := by
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at h hω
    linarith [h.1, neg_abs_le (ρ n ω - c)]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Quantile

section ChiSquare

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] {α : ℝ}



theorem chiSq_real_Iic (t : ℝ) : (weightedChiSq fun _ : m => 1).real (Set.Iic t) =
    normCDF (multivariateGaussian 0 (1 : Matrix m m ℝ)) √t := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [weightedChiSq_real_Iic_of_neg (fun _ => zero_le_one) ht, Real.sqrt_eq_zero_of_nonpos ht.le,
      normCDF_zero integral_id_multivariateGaussian
        (multivariateGaussian_ne_dirac_of_posDef PosDef.one)]
  · rw [normCDF_one_eq_chiSq (Real.sqrt_nonneg t), Real.sq_sqrt ht]

 
theorem continuous_chiSq :
    Continuous fun t : ℝ => (weightedChiSq fun _ : m => 1).real (Set.Iic t) := by
  simp only [chiSq_real_Iic]
  exact (continuous_normCDF integral_id_multivariateGaussian
    (multivariateGaussian_ne_dirac_of_posDef PosDef.one)).comp Real.continuous_sqrt

 
theorem chiSq_bracket (hα : α ∈ Set.Ioo (0 : ℝ) 1) {c : ℝ}
    (hc : c = lawQuantile (weightedChiSq fun _ : m => 1) (1 - α)) :
    (weightedChiSq fun _ : m => 1).real (Set.Iic c) = 1 - α ∧
      ∀ ε > 0, (weightedChiSq fun _ : m => 1).real (Set.Iic (c - ε)) < 1 - α ∧
        1 - α < (weightedChiSq fun _ : m => 1).real (Set.Iic (c + ε)) := by
  have h0 := multivariateGaussian_ne_dirac_of_posDef (m := m) (S := (1 : Matrix m m ℝ)) PosDef.one
  have hq := normQuantile_pos (γ := multivariateGaussian 0 (1 : Matrix m m ℝ))
    integral_id_multivariateGaussian h0 hα
  rw [lawQuantile_chiSq hα] at hc
  simp only [chiSq_real_Iic, hc]
  refine ⟨?_, fun ε hε => ⟨normCDF_lt hα ?_, lt_normCDF integral_id_multivariateGaussian h0 hα ?_⟩⟩
  · rw [Real.sqrt_sq hq.le, normCDF_normQuantile integral_id_multivariateGaussian h0 hα]
  · rw [Real.sqrt_lt' hq]
    linarith
  · rw [Real.lt_sqrt hq.le]
    linarith

omit [Nonempty m] in
 
theorem weightedChiSq_real_Iic_eq_normCDF {w : m → ℝ} (hw : ∀ j, 0 ≤ w j) {t : ℝ} (ht : 0 ≤ t) :
    (weightedChiSq w).real (Set.Iic t) = normCDF (multivariateGaussian 0 (diagonal w)) √t := by
  have hS : (diagonal w).PosSemidef := PosSemidef.diagonal hw
  have h1 : weightedChiSq hS.isHermitian.eigenvalues = weightedChiSq w := by
    refine weightedChiSq_congr ?_
    have h2 := hS.isHermitian.roots_charpoly_eq_eigenvalues
    have h3 : (diagonal w).charpoly =
        ((Finset.univ.val.map w).map fun a => Polynomial.X - Polynomial.C a).prod := by
      rw [charpoly_diagonal, Finset.prod_eq_multiset_prod, Multiset.map_map]
      rfl
    rw [h3, Polynomial.roots_multiset_prod_X_sub_C] at h2
    exact h2.symm
  rw [normCDF_eq_weightedChiSq hS (Real.sqrt_nonneg t), Real.sq_sqrt ht, h1]

omit [Nonempty m] in


theorem continuous_weightedChiSq {w : m → ℝ} (hw : ∀ j, 0 ≤ w j) {j₀ : m} (hj : 0 < w j₀) :
    Continuous fun t : ℝ => (weightedChiSq w).real (Set.Iic t) := by
  have h0 : multivariateGaussian 0 (diagonal w) ≠ Measure.dirac 0 := by
    intro h0
    have h1 := variance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ m))
      (PosSemidef.diagonal hw) j₀
    rw [h0, variance_dirac, diagonal_apply_eq] at h1
    exact hj.ne h1
  have h2 (t : ℝ) : (weightedChiSq w).real (Set.Iic t) =
      normCDF (multivariateGaussian 0 (diagonal w)) √t := by
    rcases lt_or_ge t 0 with ht | ht
    · rw [weightedChiSq_real_Iic_of_neg hw ht, Real.sqrt_eq_zero_of_nonpos ht.le,
        normCDF_zero integral_id_multivariateGaussian h0]
    · exact weightedChiSq_real_Iic_eq_normCDF hw ht
  simp only [h2]
  exact (continuous_normCDF integral_id_multivariateGaussian h0).comp Real.continuous_sqrt

end ChiSquare

 
theorem tendsto_eNorm_clm_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℕ → H →L[ℝ] H} {c : H →L[ℝ] H} (h : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun i => ‖f i - c‖ₑ) atTop (𝓝 0) := by
  simpa only [eDist_eq_eNorm_sub] using tendsto_iff_edist_tendsto_0.1 h

section Conditional

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {a : ℝ}



noncomputable def formLaw (R : HarmonicRule E a)
    (G : ∀ n, (Fin n → E) → tangentSpace E →L[ℝ] tangentSpace E) (n : ℕ) (x : Fin n → E) :
    Measure ℝ :=
  (continuation (R.future n) x).map fun y =>
    n * tangentForm (G n x) (terminalVec R n x y - R.stateVec n x)

variable (R : HarmonicRule E a) (G : ∀ n, (Fin n → E) → tangentSpace E →L[ℝ] tangentSpace E)

theorem measurable_form (n : ℕ) (x : Fin n → E) : Measurable fun y =>
    n * tangentForm (G n x) (terminalVec R n x y - R.stateVec n x) := by
  have h1 : Continuous (tangentForm (G n x)) := by
    unfold tangentForm
    fun_prop
  exact (h1.measurable.comp ((measurable_terminalVec R n x).sub_const _)).const_mul _

instance (n : ℕ) (x : Fin n → E) : IsProbabilityMeasure (formLaw R G n x) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_form R G n x).aemeasurable).2 inferInstance



theorem content_eq_formLaw [Nonempty E] (ha : 0 < a) (α : ℝ) (n : ℕ) (x : Fin n → E) :
    (continuation (R.future n) x).real {y | terminalVec R n x y ∈ tangentEllipsoid R G α n x} =
      (formLaw R G n x).real (Set.Iic (tangentQuantile R G α n x)) := by
  rw [formLaw, map_measureReal_apply (measurable_form R G n x) measurableSet_Iic]
  refine measureReal_congr ?_
  filter_upwards [ae_terminalVec R ha (1 : Matrix E E ℝ) n x] with y hy
  exact ⟨fun h => h.2, fun h => ⟨⟨hy.1, hy.2.1⟩, h⟩⟩

variable {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix E m ℝ} [Nonempty E]
  (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)

 
theorem formLaw_real_Iic {n : ℕ} {x : Fin n → E} (hpd : ((coordOp hU hP).symm (G n x)).PosDef)
    {t : ℝ} (ht : 0 ≤ t) : (formLaw R G n x).real (Set.Iic t) =
      normCDF ((tangentLaw R U n x).map (whitening ((coordOp hU hP).symm (G n x)))) √t := by
  rw [normCDF_tangentLaw R U (fun n x => (coordOp hU hP).symm (G n x)) hpd (Real.sqrt_nonneg t),
    Real.sq_sqrt ht, formLaw]
  simp only [← tangentForm_coordOp hU hP, StarAlgEquiv.apply_symm_apply]

 
theorem formLaw_real_Iic_of_neg {n : ℕ} {x : Fin n → E}
    (hpd : ((coordOp hU hP).symm (G n x)).PosDef) {t : ℝ} (ht : t < 0) :
    (formLaw R G n x).real (Set.Iic t) = 0 := by
  rw [formLaw, map_measureReal_apply (measurable_form R G n x) measurableSet_Iic]
  have h1 : (fun y => n * tangentForm (G n x) (terminalVec R n x y - R.stateVec n x)) ⁻¹'
      Set.Iic t = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun y hy => ?_
    rw [Set.mem_preimage, Set.mem_Iic, ← StarAlgEquiv.apply_symm_apply (coordOp hU hP) (G n x),
      tangentForm_coordOp, shapeForm_eq U hpd] at hy
    exact absurd (hy.trans_lt ht) (not_lt.2 (sq_nonneg _))
  rw [h1, measureReal_empty]

end Conditional

section Limits

variable {E : Type u} [Fintype E] [DecidableEq E] [Nontrivial E] [MeasurableSpace E]
  [MeasurableSingletonClass E] (S : PersistentSmoother E) {p : openSimplex E} {a : ℝ} (ha : 0 < a)
  (q₀ : openSimplex E) (hcont : ContinuousAt S.kernel p)
  (hA : ∀ z : ℂ, IsTangentEigenvalue (S.kernel p) z → 1 / 2 < z.re)
  (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
    Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))
  {G : ∀ n, (Fin n → E) → tangentSpace E →L[ℝ] tangentSpace E}
  (hpd : ∀ n, 0 < n → ∀ x, IsPosDef (G n x))

include hcont hA hq hpd




theorem ae_tendsto_formLaw_of_path :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
        Tendsto (fun i => G (k i) (samplePrefix (k i) ω)) atTop (𝓝 (continuationOp S p)) → ∀ t,
          Tendsto (fun i => (formLaw (S.rule ha q₀) G (k i) (samplePrefix (k i) ω)).real
            (Set.Iic t)) atTop
              (𝓝 ((weightedChiSq fun _ : Fin (Fintype.card E - 1) => 1).real (Set.Iic t))) := by
  have hm := nonempty_tangentIndex E
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  set g := tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U with hg
  have hgp : g.PosDef := by
    rw [← isPosDef_coordOp_iff hU hP, hg, coordOp_continuation]
    exact isPosDef_continuationOp S p hA
  have hmap : (multivariateGaussian 0 g).map (whitening g) =
      multivariateGaussian 0 (1 : Matrix _ _ ℝ) := by
    rw [multivariateGaussian_map_whitening hgp.posSemidef, normalizedCovariance_self hgp]
  have h2γ : ∫⁻ y, ‖y‖ₑ ^ 2 ∂(multivariateGaussian 0 g) ≠ ∞ := by
    have h3 := (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 g)).eLpNorm_lt_top
    have h4 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      aestronglyMeasurable_id).1 h3
    simpa using h4.ne
  filter_upwards [conditional_continuation_limit S ha q₀ hcont hP hq] with ω h1 k hk h2 t
  have hpos : ∀ᶠ i in atTop, 0 < k i := hk.eventually (eventually_gt_atTop 0)
  rcases lt_or_ge t 0 with ht | ht
  · rw [weightedChiSq_real_Iic_of_neg (fun _ => zero_le_one) ht]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with i hi
    exact (formLaw_real_Iic_of_neg _ G hU hP (posDef_symm hU hP (hpd _ hi _)) ht).symm
  have h3 : Tendsto (fun i => (coordOp hU hP).symm (G (k i) (samplePrefix (k i) ω))) atTop (𝓝 g) := by
    refine tendsto_of_coordOp hU hP ?_
    simp only [StarAlgEquiv.apply_symm_apply, hg, coordOp_continuation]
    exact tendsto_eNorm_clm_sub h2
  have h4 : Tendsto (fun i => whitening ((coordOp hU hP).symm (G (k i) (samplePrefix (k i) ω))))
      atTop (𝓝 (whitening g)) := by
    refine (continuousWithinAt_whitening hgp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h3, ?_⟩)
    filter_upwards [hpos] with i hi
    exact posDef_symm hU hP (hpd _ hi _)
  have h5 : Tendsto (fun n => wassersteinTwo (tangentLaw (S.rule ha q₀) U n (samplePrefix n ω))
      (multivariateGaussian 0 g)) atTop (𝓝 0) := by
    simpa only [tangentLaw, S.stateVec_rule] using h1
  have h6 := tendsto_wassersteinTwo_map_clm h2γ (h5.comp hk) h4
  rw [hmap] at h6
  have hprob (i : ℕ) : IsProbabilityMeasure ((tangentLaw (S.rule ha q₀) U (k i)
      (samplePrefix (k i) ω)).map
        (whitening ((coordOp hU hP).symm (G (k i) (samplePrefix (k i) ω))))) :=
    (Measure.isProbabilityMeasure_map_iff (ContinuousLinearMap.continuous _).aemeasurable).2
      inferInstance
  have h7 := tendsto_normCDF_of_wasserstein integral_id_multivariateGaussian
    (multivariateGaussian_ne_dirac_of_posDef PosDef.one) h6 √t
  rw [chiSq_real_Iic]
  refine h7.congr' ?_
  filter_upwards [hpos] with i hi
  exact (formLaw_real_Iic _ G hU hP (posDef_symm hU hP (hpd _ hi _)) ht).symm

variable (hG : VanishesInProbability (vecLaw (p : EuclideanSpace ℝ E))
  fun n x => ‖G n x - continuationOp S p‖ₑ)

include hG




theorem tendstoInMeasure_formLaw (t : ℝ) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (fun n ω => (formLaw (S.rule ha q₀) G n (samplePrefix n ω)).real (Set.Iic t)) atTop
        fun _ => (weightedChiSq fun _ : Fin (Fintype.card E - 1) => 1).real (Set.Iic t) := by
  have h1 : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (fun n ω => G n (samplePrefix n ω)) atTop fun _ => continuationOp S p := by
    intro ε hε
    simpa only [eDist_eq_eNorm_sub] using hG ε hε
  have hmeas (n : ℕ) : Measurable fun ω : ℕ → E =>
      (formLaw (S.rule ha q₀) G n (samplePrefix n ω)).real (Set.Iic t) :=
    (measurable_of_countable fun x : Fin n → E =>
      (formLaw (S.rule ha q₀) G n x).real (Set.Iic t)).comp (measurable_samplePrefix n)
  rw [exists_seq_tendstoInMeasure_atTop_iff fun n => (hmeas n).aestronglyMeasurable]
  intro ns hns
  obtain ⟨ns', hns', h2⟩ := (h1.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  filter_upwards [ae_tendsto_formLaw_of_path S ha q₀ hcont hA hq hpd, h2] with ω h3 h4
  exact h3 (fun i => ns (ns' i)) (hns.tendsto_atTop.comp hns'.tendsto_atTop) h4 t






theorem ellipsoid_content_of_uniform {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ ε > 0, Tendsto (fun n =>
      (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) {ω | ∃ t,
        ε ≤ |(formLaw (S.rule ha q₀) G n (samplePrefix n ω)).real (Set.Iic t) -
          (weightedChiSq fun _ : Fin (Fintype.card E - 1) => 1).real (Set.Iic t)|}) atTop (𝓝 0)) ∧
    ConvergesInProbability (vecLaw (p : EuclideanSpace ℝ E)) (tangentQuantile (S.rule ha q₀) G α)
      (chiSqQuantile E α) ∧
    (∀ n x, 1 - α ≤ (continuation ((S.rule ha q₀).future n) x).real
      {y | terminalVec (S.rule ha q₀) n x y ∈ tangentEllipsoid (S.rule ha q₀) G α n x}) ∧
    ConvergesInProbability (vecLaw (p : EuclideanSpace ℝ E))
      (fun n x => (continuation ((S.rule ha q₀).future n) x).real
        {y | terminalVec (S.rule ha q₀) n x y ∈ tangentEllipsoid (S.rule ha q₀) G α n x})
      (1 - α) := by
  have hm := nonempty_tangentIndex E
  have hα' : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have h1 := tendstoInMeasure_formLaw S ha q₀ hcont hA hq hpd hG
  obtain ⟨h2, h3⟩ := chiSq_bracket (m := Fin (Fintype.card E - 1)) hα (c := chiSqQuantile E α) rfl
  have h4 := tendstoInMeasure_lawQuantile hα' h3 h1
  have h5 := tendstoInMeasure_real_Iic_of_uniform continuous_chiSq h1 h4
  rw [h2] at h5
  refine ⟨fun ε hε => tendsto_measure_exists_abs_sub continuous_chiSq h1 hε, ?_, fun n x => ?_, ?_⟩
  · rw [convergesInProbability_iff]
    exact h4
  · rw [content_eq_formLaw _ G ha]
    exact (lawQuantile_le_iff _ hα'.1 hα'.2).1 le_rfl
  · rw [convergesInProbability_iff]
    simp only [content_eq_formLaw _ G ha]
    exact h5

variable {V : tangentSpace E →L[ℝ] tangentSpace E}
  (hV : (gainOp S p - (2 : ℝ)⁻¹ • 1) * V + V * ((gainOp S p)† - (2 : ℝ)⁻¹ • 1) =
    continuationOp S p)

include hV




theorem tendstoInDistribution_externalForm {R : tangentSpace E →L[ℝ] tangentSpace E}
    (hR : R.IsPositive) (hRG : R * R * continuationOp S p = 1) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => n * tangentForm (G n (samplePrefix n ω))
        ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)))
      atTop id (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (weightedChiSq (tangentEigenvalues
        (isSymmetric_mul_mul hR (isPosDef_solution S p hA hV).1.isSymmetric))) := by
  have hm := nonempty_tangentIndex E
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  set g := tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U with hg
  have hcov : coordOp hU hP g = continuationOp S p := coordOp_continuation S p hU hP
  have hgp : g.PosDef := by
    rw [← isPosDef_coordOp_iff hU hP, hcov]
    exact isPosDef_continuationOp S p hA
  set v := (coordOp hU hP).symm V with hv
  have hVeq : coordOp hU hP v = V := StarAlgEquiv.apply_symm_apply _ V
  have hvp : v.PosSemidef := by
    rw [← isPositive_coordOp_iff hU hP, hVeq]
    exact (isPosDef_solution S p hA hV).1
  have hN : (normalizedCovariance g v).PosSemidef := posSemidef_normalizedCovariance hvp g
  have hnorm : coordOp hU hP (normalizedCovariance g v) = R * V * R := by
    rw [coordOp_normalizedCovariance hU hP hR (by rw [hcov]; exact hRG), hVeq]
  have hM (i j : Fin (Fintype.card E - 1)) := convergesInProbability_entry hU hP
    (M := fun n x => (coordOp hU hP).symm (G n x)) (G := g) (P := vecLaw (p : EuclideanSpace ℝ E))
    (by simpa only [StarAlgEquiv.apply_symm_apply, hcov] using hG) i j
  have hM' (i j : Fin (Fintype.card E - 1)) : TendstoInMeasure
      (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (fun (n : ℕ) ω => (coordOp hU hP).symm (G n (samplePrefix n ω)) i j) atTop fun _ => g i j := by
    have h1 := hM i j
    rw [convergesInProbability_iff] at h1
    exact h1
  have hT := tendstoInMeasure_whitening
    (μ := Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
    (M := fun n ω => (coordOp hU hP).symm (G n (samplePrefix n ω))) hgp
    ((eventually_gt_atTop 0).mono fun n hn ω => posDef_symm hU hP (hpd n hn _)) hM'
  have hTm (n : ℕ) : AEMeasurable (fun ω : ℕ → E =>
      whitening ((coordOp hU hP).symm (G n (samplePrefix n ω))))
      (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) :=
    ((measurable_of_countable fun x : Fin n → E =>
      whitening ((coordOp hU hP).symm (G n x))).comp (measurable_samplePrefix n)).aemeasurable
  have h1 := (tendstoInDistribution_sampling S ha q₀ p hcont hU hP
    (spectrum_of_eigenvalue S p hU hP hA) (coordinates_of_solution S p hU hP hV)
    hq).continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun z : EuclideanSpace ℝ (Fin (Fintype.card E - 1)) ×
        (EuclideanSpace ℝ (Fin (Fintype.card E - 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (Fintype.card E - 1))) => ‖z.2 z.1‖ ^ 2) (by fun_prop) hT hTm
  have h2 (n : ℕ) (ω : ℕ → E) : ‖whitening ((coordOp hU hP).symm (G n (samplePrefix n ω)))
      (√n • tangentCoord U ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) -
        (p : EuclideanSpace ℝ E)))‖ ^ 2 = n * tangentForm (G n (samplePrefix n ω))
          ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - (p : EuclideanSpace ℝ E)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [← shapeForm_eq U (posDef_symm hU hP (hpd n hn _)), ← tangentForm_coordOp hU hP,
        StarAlgEquiv.apply_symm_apply]
  have h3 : (multivariateGaussian 0 v).map (fun z => ‖whitening g z‖ ^ 2) = weightedChiSq
      (tangentEigenvalues (isSymmetric_mul_mul hR (isPosDef_solution S p hA hV).1.isSymmetric)) := by
    have hW : Measurable (whitening g) := (whitening g).continuous.measurable
    have hs : Measurable fun z : EuclideanSpace ℝ (Fin (Fintype.card E - 1)) => ‖z‖ ^ 2 := by
      fun_prop
    rw [← weightedChiSq_tangentEigenvalues hU hP hN.isHermitian hnorm,
      show (fun z => ‖whitening g z‖ ^ 2) =
        (fun z : EuclideanSpace ℝ (Fin (Fintype.card E - 1)) => ‖z‖ ^ 2) ∘ whitening g from rfl,
      ← Measure.map_map hs hW, multivariateGaussian_map_whitening hvp]
    have _ : IsProbabilityMeasure ((multivariateGaussian 0 (normalizedCovariance g v)).map
        fun z => ‖z‖ ^ 2) :=
      (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
    refine Measure.ext_of_Iic _ _ fun t => ?_
    rw [← measureReal_eq_measureReal_iff, map_measureReal_apply hs measurableSet_Iic]
    rcases lt_or_ge t 0 with ht | ht
    · rw [weightedChiSq_real_Iic_of_neg (fun j => hN.eigenvalues_nonneg j) ht]
      have h4 : (fun z : EuclideanSpace ℝ (Fin (Fintype.card E - 1)) => ‖z‖ ^ 2) ⁻¹' Set.Iic t = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz => absurd (hz.trans_lt ht) (not_lt.2 (sq_nonneg _))
      rw [h4, measureReal_empty]
    · have h4 := normCDF_eq_weightedChiSq hN (Real.sqrt_nonneg t)
      rw [Real.sq_sqrt ht] at h4
      rw [← h4, normCDF]
      congr 1
      ext z
      rw [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Real.le_sqrt (norm_nonneg _) ht]
  simp only [id_eq, h2] at h1
  refine ⟨h1.forall_aemeasurable, aemeasurable_id, ?_⟩
  have h4 := h1.tendsto
  rw [hv] at h3
  simp only [h3] at h4
  simp only [Measure.map_id]
  exact h4





theorem ellipsoid_coverage_of_slutsky {R : tangentSpace E →L[ℝ] tangentSpace E}
    (hR : R.IsPositive) (hRG : R * R * continuationOp S p = 1) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | (p : EuclideanSpace ℝ E) ∈
        tangentEllipsoid (S.rule ha q₀) G α n (samplePrefix n ω)}) atTop
      (𝓝 ((weightedChiSq (tangentEigenvalues
        (isSymmetric_mul_mul hR (isPosDef_solution S p hA hV).1.isSymmetric))).real
          (Set.Iic (chiSqQuantile E α)))) := by
  have hm := nonempty_tangentIndex E
  have h1 := tendstoInDistribution_externalForm S ha q₀ hcont hA hq hpd hG hV hR hRG
  have h2 := (ellipsoid_content_of_uniform S ha q₀ hcont hA hq hpd hG hα).2.1
  rw [convergesInProbability_iff] at h2
  have h3 := (ellipsoid_comparison S hA hV hR hRG hα
    (isSymmetric_mul_mul hR (isPosDef_solution S p hA hV).1.isSymmetric)).1
  have h4 := continuous_weightedChiSq (fun j => zero_le_one.trans (h3 j))
    (j₀ := Classical.arbitrary _) (one_pos.trans_le (h3 _))
  refine (tendsto_measureReal_le_threshold h4 h1 h2).congr fun n => ?_
  congr 1
  ext ω
  have h5 : tangentForm (G n (samplePrefix n ω)) ((p : EuclideanSpace ℝ E) -
      (S.rule ha q₀).stateVec n (samplePrefix n ω)) = tangentForm (G n (samplePrefix n ω))
        ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p) := by
    rw [S.stateVec_rule, ← neg_sub, tangentForm, tangentForm, map_neg, map_neg, inner_neg_neg]
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, tangentEllipsoid, Set.mem_ofPred_eq, h5]
  exact ⟨fun h => ⟨⟨fun i => (p.2.1 i).le, p.2.2⟩, h⟩, fun h => h.2⟩

end Limits

end CovarianceLoss.PersistentCoverage
