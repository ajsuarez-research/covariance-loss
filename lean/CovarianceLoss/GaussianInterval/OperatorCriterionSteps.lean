import CovarianceLoss.GaussianInterval.ColumnSumBound
import CovarianceLoss.Intervention.OffDiagonal
import CovarianceLoss.Intervention.PolicyRule

























namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Intervention
open scoped ENNReal NNReal lp

universe u

section Countable

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

 
theorem summable_abs_signedMeasure (ν : SignedMeasure E) : Summable fun x => |ν {x}| :=
  (ν.hasSum_of_disjoint_iUnion (f := fun x : E => {x}) (fun x => measurableSet_singleton x)
    fun _ _ hxy => Set.disjoint_singleton.2 hxy).summable.abs

 
theorem memℓp_signedMeasure (ν : SignedMeasure E) :
    Memℓp (fun x => ν {x}) 1 ∧ Memℓp (fun x => ν {x}) 2 := by
  have h1 : Memℓp (fun x => ν {x}) 1 :=
    memℓp_gen (by simpa using summable_abs_signedMeasure ν)
  exact ⟨h1, h1.of_exponent_ge one_le_two⟩

variable (M : Kernel E E) [IsMarkovKernel M]

 
noncomputable def rowL1 (x : E) : lp (fun _ : E => ℝ) 1 :=
  ⟨fun y => (M x).real {y}, memℓp_gen (by simpa using (hasSum_row M x).summable.abs)⟩

theorem rowL1_apply (x y : E) : rowL1 M x y = (M x).real {y} :=
  rfl

 
theorem norm_rowL1 (x : E) : ‖rowL1 M x‖ = 1 := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one, rowL1_apply,
    Real.norm_of_nonneg measureReal_nonneg]
  exact (hasSum_row M x).tsum_eq



theorem summable_norm_smul_rowL1 (ν : SignedMeasure E) :
    Summable (fun x => ‖ν {x} • rowL1 M x‖) ∧ ∑' x, ‖ν {x} • rowL1 M x‖ = ∑' x, |ν {x}| := by
  have h1 (x : E) : ‖ν {x} • rowL1 M x‖ = |ν {x}| := by
    rw [norm_smul, norm_rowL1, mul_one, Real.norm_eq_abs]
  simp only [h1]
  exact ⟨summable_abs_signedMeasure ν, trivial⟩

 
theorem hasSum_integral_signedMeasure (ν : SignedMeasure E) {f : E → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) : HasSum (fun x => ν {x} * f x) (∫ᵛ x, f x ∂<•ν) := by
  have hi (r : Measure E) [IsFiniteMeasure r] : Integrable f r :=
    Integrable.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable C (ae_of_all _ hf)
  have h1 (x : E) : ν {x} = ν.toJordanDecomposition.posPart.real {x} -
      ν.toJordanDecomposition.negPart.real {x} := by
    conv_lhs => rw [← ν.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton x),
      Measure.toSignedMeasure_apply_measurable (measurableSet_singleton x)]
  have h2 (r : Measure E) [IsFiniteMeasure r] :
      HasSum (fun x => r.real {x} * f x) (∫ x, f x ∂r) := by
    have h3 : Integrable f (Measure.sum fun x => r {x} • Measure.dirac x) := by
      rw [Measure.sum_smul_dirac r]
      exact hi r
    have h4 := hasSum_integral_measure h3
    rw [Measure.sum_smul_dirac r] at h4
    refine h4.congr_fun fun x => ?_
    rw [integral_smul_measure, integral_dirac, measureReal_def, smul_eq_mul]
  rw [integral_signedMeasure_eq ν (hi _) (hi _)]
  refine ((h2 _).sub (h2 _)).congr_fun fun x => ?_
  rw [h1, sub_mul]



theorem tsum_smul_rowL1_apply (ν : SignedMeasure E) (y : E) :
    (∑' x, ν {x} • rowL1 M x : lp (fun _ : E => ℝ) 1) y = ∑' x, ν {x} * (M x).real {y} ∧
      ∑' x, ν {x} * (M x).real {y} = ∫ᵛ x, (M x).real {y} ∂<•ν := by
  have h1 : Summable fun x => ν {x} • rowL1 M x := (summable_norm_smul_rowL1 M ν).1.of_norm
  refine ⟨?_, (hasSum_integral_signedMeasure ν (C := 1) fun x => ?_).tsum_eq⟩
  · have h2 := (lp.evalCLM ℝ (fun _ : E => ℝ) (p := 1) y).map_tsum h1
    exact h2
  · rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

end Countable






theorem integral_signedMeasure_average_finite {E : Type u} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Fintype E] (M : Kernel E E) [IsMarkovKernel M]
    (ν : SignedMeasure E) :
    ∫ᵛ x, (∫ z, pointFeature z ∂(M x)) ∂<•ν =
        transposeOp M (tsum_kernel_le_card M) (∫ᵛ x, pointFeature x ∂<•ν) ∧
      ∀ y, (∫ᵛ x, (∫ z, pointFeature z ∂(M x)) ∂<•ν : ℓ²(E, ℝ)) y =
        ∑ x, (M x).real {y} * ν {x} := by
  obtain ⟨h1, h2⟩ := integral_signedMeasure_average_pointFeature M (tsum_kernel_le_card M) ν
  exact ⟨h1, fun y => (h2 y).unique (hasSum_fintype _)⟩

section Refresh

variable {E : Type u} [MeasurableSpace E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]





theorem integral_signedMeasure_average_refresh (w : Weights E) (Q₀ : Measure E)
    [IsProbabilityMeasure Q₀] {a : ℝ} (ha : 0 ≤ a) (Ψ : E → H) (i : ℕ) (x : Fin i → E)
    (ν : SignedMeasure E) :
    ∫ᵛ y, (∫ z, Ψ z ∂((Policy.mixture w Policy.refresh Q₀ ha).kernel i (x, y))) ∂<•ν =
        ν Set.univ • ∫ z, Ψ z ∂(((Policy.mix w Policy.refresh).rule Q₀ ha).opinion i x) ∧
      (ν Set.univ = 0 →
        ∫ᵛ y, (∫ z, Ψ z ∂((Policy.mixture w Policy.refresh Q₀ ha).kernel i (x, y))) ∂<•ν = 0) := by
  have h1 : ∫ᵛ y, (∫ z, Ψ z ∂((Policy.mixture w Policy.refresh Q₀ ha).kernel i (x, y))) ∂<•ν =
      ν Set.univ • ∫ z, Ψ z ∂(((Policy.mix w Policy.refresh).rule Q₀ ha).opinion i x) := by
    simp only [Policy.mixture_refresh_kernel]
    rw [integral_signedMeasure_eq ν (integrable_const _) (integrable_const _), integral_const,
      integral_const, ← sub_smul]
    congr 1
    conv_rhs => rw [← ν.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
  exact ⟨h1, fun h2 => by rw [h1, h2, zero_smul]⟩

end Refresh

section Moves

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a}



theorem real_mixture_kernel_apply (M : Mixture R) (i : ℕ) (x : Fin i → E) (y : E)
    (hu : 0 < M.weight i x) (A : Set E) :
    (M.kernel i (x, y)).real A =
      (M.weight i x)⁻¹ * ((R.smoothing i (x, y)).real A -
        (1 - M.weight i x) * (Measure.dirac y : Measure E).real A) := by
  have h1 : (R.smoothing i (x, y)).real A =
      (1 - M.weight i x) * (Measure.dirac y : Measure E).real A +
        M.weight i x * (M.kernel i (x, y)).real A := by
    rw [M.smoothing_eq, measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 (M.weight_le_one i x)),
      ENNReal.toReal_ofReal hu.le]
    rfl
  rw [h1, add_sub_cancel_left, inv_mul_cancel_left₀ hu.ne']

variable [MeasurableEq E] (w : Weights E)
  (h : ∀ i x y, R.smoothing i (x, y) {y}ᶜ ≤ ENNReal.ofReal (w.toFun i x))

 
theorem ofMoves_kernel_of_eq_zero (i : ℕ) (x : Fin i → E) (hu : w.toFun i x = 0) (y : E) :
    (Mixture.ofMoves R w h).kernel i (x, y) = Measure.dirac y := by
  have h1 : R.smoothing i (x, y) {y}ᶜ = 0 := by simpa [hu] using h i x y
  change moves (R.smoothing i) (fun x => ENNReal.ofReal (w.toFun i x)) (x, y) = _
  rw [moves_apply _ (w.measurable i).ennreal_ofReal]
  simp only [h1, mul_zero, tsub_zero, one_smul]
  rw [Measure.restrict_eq_zero.2 h1, smul_zero, zero_add]



theorem tsum_ofMoves_kernel_le [Countable E] (i : ℕ) (x : Fin i → E) (z : E)
    (hcol : moveInto ((R.smoothing i).sectR x) z ≤ ENNReal.ofReal (w.toFun i x)) :
    ∑' y, (Mixture.ofMoves R w h).kernel i (x, y) {z} ≤ 2 ∧
      (w.toFun i x = 0 → ∑' y, (Mixture.ofMoves R w h).kernel i (x, y) {z} = 1) := by
  refine ⟨tsum_moves_le (R.smoothing i) (w.measurable i).ennreal_ofReal
    (fun p => h i p.1 p.2) x z hcol, fun hu => ?_⟩
  simp only [ofMoves_kernel_of_eq_zero w h i x hu,
    Measure.dirac_apply' _ (measurableSet_singleton z)]
  rw [tsum_eq_single z fun y hy => Set.indicator_of_notMem (by simpa using hy) _]
  simp

end Moves

end CovarianceLoss.GaussianInterval
