import CovarianceLoss.PersistentCoverage.GlobalConsistency
import CovarianceLoss.PersistentCoverage.ScalarCoverage
import CovarianceLoss.SpectralCollapse.BenchmarkNumbers
import CovarianceLoss.SpectralCollapse.RefreshLimit
import CovarianceLoss.SpectralCollapse.ScheduleCoverage
import CovarianceLoss.SpectralCollapse.WorkingPathLimit















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.GaussianInterval.PersistentSmoother CovarianceLoss.CovarianceOrder
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open scoped Topology NNReal ENNReal

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {c a : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1)

section Coercive

omit h0 h1 in
 
theorem quadraticForm_refreshMatrix (c : ℝ) (q : EuclideanSpace ℝ E) {v : EuclideanSpace ℝ E}
    (hv : ∑ i, v i = 0) :
    v.ofLp ⬝ᵥ ((refreshMatrix c q + (refreshMatrix c q)ᵀ) *ᵥ v.ofLp) = 2 * c * ‖v‖ ^ 2 := by
  have h2 : v.ofLp ⬝ᵥ (refreshMatrix c q *ᵥ v.ofLp) = c * ‖v‖ ^ 2 := by
    have h3 (i : E) : (refreshMatrix c q *ᵥ v.ofLp) i = c * v i + (1 - c) * ∑ j, q j * v j := by
      simp only [mulVec, dotProduct, refreshMatrix_apply, add_mul, sum_add_distrib, mul_assoc,
        ← mul_sum]
      congr 2
      rw [sum_eq_single i]
      · simp
      · intro j _ hij
        simp [hij.symm]
      · simp
    simp only [dotProduct, h3, mul_add, sum_add_distrib]
    rw [← sum_mul, show ∑ i, v.ofLp i = 0 from hv, zero_mul, add_zero, EuclideanSpace.norm_sq_eq,
      mul_sum]
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; ring
  have h4 : v.ofLp ⬝ᵥ ((refreshMatrix c q)ᵀ *ᵥ v.ofLp) = c * ‖v‖ ^ 2 := by
    rw [← h2, mulVec_transpose, dotProduct_mulVec, dotProduct_comm]
  rw [add_mulVec, dotProduct_add, h2, h4]
  ring

 
theorem isTangentCoercive_refresh : IsTangentCoercive (refresh (E := E) c h0 h1) c := fun q _ hv =>
  (quadraticForm_refreshMatrix c (q : EuclideanSpace ℝ E) hv).ge

 
theorem ae_tendsto_refresh [MeasurableSpace E] [MeasurableSingletonClass E] (ha : 0 < a) (hc : 0 < c)
    (q₀ p : openSimplex E) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (refresh c h0 h1).state ha q₀ n (samplePrefix n ω)) atTop (𝓝 p) :=
  ae_tendsto_state_of_tangent _ ha q₀ p hc (isTangentCoercive_refresh h0 h1)

end Coercive

section Covariances

variable {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix E m ℝ}

omit h0 h1 in
 
theorem tangentGain_refreshMatrix [Nonempty E] (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (c : ℝ) (p : EuclideanSpace ℝ E) : tangentGain (refreshMatrix c p) U = c • 1 := by
  have h2 : (refreshMatrix c p)ᵀ = c • 1 + (1 - c) • vecMulVec p.ofLp (simplexOnes E) := by
    ext i j
    simp only [transpose_apply, refreshMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      vecMulVec_apply, simplexOnes, smul_eq_mul, mul_one, Matrix.one_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have h3 : simplexOnes E ᵥ* U = 0 := by
    rw [← mulVec_transpose]
    exact tangent_transpose_mul_ones hU hP
  rw [tangentGain, h2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, vecMulVec_mul, h3]
  simp

omit h0 h1 in



theorem refresh_covariances [Nonempty E] (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (hc : 1 / 2 < c) (p : EuclideanSpace ℝ E) (V : Matrix m m ℝ) :
    tangentContinuationCovariance p.ofLp (refreshMatrix c p) U =
        c ^ 2 • tangentCovariance p.ofLp U ∧
      (lyapunovShift (tangentGain (refreshMatrix c p) U) * V +
          V * (lyapunovShift (tangentGain (refreshMatrix c p) U))ᵀ =
          tangentContinuationCovariance p.ofLp (refreshMatrix c p) U ↔
        V = (c ^ 2 / (2 * c - 1)) • tangentCovariance p.ofLp U) := by
  have h2 : tangentContinuationCovariance p.ofLp (refreshMatrix c p) U =
      c ^ 2 • tangentCovariance p.ofLp U := by
    rw [tangentContinuationCovariance, tangentGain_refreshMatrix hU hP]
    simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
    ring_nf
  refine ⟨h2, ?_⟩
  have h3 : lyapunovShift (tangentGain (refreshMatrix c p) U) * V +
      V * (lyapunovShift (tangentGain (refreshMatrix c p) U))ᵀ = (2 * c - 1) • V := by
    rw [lyapunovShift_mul_add_mul_transpose, tangentGain_refreshMatrix hU hP]
    simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one]
    module
  have h4 : 2 * c - 1 ≠ 0 := by linarith
  rw [h3, h2]
  constructor
  · intro h
    rw [div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ h4]
  · rintro rfl
    rw [smul_smul, mul_div_cancel₀ _ h4]

end Covariances

section Limits

variable [MeasurableSpace E] [MeasurableSingletonClass E]

 
noncomputable def refreshSteps (ha : 0 < a) : StepWeights where
  toFun i := c / (a + i + 1)
  nonneg i := by positivity
  le_one i := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) i]

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem refreshSteps_apply (ha : 0 < a) (i : ℕ) : refreshSteps h0 h1 ha i = c / (a + i + 1) := rfl

omit h0 h1 in
 
theorem vecLaw_add_smul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (q : openSimplex E) (y : E) :
    vecLaw ((q : EuclideanSpace ℝ E) +
        t • (EuclideanSpace.single y (1 : ℝ) - (q : EuclideanSpace ℝ E))) =
      mixDirac t (vecLaw (q : EuclideanSpace ℝ E)) y := by
  refine Measure.ext_of_singleton fun j => ?_
  rw [mixDirac, add_apply, smul_apply, smul_apply, vecLaw_singleton, vecLaw_singleton,
    Measure.dirac_apply' _ (measurableSet_singleton j), smul_eq_mul, smul_eq_mul,
    ← ENNReal.ofReal_mul (sub_nonneg.2 ht1)]
  have h2 : Set.indicator ({j} : Set E) (1 : E → ℝ≥0∞) y =
      ENNReal.ofReal (if j = y then 1 else 0) := by
    by_cases hj : j = y
    · simp [hj]
    · simp [hj, Ne.symm hj]
  rw [h2, ← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_add
    (mul_nonneg (sub_nonneg.2 ht1) (q.2.1 j).le) (mul_nonneg ht0 (by split_ifs <;> norm_num))]
  congr 1
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply, smul_eq_mul]
  ring

 
theorem opinion_refresh (ha : 0 < a) (q₀ : openSimplex E) (n : ℕ) :
    ((refresh c h0 h1).rule ha q₀).opinion n =
      (refreshSteps h0 h1 ha).opinion (vecLaw (q₀ : EuclideanSpace ℝ E)) n := by
  induction n with
  | zero =>
    ext1 x
    rfl
  | succ n ih =>
    ext1 x
    have hx : x = Fin.snoc (α := fun _ => E) (Fin.init x : Fin n → E) (x (Fin.last n)) :=
      (Fin.snoc_init_self (α := fun _ => E) x).symm
    have h2 := congrArg (fun κ : Kernel (Fin n → E) E => κ (Fin.init x : Fin n → E)) ih
    change vecLaw ((refresh c h0 h1).state ha q₀ n (Fin.init x) : EuclideanSpace ℝ E) = _ at h2
    rw [hx, StepWeights.opinion_snoc, ← h2,
      ← vecLaw_add_smul ((refreshSteps h0 h1 ha).nonneg n) ((refreshSteps h0 h1 ha).le_one n)]
    change vecLaw ((refresh c h0 h1).state ha q₀ (n + 1) (Fin.snoc (α := fun _ => E)
      (Fin.init x : Fin n → E) (x (Fin.last n))) : EuclideanSpace ℝ E) = _
    rw [state_snoc, step_refresh]
    rfl

omit [Fintype E] [DecidableEq E] [MeasurableSingletonClass E] h0 h1 in
 
theorem terminalLaw_eq_of_opinion_eq [StandardBorelSpace E] [Nonempty E] {R : HarmonicRule E a} {w : StepWeights} {Q₀ : Measure E}
    [IsProbabilityMeasure Q₀] (h : ∀ n, R.opinion n = w.opinion Q₀ n) {f : E → ℝ}
    (hf : Measurable f) (n : ℕ) (x : Fin n → E) :
    R.terminalLaw f n x = w.terminalLaw Q₀ f n x := by
  have h2 : R.future n = w.future Q₀ n := funext fun k => by
    rw [HarmonicRule.future, StepWeights.future, h]
  rw [R.terminalLaw_apply hf, StepWeights.terminalLaw, StepWeights.continuationLaw]
  simp only [h2]

 
theorem terminalLaw_refresh [Nonempty E] (ha : 0 < a) (q₀ : openSimplex E) (f : E → ℝ) (n : ℕ)
    (x : Fin n → E) :
    ((refresh c h0 h1).rule ha q₀).terminalLaw f n x =
      (refreshSteps h0 h1 ha).terminalLaw (vecLaw (q₀ : EuclideanSpace ℝ E)) f n x :=
  terminalLaw_eq_of_opinion_eq (opinion_refresh h0 h1 ha q₀) (measurable_of_countable f) n x

 
theorem sampleMean_refresh (ha : 0 < a) (q₀ p : openSimplex E) (f : E → ℝ) (n : ℕ) (ω : ℕ → E) :
    (refreshSteps h0 h1 ha).sampleMean (vecLaw (q₀ : EuclideanSpace ℝ E)) f n ω -
        ∫ y, f y ∂(vecLaw (p : EuclideanSpace ℝ E)) =
      ∑ x, f x * (((refresh c h0 h1).state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) x -
        (p : EuclideanSpace ℝ E) x) := by
  have h2 : (refreshSteps h0 h1 ha).opinion (vecLaw (q₀ : EuclideanSpace ℝ E)) n
      (samplePrefix n ω) =
        vecLaw ((refresh c h0 h1).state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) := by
    rw [← opinion_refresh]
    rfl
  rw [StepWeights.sampleMean, h2, integral_vecLaw, integral_vecLaw, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

omit [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] h0 h1 in
theorem exists_abs_le (f : E → ℝ) : ∃ B, ∀ y, |f y| ≤ B :=
  ⟨∑ y, |f y|, fun y => single_le_sum (f := fun y => |f y|) (fun _ _ => abs_nonneg _) (mem_univ y)⟩

omit [DecidableEq E] h0 h1 in
theorem featureVariance_vecLaw (p : openSimplex E) (f : E → ℝ) :
    featureVariance (vecLaw (p : EuclideanSpace ℝ E)) f = Var[f; vecLaw (p : EuclideanSpace ℝ E)] :=
  featureVariance_eq_variance MemLp.of_discrete



theorem refresh_sampling_limit (ha : 0 < a) (hc : 1 / 2 < c) (q₀ p : openSimplex E) (f : E → ℝ) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n * ∑ x, f x *
        (((refresh c h0 h1).state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) x -
          (p : EuclideanSpace ℝ E) x)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
      (gaussianReal 0 (c ^ 2 / (2 * c - 1) * Var[f; vecLaw (p : EuclideanSpace ℝ E)]).toNNReal) := by
  obtain ⟨B, hB⟩ := exists_abs_le f
  have hf : Measurable f := measurable_of_countable f
  have hτ : 0 ≤ c ^ 2 / (2 * c - 1) := div_nonneg (sq_nonneg c) (by linarith)
  have hi (n : ℕ) := (refreshSteps h0 h1 ha).isProbabilityMeasure_rescaledLaw
    (vecLaw (q₀ : EuclideanSpace ℝ E)) (vecLaw (p : EuclideanSpace ℝ E)) √n hf n
  have h2 := StepWeights.gain_sampling_limit (w := refreshSteps h0 h1 ha)
    (Q₀ := vecLaw (q₀ : EuclideanSpace ℝ E)) (P := vecLaw (p : EuclideanSpace ℝ E)) ha hc
    (refreshSteps_apply h0 h1 ha) hf hB (τ := (c ^ 2 / (2 * c - 1)).toNNReal)
    (v := Var[f; vecLaw (p : EuclideanSpace ℝ E)].toNNReal) (Real.coe_toNNReal _ hτ)
    (by rw [Real.coe_toNNReal _ (variance_nonneg _ _), featureVariance_vecLaw])
  have h3 (n : ℕ) : (refreshSteps h0 h1 ha).rescaledLaw (vecLaw (q₀ : EuclideanSpace ℝ E))
      (vecLaw (p : EuclideanSpace ℝ E)) √n f n =
        (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).map fun ω => √n *
          ∑ x, f x * (((refresh c h0 h1).state ha q₀ n (samplePrefix n ω) :
            EuclideanSpace ℝ E) x - (p : EuclideanSpace ℝ E) x) := by
    rw [StepWeights.rescaledLaw]
    simp only [sampleMean_refresh]
  refine ⟨fun n => ?_, aemeasurable_id, ?_⟩
  · refine Measurable.aemeasurable ?_
    exact (measurable_of_countable fun z : Fin n → E => √n * ∑ x, f x *
      (((refresh c h0 h1).state ha q₀ n z : EuclideanSpace ℝ E) x -
        (p : EuclideanSpace ℝ E) x)).comp (measurable_samplePrefix n)
  · simp only [Measure.map_id, Real.toNNReal_mul hτ]
    simpa only [h3] using h2




theorem refresh_coverage [Nonempty E] (ha : 0 < a) (hc : 1 / 2 < c) (q₀ p : openSimplex E) {f : E → ℝ}
    (hf : ∃ x y, f x ≠ f y) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
      {ω | ∑ x, f x * (p : EuclideanSpace ℝ E) x ∈ equalTailed
        (((refresh c h0 h1).rule ha q₀).terminalLaw f n (samplePrefix n ω)) α}) atTop
      (𝓝 (limitCoverage α (2 * c - 1))) := by
  obtain ⟨B, hB⟩ := exists_abs_le f
  have h2 := StepWeights.gain_coverage (w := refreshSteps h0 h1 ha)
    (Q₀ := vecLaw (q₀ : EuclideanSpace ℝ E)) (P := vecLaw (p : EuclideanSpace ℝ E)) ha hc
    (refreshSteps_apply h0 h1 ha) (measurable_of_countable f) hB
    (by rw [featureVariance_vecLaw]; exact variance_vecLaw_pos p hf) hα
  refine h2.congr fun n => ?_
  rw [StepWeights.coverage, integral_vecLaw]
  simp only [terminalLaw_refresh]

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] h0 in
include h1 in
 
theorem refresh_coverage_lt_iff (hc : 1 / 2 < c) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    limitCoverage α (2 * c - 1) ≤ 1 - α ∧ (limitCoverage α (2 * c - 1) < 1 - α ↔ c < 1) := by
  refine ⟨limitCoverage_le hα (by linarith) (by linarith), ?_⟩
  rw [limitCoverage_lt_iff hα (by linarith)]
  constructor <;> intro h <;> linarith

omit [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] h0 h1 in
 
theorem refresh_coverage_three_quarters :
    |limitCoverage (1 / 20) (2 * (3 / 4) - 1) - 0.8342| < 0.00005 :=
  StepWeights.three_quarters_limit

end Limits

end CovarianceLoss.PersistentCoverage
