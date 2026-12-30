import Mathlib.Analysis.Matrix.MeasurableSpace
import CovarianceLoss.SpectralCollapse.FiniteState











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

universe u

 
def openSimplex (E : Type*) [Fintype E] : Set (EuclideanSpace ℝ E) :=
  {q | (∀ i, 0 < q i) ∧ ∑ i, q i = 1}

section VectorLaw

variable {E : Type*} [MeasurableSpace E] [Fintype E]

 
noncomputable def vecLaw (v : EuclideanSpace ℝ E) : Measure E :=
  ∑ j, ENNReal.ofReal (v j) • Measure.dirac j

variable [MeasurableSingletonClass E]

theorem vecLaw_singleton (v : EuclideanSpace ℝ E) (j : E) :
    vecLaw v {j} = ENNReal.ofReal (v j) := by
  classical
  rw [vecLaw, _root_.sum_apply]
  simp only [smul_apply, Measure.dirac_apply, smul_eq_mul]
  rw [sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

instance isFiniteMeasure_vecLaw (v : EuclideanSpace ℝ E) : IsFiniteMeasure (vecLaw v) := by
  refine ⟨?_⟩
  rw [vecLaw, _root_.sum_apply]
  simp [ENNReal.sum_lt_top]

theorem massVec_vecLaw {v : EuclideanSpace ℝ E} (hv : ∀ j, 0 ≤ v j) : massVec (vecLaw v) = v := by
  ext j
  rw [massVec_apply, measureReal_def, vecLaw_singleton, ENNReal.toReal_ofReal (hv j)]

omit [MeasurableSingletonClass E] in
theorem isProbabilityMeasure_vecLaw {v : EuclideanSpace ℝ E} (hv : ∀ j, 0 ≤ v j)
    (h1 : ∑ j, v j = 1) : IsProbabilityMeasure (vecLaw v) := by
  refine ⟨?_⟩
  rw [vecLaw, _root_.sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hv j, h1, ENNReal.ofReal_one]

instance isProbabilityMeasure_vecLaw_openSimplex (q : openSimplex E) :
    IsProbabilityMeasure (vecLaw (q : EuclideanSpace ℝ E)) :=
  isProbabilityMeasure_vecLaw (fun j => (q.2.1 j).le) q.2.2

end VectorLaw



structure PersistentSmoother (E : Type u) [Fintype E] [DecidableEq E] where
   
  kernel : openSimplex E → Matrix E E ℝ
  measurable_kernel : Measurable kernel
  rowStochastic : ∀ q, kernel q ∈ rowStochastic ℝ E
  invariant : ∀ q, (kernel q)ᵀ *ᵥ (q : EuclideanSpace ℝ E) = (q : EuclideanSpace ℝ E)

namespace PersistentSmoother

variable {E : Type u} [Fintype E] [DecidableEq E] (S : PersistentSmoother E) {a : ℝ}

 
noncomputable def row (q : openSimplex E) (y : E) : EuclideanSpace ℝ E :=
  WithLp.toLp 2 ((S.kernel q)ᵀ *ᵥ Pi.single y 1)

theorem row_apply (q : openSimplex E) (y j : E) : S.row q y j = S.kernel q y j := by
  simp [row]

theorem row_nonneg (q : openSimplex E) (y j : E) : 0 ≤ S.row q y j := by
  rw [row_apply]
  exact nonneg_of_mem_rowStochastic (S.rowStochastic q)

theorem sum_row (q : openSimplex E) (y : E) : ∑ j, S.row q y j = 1 := by
  simp only [row_apply]
  exact sum_row_of_mem_rowStochastic (S.rowStochastic q) y

 
noncomputable def step (a : ℝ) (n : ℕ) (q : openSimplex E) (y : E) : EuclideanSpace ℝ E :=
  (q : EuclideanSpace ℝ E) + (a + n + 1)⁻¹ • (S.row q y - q)

theorem step_mem (ha : 0 < a) (n : ℕ) (q : openSimplex E) (y : E) :
    S.step a n q y ∈ openSimplex E := by
  have h1 : (0 : ℝ) < a + n + 1 := by positivity
  have h2 : (a + n + 1)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h3 : (0 : ℝ) < (a + n + 1)⁻¹ := inv_pos.2 h1
  constructor
  · intro i
    have h4 := mul_pos (sub_pos.2 h2) (q.2.1 i)
    have h5 := mul_nonneg h3.le (S.row_nonneg q y i)
    simp only [step, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linarith
  · simp only [step, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, S.sum_row, q.2.2, sub_self, mul_zero, add_zero]



noncomputable def state (ha : 0 < a) (q₀ : openSimplex E) :
    (n : ℕ) → (Fin n → E) → openSimplex E
  | 0, _ => q₀
  | n + 1, x => ⟨S.step a n (state ha q₀ n (Fin.init x)) (x (Fin.last n)), S.step_mem ha n _ _⟩

theorem state_snoc (ha : 0 < a) (q₀ : openSimplex E) (n : ℕ) (x : Fin n → E) (y : E) :
    (S.state ha q₀ (n + 1) (Fin.snoc (α := fun _ => E) x y) : EuclideanSpace ℝ E) =
      S.step a n (S.state ha q₀ n x) y := by
  simp [state]

variable [MeasurableSpace E] [MeasurableSingletonClass E]

instance isProbabilityMeasure_vecLaw_row (q : openSimplex E) (y : E) :
    IsProbabilityMeasure (vecLaw (S.row q y)) :=
  isProbabilityMeasure_vecLaw (S.row_nonneg q y) (S.sum_row q y)

 
noncomputable def rule (ha : 0 < a) (q₀ : openSimplex E) : HarmonicRule E a where
  opinion n := Kernel.ofFunOfCountable fun x => vecLaw (S.state ha q₀ n x : EuclideanSpace ℝ E)
  smoothing n := Kernel.ofFunOfCountable fun z => vecLaw (S.row (S.state ha q₀ n z.1) z.2)
  markov_opinion n := ⟨fun x => isProbabilityMeasure_vecLaw_openSimplex _⟩
  markov_smoothing n := ⟨fun z => S.isProbabilityMeasure_vecLaw_row _ _⟩
  invariant n x := by
    set q := S.state ha q₀ n x with hq
    refine Measure.ext_of_singleton fun j => ?_
    rw [Measure.bind_apply (measurableSet_singleton j) (Kernel.aemeasurable _)]
    change ∫⁻ i, vecLaw (S.row q i) {j} ∂(vecLaw (q : EuclideanSpace ℝ E)) =
      vecLaw (q : EuclideanSpace ℝ E) {j}
    simp only [vecLaw_singleton]
    rw [lintegral_fintype]
    simp only [vecLaw_singleton]
    have h1 : ∑ i, S.row q i j * (q : EuclideanSpace ℝ E) i = (q : EuclideanSpace ℝ E) j := by
      have h := congrFun (S.invariant q) j
      simp only [mulVec, dotProduct, transpose_apply] at h
      simpa only [row_apply] using h
    rw [← h1, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (S.row_nonneg q i j) (q.2.1 i).le]
    exact sum_congr rfl fun i _ => (ENNReal.ofReal_mul (S.row_nonneg q i j)).symm
  update n x y := by
    set q := S.state ha q₀ n x with hq
    have h1 : (0 : ℝ) < a + n + 1 := by positivity
    have h2 : (a + n + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine Measure.ext_of_singleton fun j => ?_
    change vecLaw (S.state ha q₀ (n + 1) (Fin.snoc (α := fun _ => E) x y) : EuclideanSpace ℝ E) {j} =
      (ENNReal.ofReal (1 - (a + n + 1)⁻¹) • vecLaw (q : EuclideanSpace ℝ E) +
        ENNReal.ofReal (a + n + 1)⁻¹ • vecLaw (S.row q y)) {j}
    rw [add_apply, smul_apply, smul_apply, vecLaw_singleton, vecLaw_singleton, vecLaw_singleton,
      state_snoc, ← hq, smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (mul_nonneg (by linarith) (q.2.1 j).le) (mul_nonneg (by positivity) (S.row_nonneg q y j))]
    congr 1
    simp only [step, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring

 
theorem stateVec_rule (ha : 0 < a) (q₀ : openSimplex E) (n : ℕ) (x : Fin n → E) :
    (S.rule ha q₀).stateVec n x = S.state ha q₀ n x :=
  massVec_vecLaw fun j => ((S.state ha q₀ n x).2.1 j).le

 
theorem kernelMatrix_rule (ha : 0 < a) (q₀ : openSimplex E) (n : ℕ) (x : Fin n → E) :
    (S.rule ha q₀).kernelMatrix n x = S.kernel (S.state ha q₀ n x) := by
  ext i j
  have h1 := congrArg (fun v : EuclideanSpace ℝ E => v j)
    (massVec_vecLaw (S.row_nonneg (S.state ha q₀ n x) i))
  exact h1.trans (S.row_apply _ i j)

end PersistentSmoother

end CovarianceLoss.GaussianInterval
