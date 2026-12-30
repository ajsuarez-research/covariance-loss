import Mathlib.LinearAlgebra.Matrix.Stochastic
import CovarianceLoss.GaussianInterval.HarmonicRule
import CovarianceLoss.GaussianInterval.PrefixMartingale












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

universe u

section MassVector

variable {E : Type*} [MeasurableSpace E]

 
noncomputable def massVec (μ : Measure E) : EuclideanSpace ℝ E :=
  WithLp.toLp 2 fun j => μ.real {j}

@[simp]
theorem massVec_apply (μ : Measure E) (j : E) : massVec μ j = μ.real {j} :=
  rfl

theorem massVec_nonneg (μ : Measure E) (j : E) : 0 ≤ massVec μ j :=
  measureReal_nonneg

variable [Fintype E]

 
theorem eq_of_massVec_eq {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : massVec μ = massVec ν) : μ = ν := by
  refine Measure.ext_of_singleton fun j => ?_
  have h1 : μ.real {j} = ν.real {j} := by
    rw [← massVec_apply, h, massVec_apply]
  exact (measureReal_eq_measureReal_iff).1 h1

variable [MeasurableSingletonClass E]

 
theorem integral_eq_sum_massVec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (μ : Measure E) [IsFiniteMeasure μ] (f : E → F) :
    ∫ y, f y ∂μ = ∑ j, massVec μ j • f j := by
  rw [integral_fintype (Integrable.of_finite)]
  rfl

theorem sum_massVec (μ : Measure E) [IsProbabilityMeasure μ] : ∑ j, massVec μ j = 1 := by
  have h := (integral_eq_sum_massVec μ fun _ => (1 : ℝ)).symm
  rw [integral_const, probReal_univ, one_smul] at h
  simpa only [smul_eq_mul, mul_one] using h

 
theorem massVec_eq_integral [DecidableEq E] (μ : Measure E) [IsProbabilityMeasure μ] :
    massVec μ = ∫ y, EuclideanSpace.single y (1 : ℝ) ∂μ := by
  rw [integral_eq_sum_massVec]
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

 
theorem norm_massVec_le_one (μ : Measure E) [IsProbabilityMeasure μ] : ‖massVec μ‖ ≤ 1 := by
  classical
  rw [massVec_eq_integral]
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun y => ?_)).trans ?_ <;> simp

end MassVector

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)

 
noncomputable def stateVec (n : ℕ) (x : Fin n → E) : EuclideanSpace ℝ E :=
  massVec (R.opinion n x)

 
noncomputable def kernelMatrix (n : ℕ) (x : Fin n → E) : Matrix E E ℝ := fun i j =>
  (R.smoothing n (x, i)).real {j}

 
noncomputable def kernelRow (n : ℕ) (x : Fin n → E) (y : E) : EuclideanSpace ℝ E :=
  massVec (R.smoothing n (x, y))

theorem stateVec_apply (n : ℕ) (x : Fin n → E) (j : E) :
    R.stateVec n x j = (R.opinion n x).real {j} :=
  rfl

theorem kernelRow_apply (n : ℕ) (x : Fin n → E) (y j : E) :
    R.kernelRow n x y j = R.kernelMatrix n x y j :=
  rfl

theorem stateVec_nonneg (n : ℕ) (x : Fin n → E) (j : E) : 0 ≤ R.stateVec n x j :=
  measureReal_nonneg

 
theorem stateVec_snoc (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E) (y : E) :
    R.stateVec (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      R.stateVec n x + (a + n + 1)⁻¹ • (R.kernelRow n x y - R.stateVec n x) := by
  have h1 : (0 : ℝ) < a + n + 1 := by positivity
  have h2 : (a + n + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  ext j
  have h3 : (R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y)).real {j} =
      (1 - (a + n + 1)⁻¹) * (R.opinion n x).real {j} +
        (a + n + 1)⁻¹ * (R.smoothing n (x, y)).real {j} := by
    rw [R.update, measureReal_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [stateVec_apply, h3, stateVec_apply, kernelRow, massVec_apply]
  ring

 
theorem mul_stateVec_le_mul_stateVec_snoc (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E) (y j : E) :
    (a + n) * R.stateVec n x j ≤
      (a + n + 1) * R.stateVec (n + 1) (Fin.snoc (α := fun _ => E) x y) j := by
  have h1 : (0 : ℝ) < a + n + 1 := by positivity
  have h2 : (0 : ℝ) ≤ R.kernelRow n x y j := measureReal_nonneg
  have h3 : (a + n + 1) * R.stateVec (n + 1) (Fin.snoc (α := fun _ => E) x y) j =
      (a + n) * R.stateVec n x j + R.kernelRow n x y j := by
    rw [R.stateVec_snoc ha]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring
  linarith



theorem monotone_mul_stateVec (ha : 0 ≤ a) (ω : ℕ → E) (j : E) :
    Monotone fun n : ℕ => (a + n) * R.stateVec n (samplePrefix n ω) j := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [samplePrefix_succ, Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact R.mul_stateVec_le_mul_stateVec_snoc ha n _ _ j

variable [Fintype E] [MeasurableSingletonClass E]

theorem sum_stateVec (n : ℕ) (x : Fin n → E) : ∑ j, R.stateVec n x j = 1 :=
  sum_massVec _

theorem norm_kernelRow_le_one (n : ℕ) (x : Fin n → E) (y : E) : ‖R.kernelRow n x y‖ ≤ 1 :=
  norm_massVec_le_one _

 
theorem kernelMatrix_mem_rowStochastic [DecidableEq E] (n : ℕ) (x : Fin n → E) :
    R.kernelMatrix n x ∈ rowStochastic ℝ E :=
  mem_rowStochastic_iff_sum.2 ⟨fun _ _ => measureReal_nonneg, fun _ => sum_massVec _⟩

 
theorem sum_stateVec_mul_kernelMatrix (n : ℕ) (x : Fin n → E) (j : E) :
    ∑ i, R.stateVec n x i * R.kernelMatrix n x i j = R.stateVec n x j := by
  have h1 : (R.opinion n x).real {j} = ((R.smoothing n).sectR x ∘ₘ R.opinion n x).real {j} := by
    rw [R.invariant]
  have h2 : ((R.smoothing n).sectR x ∘ₘ R.opinion n x).real {j} =
      ∫ i, (R.smoothing n (x, i)).real {j} ∂(R.opinion n x) := by
    rw [measureReal_def, Measure.bind_apply (measurableSet_singleton j) (Kernel.aemeasurable _),
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => measureReal_nonneg)
        ((measurable_of_countable _).aestronglyMeasurable)]
    congr 1
    refine lintegral_congr fun i => ?_
    rw [Kernel.sectR_apply, ofReal_measureReal]
  rw [stateVec_apply, h1, h2, integral_eq_sum_massVec]
  rfl

theorem transpose_kernelMatrix_mulVec (n : ℕ) (x : Fin n → E) :
    (R.kernelMatrix n x)ᵀ *ᵥ (R.stateVec n x) = R.stateVec n x := by
  funext j
  rw [← R.sum_stateVec_mul_kernelMatrix n x j]
  simp only [mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end HarmonicRule

end CovarianceLoss.GaussianInterval
