import Mathlib.Data.Fin.Tuple.Take
import CovarianceLoss.GaussianInterval.DisplacementTest
import CovarianceLoss.Intervention.FeatureOperator
import CovarianceLoss.Intervention.Overlap











namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ}




structure Mixture (R : HarmonicRule E a) where
   
  weight : ∀ i, (Fin i → E) → ℝ
   
  kernel : ∀ i, Kernel ((Fin i → E) × E) E
  markov_kernel : ∀ i, IsMarkovKernel (kernel i)
  measurable_weight : ∀ i, Measurable (weight i)
  weight_nonneg : ∀ i x, 0 ≤ weight i x
  weight_le_one : ∀ i x, weight i x ≤ 1
  invariant : ∀ i x, (kernel i).sectR x ∘ₘ R.opinion i x = R.opinion i x
  smoothing_eq : ∀ i (x : Fin i → E) (y : E), R.smoothing i (x, y) =
    ENNReal.ofReal (1 - weight i x) • Measure.dirac y +
      ENNReal.ofReal (weight i x) • kernel i (x, y)

attribute [instance] Mixture.markov_kernel

section EmpiricalMean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ψ : E → H} {B : ℝ}

theorem stronglyMeasurable_empiricalMean (hΨ : StronglyMeasurable Ψ) (n : ℕ) :
    StronglyMeasurable fun x : Fin n → E => empiricalMean Ψ n x := by
  have h (i : Fin n) : StronglyMeasurable fun x : Fin n → E => Ψ (x i) :=
    hΨ.comp_measurable (measurable_pi_apply i)
  exact (Finset.stronglyMeasurable_fun_sum univ fun i _ => h i).const_smul (n : ℝ)⁻¹

omit [MeasurableSpace E] in
theorem norm_empiricalMean_le (hB : ∀ y, ‖Ψ y‖ ≤ B) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    ‖empiricalMean Ψ n x‖ ≤ B := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [empiricalMean, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ hn0]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hB (x i)).trans_eq ?_)
  simp

end EmpiricalMean

namespace Mixture

variable {R : HarmonicRule E a} (M : Mixture R)

 
def used (n : ℕ) (x : Fin n → E) : ℝ :=
  ∑ i : Fin n, M.weight i (Fin.take (i : ℕ) i.isLt.le x)

 
def WithinBudget (m : ℕ → ℝ) : Prop :=
  ∀ n (x : Fin n → E), M.used n x ≤ m n

theorem used_samplePrefix (n : ℕ) (ω : ℕ → E) :
    M.used n (samplePrefix n ω) = ∑ i ∈ range n, M.weight i (samplePrefix i ω) := by
  rw [used, Finset.sum_range]
  rfl

theorem used_nonneg (n : ℕ) (x : Fin n → E) : 0 ≤ M.used n x :=
  sum_nonneg fun i _ => M.weight_nonneg i _

 
theorem WithinBudget.nonneg [Nonempty E] {M : Mixture R} {m : ℕ → ℝ} (hm : M.WithinBudget m)
    (n : ℕ) : 0 ≤ m n := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Fin n → E))
  exact (M.used_nonneg n x).trans (hm n x)

 
theorem used_le (n : ℕ) (x : Fin n → E) : M.used n x ≤ n := by
  have h := sum_le_sum fun (i : Fin n) (_ : i ∈ univ) =>
    M.weight_le_one i (Fin.take (i : ℕ) i.isLt.le x)
  simpa [used] using h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ψ : E → H} {B : ℝ}

theorem norm_kernel_average_le (hB : ∀ y, ‖Ψ y‖ ≤ B) (n : ℕ) (x : Fin n → E) (y : E) :
    ‖∫ z, Ψ z ∂(M.kernel n (x, y))‖ ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := M.kernel n (x, y)) (ae_of_all _ hB)
  rwa [probReal_univ, mul_one] at h

theorem stronglyMeasurable_kernel_average (hΨ : StronglyMeasurable Ψ) (n : ℕ) (x : Fin n → E) :
    StronglyMeasurable fun y => ∫ z, Ψ z ∂(M.kernel n (x, y)) :=
  (hΨ.integral_kernel (κ := M.kernel n)).comp_measurable measurable_prodMk_left

variable [CompleteSpace H]

 
theorem displacement_eq (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (n : ℕ) (x : Fin n → E)
    (y : E) : R.displacement Ψ n x y =
      M.weight n x • (∫ z, Ψ z ∂(M.kernel n (x, y)) - Ψ y) := by
  have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable Ψ q :=
    Integrable.of_bound hΨ.aestronglyMeasurable B (ae_of_all _ hB)
  rw [HarmonicRule.displacement, M.smoothing_eq,
    integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
      ((hi _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hΨ,
    ENNReal.toReal_ofReal (by linarith [M.weight_le_one n x]),
    ENNReal.toReal_ofReal (M.weight_nonneg n x)]
  module

 
theorem norm_displacement_le (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (n : ℕ)
    (x : Fin n → E) (y : E) : ‖R.displacement Ψ n x y‖ ≤ 2 * B * M.weight n x := by
  rw [M.displacement_eq hΨ hB, norm_smul, Real.norm_of_nonneg (M.weight_nonneg n x), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (M.weight_nonneg n x)
  linarith [norm_sub_le (∫ z, Ψ z ∂(M.kernel n (x, y))) (Ψ y), hB y,
    M.norm_kernel_average_le hB n x y]




structure BoundedOperators (Ψ : E → H) (L : ℝ) where
   
  op : ∀ i, (Fin i → E) → H →L[ℝ] H
  norm_op_le : ∀ i x, ‖op i x‖ ≤ L
  criterion : ∀ i x, OperatorCriterion (fun y => M.kernel i (x, y)) Ψ (op i x)

variable {M} {P : Measure E} [IsProbabilityMeasure P] {L : ℝ}



theorem BoundedOperators.nextMean_displacement (S : M.BoundedOperators Ψ L)
    (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (n : ℕ) (x : Fin n → E) :
    nextMean P (R.displacement Ψ) n x = M.weight n x •
      ((∫ y, Ψ y ∂(R.opinion n x) - ∫ y, Ψ y ∂P) -
        S.op n x (∫ y, Ψ y ∂(R.opinion n x) - ∫ y, Ψ y ∂P)) := by
  have hm := M.stronglyMeasurable_kernel_average hΨ n x
  have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable Ψ q :=
    Integrable.of_bound hΨ.aestronglyMeasurable B (ae_of_all _ hB)
  have hiM (q : Measure E) [IsProbabilityMeasure q] :
      Integrable (fun y => ∫ z, Ψ z ∂(M.kernel n (x, y))) q :=
    Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ (M.norm_kernel_average_le hB n x))
  have h1 := integral_average_sub (M := fun y => M.kernel n (x, y)) (p := P) (q := R.opinion n x)
    (by rw [probReal_univ, probReal_univ]) hΨ hB
    ((operatorCriterion_iff hΨ hB hm).1 (S.criterion n x))
  have h2 : ∫ y, ∫ z, Ψ z ∂(M.kernel n (x, y)) ∂(R.opinion n x) = ∫ y, Ψ y ∂(R.opinion n x) := by
    have h := HilbertCoupling.invariant_average (M.invariant n x) (hi _)
    simpa only [Kernel.sectR_apply] using h
  rw [h2, sub_eq_iff_eq_add] at h1
  rw [nextMean]
  simp_rw [M.displacement_eq hΨ hB]
  rw [integral_smul, integral_sub (hiM P) (hi P), h1,
    ← neg_sub (∫ y, Ψ y ∂(R.opinion n x)) (∫ y, Ψ y ∂P), map_neg]
  congr 1
  abel

 
theorem BoundedOperators.norm_nextMean_displacement_le (S : M.BoundedOperators Ψ L)
    (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (n : ℕ) (x : Fin n → E) :
    ‖nextMean P (R.displacement Ψ) n x‖ ≤
      (1 + L) * M.weight n x * ‖∫ y, Ψ y ∂(R.opinion n x) - ∫ y, Ψ y ∂P‖ := by
  rw [S.nextMean_displacement hΨ hB, norm_smul, Real.norm_of_nonneg (M.weight_nonneg n x)]
  set D := ∫ y, Ψ y ∂(R.opinion n x) - ∫ y, Ψ y ∂P
  have h1 : ‖D - S.op n x D‖ ≤ (1 + L) * ‖D‖ := by
    have h2 := (S.op n x).le_of_opNorm_le (S.norm_op_le n x) D
    linarith [norm_sub_le D (S.op n x D)]
  calc M.weight n x * ‖D - S.op n x D‖ ≤ M.weight n x * ((1 + L) * ‖D‖) :=
        mul_le_mul_of_nonneg_left h1 (M.weight_nonneg n x)
    _ = _ := by ring

end Mixture

end CovarianceLoss.Intervention
