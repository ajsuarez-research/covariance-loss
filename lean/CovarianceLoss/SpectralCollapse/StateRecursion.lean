import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import CovarianceLoss.SpectralCollapse.FiniteState












namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Finset CovarianceLoss.GaussianInterval

universe u

section Vectors

variable {E : Type*} [Fintype E]

 
noncomputable def l1 : Seminorm ℝ (EuclideanSpace ℝ E) :=
  Seminorm.of (fun v => ∑ y, |v y|)
    (fun u v => by
      rw [← sum_add_distrib]
      exact sum_le_sum fun y _ => abs_add_le _ _)
    (fun c v => by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs])

theorem l1_apply (v : EuclideanSpace ℝ E) : l1 v = ∑ y, |v y| :=
  rfl

theorem l1_le_sqrt_card_mul_norm (v : EuclideanSpace ℝ E) :
    l1 v ≤ √(Fintype.card E) * ‖v‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (Nat.cast_nonneg _), l1_apply]
  refine Real.le_sqrt_of_sq_le ?_
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset E)) (f := fun y => |v y|)
  simpa only [Real.norm_eq_abs, card_univ] using h

theorem norm_le_l1 (v : EuclideanSpace ℝ E) : ‖v‖ ≤ l1 v := by
  rw [EuclideanSpace.norm_eq, l1_apply]
  refine Real.sqrt_le_iff.2 ⟨sum_nonneg fun y _ => abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  exact sum_sq_le_sq_sum_of_nonneg fun y _ => abs_nonneg _

 
noncomputable def pairing (v : EuclideanSpace ℝ E) (g : E → ℂ) : ℂ :=
  ∑ y, (v y : ℂ) * g y

theorem pairing_add_left (u v : EuclideanSpace ℝ E) (g : E → ℂ) :
    pairing (u + v) g = pairing u g + pairing v g := by
  simp only [pairing, PiLp.add_apply, Complex.ofReal_add, add_mul, sum_add_distrib]

theorem pairing_sub_left (u v : EuclideanSpace ℝ E) (g : E → ℂ) :
    pairing (u - v) g = pairing u g - pairing v g := by
  simp only [pairing, PiLp.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

theorem pairing_smul_left (c : ℝ) (v : EuclideanSpace ℝ E) (g : E → ℂ) :
    pairing (c • v) g = c * pairing v g := by
  simp only [pairing, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_sum, mul_assoc]

theorem pairing_add_right (v : EuclideanSpace ℝ E) (g h : E → ℂ) :
    pairing v (fun y => g y + h y) = pairing v g + pairing v h := by
  simp only [pairing, mul_add, sum_add_distrib]

theorem pairing_mul_right (v : EuclideanSpace ℝ E) (c : ℂ) (g : E → ℂ) :
    pairing v (fun y => c * g y) = c * pairing v g := by
  simp only [pairing, mul_sum]
  exact sum_congr rfl fun y _ => by ring

theorem pairing_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → EuclideanSpace ℝ E)
    (g : E → ℂ) : pairing (∑ i ∈ s, c i • v i) g = ∑ i ∈ s, (c i : ℂ) * pairing (v i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairing]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, pairing_add_left, pairing_smul_left, ih]

theorem norm_pairing_le (v : EuclideanSpace ℝ E) {g : E → ℂ} {c : ℝ} (hg : ∀ y, ‖g y‖ ≤ c) :
    ‖pairing v g‖ ≤ l1 v * c := by
  rw [l1_apply, sum_mul]
  refine norm_sum_le_of_le _ fun y _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hg y) (abs_nonneg _)

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem l1_massVec (μ : Measure E) [IsProbabilityMeasure μ] : l1 (massVec μ) = 1 := by
  rw [l1_apply, ← sum_massVec μ]
  exact sum_congr rfl fun y _ => abs_of_nonneg (massVec_nonneg μ y)

 
theorem pairing_massVec (μ : Measure E) [IsProbabilityMeasure μ] (g : E → ℂ) :
    pairing (massVec μ) g = ∫ y, g y ∂μ := by
  rw [integral_eq_sum_massVec]
  rfl

end Vectors

section Recursion

variable {E : Type u} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E] {a : ℝ}
  (R : HarmonicRule E a) (P : Measure E)

 
noncomputable def pull (n : ℕ) (x : Fin n → E) (v : EuclideanSpace ℝ E) : EuclideanSpace ℝ E :=
  ∑ y, v y • R.kernelRow n x y

 
theorem l1_pull_le (n : ℕ) (x : Fin n → E) (v : EuclideanSpace ℝ E) :
    l1 (pull R n x v) ≤ l1 v := by
  calc l1 (pull R n x v) ≤ ∑ y, l1 (v y • R.kernelRow n x y) := map_sum_le_sum _ _ _
    _ = l1 v := by
        rw [l1_apply]
        refine sum_congr rfl fun y _ => ?_
        rw [map_smul_eq_mul, HarmonicRule.kernelRow, l1_massVec, mul_one, Real.norm_eq_abs]

 
theorem pull_stateVec (n : ℕ) (x : Fin n → E) : pull R n x (R.stateVec n x) = R.stateVec n x := by
  ext j
  rw [← R.sum_stateVec_mul_kernelMatrix n x j, pull]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

omit [MeasurableSingletonClass E] in
theorem pull_sub (n : ℕ) (x : Fin n → E) (u v : EuclideanSpace ℝ E) :
    pull R n x (u - v) = pull R n x u - pull R n x v := by
  simp only [pull, PiLp.sub_apply, sub_smul, sum_sub_distrib]

 
noncomputable def smoothed (n : ℕ) (x : Fin n → E) (g : E → ℂ) (y : E) : ℂ :=
  pairing (R.kernelRow n x y) g

omit [MeasurableSingletonClass E] in
theorem smoothed_eq_sum (n : ℕ) (x : Fin n → E) (g : E → ℂ) (y : E) :
    smoothed R n x g y = ∑ z, (R.kernelMatrix n x y z : ℂ) * g z :=
  rfl

theorem smoothed_eq_integral (n : ℕ) (x : Fin n → E) (g : E → ℂ) (y : E) :
    smoothed R n x g y = ∫ z, g z ∂(R.smoothing n (x, y)) :=
  pairing_massVec _ g

omit [MeasurableSingletonClass E] in
theorem pairing_pull (n : ℕ) (x : Fin n → E) (v : EuclideanSpace ℝ E) (g : E → ℂ) :
    pairing (pull R n x v) g = pairing v (smoothed R n x g) :=
  pairing_sum_smul _ _ _ _

 
noncomputable def defect (lam : ℂ) (f : E → ℂ) (n : ℕ) (x : Fin n → E) (y : E) : ℂ :=
  smoothed R n x f y - lam * f y

 
noncomputable def deviation (n : ℕ) (x : Fin n → E) : EuclideanSpace ℝ E :=
  R.stateVec n x - massVec P



theorem deviation_snoc (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E) (y : E) :
    deviation R P (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      deviation R P n x + (a + n + 1)⁻¹ • (R.kernelRow n x y - pull R n x (massVec P)) -
        (a + n + 1)⁻¹ • pull R n x (deviation R P n x) := by
  rw [deviation, R.stateVec_snoc ha, deviation, pull_sub, pull_stateVec]
  module

variable [IsProbabilityMeasure P]

 
theorem pairing_deviation_snoc (ha : 0 ≤ a) (lam : ℂ) (f : E → ℂ) (n : ℕ) (x : Fin n → E) (y : E) :
    pairing (deviation R P (n + 1) (Fin.snoc (α := fun _ => E) x y)) f =
      (1 - lam * ((a + n + 1)⁻¹ : ℝ)) * pairing (deviation R P n x) f +
        ((a + n + 1)⁻¹ : ℝ) * (lam * (f y - ∫ z, f z ∂P) +
          (defect R lam f n x y - ∫ z, defect R lam f n x z ∂P) -
            pairing (deviation R P n x) (defect R lam f n x)) := by
  have h1 : smoothed R n x f = fun z => lam * f z + defect R lam f n x z := by
    funext z
    rw [defect]
    ring
  have h2 : pairing (R.kernelRow n x y) f = lam * f y + defect R lam f n x y := congrFun h1 y
  rw [deviation_snoc R P ha, pairing_sub_left, pairing_add_left, pairing_smul_left,
    pairing_smul_left, pairing_sub_left, pairing_pull, pairing_pull, h2, h1, pairing_add_right,
    pairing_add_right, pairing_mul_right, pairing_mul_right, pairing_massVec, pairing_massVec]
  ring

end Recursion

end CovarianceLoss.SpectralCollapse
