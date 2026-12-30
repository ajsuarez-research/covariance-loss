import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import CovarianceLoss.SpectralCollapse.TangentEigenvalue











namespace CovarianceLoss.PersistentCoverage

open Finset Matrix
open CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open scoped ComplexConjugate

section Chains

variable {E : Type*} [Fintype E] [DecidableEq E] {A B K : Matrix E E ℝ}

theorem exists_pow_pos_of_transGen (hA : ∀ i j, 0 ≤ A i j) {i j : E}
    (h : Relation.TransGen (fun i j => 0 < A i j) i j) : ∃ k > 0, 0 < (A ^ k) i j := by
  induction h with
  | single h => exact ⟨1, one_pos, by simpa using h⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, -, hk⟩ := ih
    refine ⟨k + 1, k.succ_pos, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    exact sum_pos' (fun l _ => mul_nonneg (pow_apply_nonneg hA k i l) (hA l c))
      ⟨b, mem_univ b, mul_pos hk hbc⟩

theorem transGen_of_pow_pos (hA : ∀ i j, 0 ≤ A i j) {k : ℕ} {i j : E} (h : 0 < (A ^ (k + 1)) i j) :
    Relation.TransGen (fun i j => 0 < A i j) i j := by
  induction k generalizing j with
  | zero => exact Relation.TransGen.single (by simpa using h)
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := exists_lt_of_sum_lt
      (show ∑ l : E, (0 : ℝ) < ∑ l, (A ^ (k + 1)) i l * A l j by simpa using h)
    have h1 : 0 < (A ^ (k + 1)) i l :=
      lt_of_le_of_ne (pow_apply_nonneg hA _ i l) fun h0 => by simp [← h0] at hl
    have h2 : 0 < A l j := lt_of_le_of_ne (hA l j) fun h0 => by simp [← h0] at hl
    exact (ih h1).tail h2



theorem isIrreducible_iff_transGen (hA : ∀ i j, 0 ≤ A i j) :
    A.IsIrreducible ↔ ∀ i j, Relation.TransGen (fun i j => 0 < A i j) i j := by
  rw [isIrreducible_iff_exists_pow_pos hA]
  refine ⟨fun h i j => ?_, fun h i j => exists_pow_pos_of_transGen hA (h i j)⟩
  obtain ⟨k, hk, hk'⟩ := h i j
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact transGen_of_pow_pos hA hk'

 
theorem isIrreducible_of_pos (hA : A.IsIrreducible) (hB : ∀ i j, 0 ≤ B i j)
    (h : ∀ i j, 0 < A i j → 0 < B i j) : B.IsIrreducible :=
  (isIrreducible_iff_transGen hB).2 fun i j =>
    Relation.TransGen.mono h _ _ ((isIrreducible_iff_transGen hA.nonneg).1 hA i j)

 
theorem IsIrreducible.induction (hA : A.IsIrreducible) {q : E → Prop} {i : E} (hi : q i)
    (h : ∀ i j, 0 < A i j → q i → q j) (j : E) : q j := by
  have h1 := (isIrreducible_iff_transGen hA.nonneg).1 hA i j
  induction h1 with
  | single h2 => exact h _ _ h2 hi
  | tail _ h2 ih => exact h _ _ h2 ih



theorem mulVec_eq_self_iff (hK : K ∈ rowStochastic ℝ E) (hirr : K.IsIrreducible) (f : E → ℝ) :
    K *ᵥ f = f ↔ ∀ i j, f i = f j := by
  constructor
  · intro h i j
    have : Nonempty E := ⟨i⟩
    suffices hmax : ∃ i₀, ∀ j, f j = f i₀ by
      obtain ⟨i₀, h0⟩ := hmax
      exact (h0 i).trans (h0 j).symm
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max f
    refine ⟨i₀, IsIrreducible.induction hirr (q := fun j => f j = f i₀) rfl fun i j hij hi => ?_⟩
    have h1 : ∑ l, K i l * (f i₀ - f l) = 0 := by
      have h2 := congrFun h i
      simp only [mulVec, dotProduct] at h2
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_row_of_mem_rowStochastic hK i, one_mul, h2,
        hi, sub_self]
    have h3 := (sum_eq_zero_iff_of_nonneg fun l _ =>
      mul_nonneg (nonneg_of_mem_rowStochastic hK) (sub_nonneg.2 (hi₀ l))).1 h1 j (mem_univ j)
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 hij.ne'
    · linarith
  · intro h
    funext i
    simp only [mulVec, dotProduct]
    rw [sum_congr rfl fun j _ => by rw [h j i], ← sum_mul, sum_row_of_mem_rowStochastic hK i, one_mul]

end Chains

section Reversible

variable {E : Type*} [Fintype E] [DecidableEq E] {K : Matrix E E ℝ} {q : openSimplex E} {lam : ℂ}




theorem exists_dirichlet_eq (hK : K ∈ rowStochastic ℝ E)
    (hrev : ∀ i j, (q : EuclideanSpace ℝ E) i * K i j = (q : EuclideanSpace ℝ E) j * K j i)
    (h : IsTangentEigenvalue K lam) :
    ∃ f : E → ℂ, f ≠ 0 ∧ ∑ i, ((q : EuclideanSpace ℝ E) i : ℂ) * f i = 0 ∧
      (1 - lam) * ((∑ i, (q : EuclideanSpace ℝ E) i * ‖f i‖ ^ 2 : ℝ) : ℂ) =
        ((1 / 2 * ∑ i, ∑ j, (q : EuclideanSpace ℝ E) i * K i j * ‖f i - f j‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨v, hv, hsum, hKv⟩ := h
  have hq (i : E) : ((q : EuclideanSpace ℝ E) i : ℂ) ≠ 0 := by exact_mod_cast (q.2.1 i).ne'
  have hrev' (i j : E) : ((q : EuclideanSpace ℝ E) i : ℂ) * (K i j : ℂ) =
      ((q : EuclideanSpace ℝ E) j : ℂ) * (K j i : ℂ) := by exact_mod_cast hrev i j
  have hrow (i : E) : ∑ j, (K i j : ℂ) = 1 := by exact_mod_cast sum_row_of_mem_rowStochastic hK i
  set f : E → ℂ := fun i => v i / ((q : EuclideanSpace ℝ E) i : ℂ) with hf
  have hqf (i : E) : ((q : EuclideanSpace ℝ E) i : ℂ) * f i = v i := mul_div_cancel₀ _ (hq i)
  have hKf (i : E) : ∑ j, ((q : EuclideanSpace ℝ E) i : ℂ) * (K i j : ℂ) * f j =
      lam * (((q : EuclideanSpace ℝ E) i : ℂ) * f i) := by
    have h1 := congrFun hKv i
    simp only [mulVec, dotProduct, transpose_apply, map_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [hqf, ← h1]
    refine sum_congr rfl fun j _ => ?_
    rw [hrev' i j, mul_right_comm, hqf, mul_comm]
  refine ⟨f, fun h0 => hv ?_, by simp only [hqf, hsum], ?_⟩
  · funext i
    rw [← hqf i, h0, Pi.zero_apply, mul_zero]
  have hsq (i j : E) : ((‖f i - f j‖ ^ 2 : ℝ) : ℂ) =
      ((‖f i‖ ^ 2 : ℝ) : ℂ) + ((‖f j‖ ^ 2 : ℝ) : ℂ) - conj (f i) * f j - f i * conj (f j) := by
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj', ← Complex.mul_conj', map_sub]
    ring
  have h1 : ∑ i, ∑ j, ((q : EuclideanSpace ℝ E) i : ℂ) * (K i j : ℂ) * ((‖f i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ((q : EuclideanSpace ℝ E) i : ℂ) * ((‖f i‖ ^ 2 : ℝ) : ℂ) := by
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, ← mul_sum, hrow, mul_one]
  have h2 : ∑ i, ∑ j, ((q : EuclideanSpace ℝ E) i : ℂ) * (K i j : ℂ) * ((‖f j‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ((q : EuclideanSpace ℝ E) i : ℂ) * ((‖f i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [hrev' _ i]
    rw [← sum_mul, ← mul_sum, hrow, mul_one]
  have h3 : ∑ i, ∑ j, ((q : EuclideanSpace ℝ E) i : ℂ) * (K i j : ℂ) * (conj (f i) * f j) =
      lam * ∑ i, ((q : EuclideanSpace ℝ E) i : ℂ) * ((‖f i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    calc ∑ j, ((q : EuclideanSpace ℝ E) i : ℂ) * (K i j : ℂ) * (conj (f i) * f j)
        = conj (f i) * ∑ j, ((q : EuclideanSpace ℝ E) i : ℂ) * (K i j : ℂ) * f j := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = _ := by
          rw [hKf]
          push_cast
          rw [← Complex.mul_conj']
          ring
  have h4 : ∑ i, ∑ j, ((q : EuclideanSpace ℝ E) i : ℂ) * (K i j : ℂ) * (f i * conj (f j)) =
      lam * ∑ i, ((q : EuclideanSpace ℝ E) i : ℂ) * ((‖f i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h3, sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hrev' j i]
    ring
  have h5 : ((∑ i, ∑ j, (q : EuclideanSpace ℝ E) i * K i j * ‖f i - f j‖ ^ 2 : ℝ) : ℂ) =
      2 * ((1 - lam) * ∑ i, ((q : EuclideanSpace ℝ E) i : ℂ) * ((‖f i‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, hsq, mul_sub, mul_add, sum_add_distrib,
      sum_sub_distrib, h1, h2, h3, h4]
    ring
  rw [Complex.ofReal_mul, h5, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  push_cast
  ring

omit [DecidableEq E] in
theorem weight_pos {f : E → ℂ} (hf : f ≠ 0) :
    0 < ∑ i, (q : EuclideanSpace ℝ E) i * ‖f i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
  exact sum_pos' (fun j _ => mul_nonneg (q.2.1 j).le (sq_nonneg _))
    ⟨i, mem_univ i, mul_pos (q.2.1 i) (pow_pos (norm_pos_iff.2 hi) 2)⟩




theorem tangentEigenvalue_of_reversible (hK : K ∈ rowStochastic ℝ E)
    (hrev : ∀ i j, (q : EuclideanSpace ℝ E) i * K i j = (q : EuclideanSpace ℝ E) j * K j i)
    (h : IsTangentEigenvalue K lam) :
    lam.im = 0 ∧ lam.re ≤ 1 ∧ (K.IsIrreducible → lam.re < 1) ∧
      ∀ ρ : ℝ, (∀ i, ∑ j ∈ univ.erase i, K i j ≤ ρ) → 1 - 2 * ρ ≤ lam.re := by
  obtain ⟨f, hf, hsum, heq⟩ := exists_dirichlet_eq hK hrev h
  have hN := weight_pos (q := q) hf
  set N : ℝ := ∑ i, (q : EuclideanSpace ℝ E) i * ‖f i‖ ^ 2 with hNdef
  set D : ℝ := ∑ i, ∑ j, (q : EuclideanSpace ℝ E) i * K i j * ‖f i - f j‖ ^ 2 with hD
  have hK0 (i j : E) : 0 ≤ K i j := nonneg_of_mem_rowStochastic hK
  have hterm (i j : E) : 0 ≤ (q : EuclideanSpace ℝ E) i * K i j * ‖f i - f j‖ ^ 2 :=
    mul_nonneg (mul_nonneg (q.2.1 i).le (hK0 i j)) (sq_nonneg _)
  have hD0 : 0 ≤ D := sum_nonneg fun i _ => sum_nonneg fun j _ => hterm i j
  have hre : (1 - lam.re) * N = 1 / 2 * D := by
    have h1 := congrArg Complex.re heq
    simpa [Complex.mul_re] using h1
  have him : lam.im = 0 := by
    have h1 := congrArg Complex.im heq
    have h2 : lam.im * N = 0 := by simpa [Complex.mul_im] using h1
    exact (mul_eq_zero.1 h2).resolve_right hN.ne'
  have hle : lam.re ≤ 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨him, hle, fun hirr => lt_of_le_of_ne hle fun h1 => hf ?_, fun ρ hρ => ?_⟩
  · have hD' : D = 0 := by
      rw [h1, sub_self, zero_mul] at hre
      linarith
    have h2 (i j : E) (hij : 0 < K i j) : f i = f j := by
      have h3 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => hterm i j).1 hD' i
        (mem_univ i)
      have h4 := (sum_eq_zero_iff_of_nonneg fun j _ => hterm i j).1 h3 j (mem_univ j)
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact absurd h5 (mul_pos (q.2.1 i) hij).ne'
      · exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5))
    funext i
    have h3 (j : E) : f j = f i :=
      IsIrreducible.induction hirr (q := fun j => f j = f i) rfl
        (fun k l hkl hk => (h2 k l hkl).symm.trans hk) j
    simp only [h3, ← sum_mul] at hsum
    have h4 : ∑ j, ((q : EuclideanSpace ℝ E) j : ℂ) = 1 := by exact_mod_cast q.2.2
    rwa [h4, one_mul] at hsum
  · have h2 : D ≤ 4 * ρ * N := by
      have h3 (i : E) : ∑ j, (q : EuclideanSpace ℝ E) i * K i j * ‖f i - f j‖ ^ 2 ≤
          2 * ∑ j ∈ univ.erase i, (q : EuclideanSpace ℝ E) i * K i j * ‖f i‖ ^ 2 +
            2 * ∑ j ∈ univ.erase i, (q : EuclideanSpace ℝ E) j * K j i * ‖f j‖ ^ 2 := by
        rw [← add_sum_erase univ _ (mem_univ i), sub_self, norm_zero, mul_sum, mul_sum,
          ← sum_add_distrib]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
        refine sum_le_sum fun j _ => ?_
        have h4 : ‖f i - f j‖ ^ 2 ≤ 2 * ‖f i‖ ^ 2 + 2 * ‖f j‖ ^ 2 := by
          have h5 := norm_sub_le (f i) (f j)
          have h6 := norm_nonneg (f i - f j)
          nlinarith [sq_nonneg (‖f i‖ - ‖f j‖)]
        rw [← hrev i j]
        nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg (q.2.1 i).le (hK0 i j))]
      have h4 : ∑ i, ∑ j ∈ univ.erase i, (q : EuclideanSpace ℝ E) j * K j i * ‖f j‖ ^ 2 =
          ∑ i, ∑ j ∈ univ.erase i, (q : EuclideanSpace ℝ E) i * K i j * ‖f i‖ ^ 2 :=
        sum_comm' fun i j => by simp [ne_comm]
      have h5 : ∑ i, ∑ j ∈ univ.erase i, (q : EuclideanSpace ℝ E) i * K i j * ‖f i‖ ^ 2 ≤ ρ * N := by
        rw [hNdef, mul_sum]
        refine sum_le_sum fun i _ => ?_
        rw [← sum_mul, ← mul_sum]
        nlinarith [mul_le_mul_of_nonneg_left (hρ i)
          (mul_nonneg (q.2.1 i).le (sq_nonneg ‖f i‖))]
      calc D ≤ ∑ i, (2 * ∑ j ∈ univ.erase i, (q : EuclideanSpace ℝ E) i * K i j * ‖f i‖ ^ 2 +
            2 * ∑ j ∈ univ.erase i, (q : EuclideanSpace ℝ E) j * K j i * ‖f j‖ ^ 2) :=
            sum_le_sum fun i _ => h3 i
        _ ≤ 4 * ρ * N := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum, h4]
            linarith
    nlinarith

end Reversible

end CovarianceLoss.PersistentCoverage
