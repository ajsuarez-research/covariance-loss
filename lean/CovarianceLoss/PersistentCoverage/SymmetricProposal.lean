import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CovarianceLoss.PersistentCoverage.GlobalConsistency
import CovarianceLoss.PersistentCoverage.IrreducibleKernel
import CovarianceLoss.SpectralCollapse.MetropolisRule













namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.GaussianInterval.PersistentSmoother
open scoped Topology

universe u

section Form

variable {E : Type u} [Fintype E] [DecidableEq E]

 
noncomputable def maxOffDiagonal (H : Matrix E E ℝ) : ℝ := ⨆ i, ∑ j ∈ univ.erase i, H i j

theorem offDiagonal_le (H : Matrix E E ℝ) (i : E) :
    ∑ j ∈ univ.erase i, H i j ≤ maxOffDiagonal H :=
  le_ciSup (f := fun i => ∑ j ∈ univ.erase i, H i j) (Set.finite_range _).bddAbove i

 
theorem exists_offDiagonal_eq [Nonempty E] (H : Matrix E E ℝ) :
    ∃ i, ∑ j ∈ univ.erase i, H i j = maxOffDiagonal H :=
  exists_eq_ciSup_of_finite (f := fun i => ∑ j ∈ univ.erase i, H i j)

theorem maxOffDiagonal_nonneg [Nonempty E] {H : Matrix E E ℝ} (h0 : ∀ i j, 0 ≤ H i j) :
    0 ≤ maxOffDiagonal H := by
  obtain ⟨i, hi⟩ := exists_offDiagonal_eq H
  rw [← hi]
  exact sum_nonneg fun j _ => h0 i j




theorem quadraticForm_ge {K : Matrix E E ℝ} {ρ : ℝ} (h0 : ∀ i j, i ≠ j → 0 ≤ K i j)
    (hsum : ∀ i, ∑ j, K i j = 1) (hrow : ∀ i, ∑ j ∈ univ.erase i, K i j ≤ ρ)
    (hcol : ∀ j, ∑ i ∈ univ.erase j, K i j ≤ ρ) (v : E → ℝ) :
    2 * (1 - 2 * ρ) * ∑ i, v i ^ 2 ≤ v ⬝ᵥ ((K + Kᵀ) *ᵥ v) := by
  have h1 : v ⬝ᵥ ((K + Kᵀ) *ᵥ v) = ∑ i, ∑ j, 2 * (K i j * (v i * v j)) := by
    have h2 : v ⬝ᵥ (Kᵀ *ᵥ v) = v ⬝ᵥ (K *ᵥ v) := by
      rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]
    rw [add_mulVec, dotProduct_add, h2, ← two_mul]
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 (i : E) : 2 * (1 - ρ) * v i ^ 2 - ρ * v i ^ 2 - ∑ j ∈ univ.erase i, K i j * v j ^ 2 ≤
      ∑ j, 2 * (K i j * (v i * v j)) := by
    rw [← add_sum_erase univ _ (mem_univ i)]
    have h3 : -(∑ j ∈ univ.erase i, K i j) * v i ^ 2 - ∑ j ∈ univ.erase i, K i j * v j ^ 2 ≤
        ∑ j ∈ univ.erase i, 2 * (K i j * (v i * v j)) := by
      rw [neg_mul, sum_mul, ← sum_neg_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun j hj => ?_
      nlinarith [mul_nonneg (h0 i j (ne_of_mem_erase hj).symm) (sq_nonneg (v i + v j))]
    have h4 : K i i = 1 - ∑ j ∈ univ.erase i, K i j := by
      rw [← hsum i, ← add_sum_erase univ _ (mem_univ i)]
      ring
    have h5 := mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg (v i))
    rw [h4]
    nlinarith
  have h3 : ∑ i, ∑ j ∈ univ.erase i, K i j * v j ^ 2 ≤ ρ * ∑ i, v i ^ 2 := by
    rw [sum_comm' (t' := univ) (s' := fun j => univ.erase j) fun i j => by simp [ne_comm], mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
  rw [h1]
  refine le_trans ?_ (sum_le_sum fun i _ => h2 i)
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  linarith

end Form

section Graph

variable {E : Type u} {H : Matrix E E ℝ}

 
def proposalGraph (H : Matrix E E ℝ) (hsymm : Hᵀ = H) : SimpleGraph E where
  Adj i j := i ≠ j ∧ 0 < H i j
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [← congrFun (congrFun hsymm i) j] at h; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Fintype E] [DecidableEq E]

 
theorem isIrreducible_iff_connected [Nontrivial E] (h0 : ∀ i j, 0 ≤ H i j) (hsymm : Hᵀ = H) :
    H.IsIrreducible ↔ (proposalGraph H hsymm).Connected := by
  rw [isIrreducible_iff_transGen h0]
  constructor
  · intro h
    refine ⟨fun i j => ?_⟩
    have h1 := h i j
    induction h1 with
    | @single b h2 =>
      rcases eq_or_ne i b with rfl | hne
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨hne, h2⟩
    | @tail b c _ h2 ih =>
      rcases eq_or_ne b c with rfl | hne
      · exact ih
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨hne, h2⟩)
  · intro h
    have h1 (i j : E) (hij : i ≠ j) : Relation.TransGen (fun i j => 0 < H i j) i j := by
      have h2 := (SimpleGraph.reachable_iff_reflTransGen i j).1 (h.preconnected i j)
      have h3 : Relation.ReflTransGen (fun i j => 0 < H i j) i j :=
        Relation.ReflTransGen.mono (fun _ _ h4 => h4.2) _ _ h2
      exact (Relation.reflTransGen_iff_eq_or_transGen.1 h3).resolve_left hij.symm
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨k, hk⟩ := exists_ne i
      exact (h1 i k hk.symm).trans (h1 k i hk)
    · exact h1 i j hij

end Graph

section Metropolis

variable {E : Type u} [Fintype E] [DecidableEq E] {H : Matrix E E ℝ}
  (hH : H ∈ Matrix.rowStochastic ℝ E) (hsymm : Hᵀ = H)
include hH

 
theorem le_metropolisMatrix_diag (q : openSimplex E) (i : E) :
    H i i ≤ metropolisMatrix H (q : EuclideanSpace ℝ E) i i := by
  have h1 := sum_row_of_mem_rowStochastic hH i
  rw [← add_sum_erase univ _ (mem_univ i)] at h1
  have h2 : ∑ l ∈ univ.erase i, accepted H (q : EuclideanSpace ℝ E) i l ≤ ∑ l ∈ univ.erase i, H i l :=
    sum_le_sum fun l _ => accepted_le (fun i j => nonneg_of_mem_rowStochastic hH) _ i l
  rw [metropolisMatrix_diag]
  linarith

 
theorem metropolisMatrix_pos (q : openSimplex E) {i j : E} (h : 0 < H i j) :
    0 < metropolisMatrix H (q : EuclideanSpace ℝ E) i j := by
  rcases eq_or_ne i j with rfl | hij
  · exact h.trans_le (le_metropolisMatrix_diag hH q i)
  · rw [metropolisMatrix_of_ne H _ hij]
    exact mul_pos h (lt_min one_pos (div_pos (q.2.1 j) (q.2.1 i)))

 
theorem isIrreducible_metropolisMatrix (hirr : H.IsIrreducible) (q : openSimplex E) :
    (metropolisMatrix H (q : EuclideanSpace ℝ E)).IsIrreducible := by
  refine isIrreducible_of_pos hirr (fun i j => ?_) fun i j => metropolisMatrix_pos hH q
  have h0 (i j : E) : 0 ≤ H i j := nonneg_of_mem_rowStochastic hH
  rcases eq_or_ne i j with rfl | hij
  · exact (h0 i i).trans (le_metropolisMatrix_diag hH q i)
  · rw [metropolisMatrix_of_ne H _ hij]
    exact accepted_nonneg h0 q i j

 
theorem metropolisMatrix_le (q : openSimplex E) {i j : E} (hij : i ≠ j) :
    metropolisMatrix H (q : EuclideanSpace ℝ E) i j ≤ H i j := by
  rw [metropolisMatrix_of_ne H _ hij]
  exact accepted_le (fun i j => nonneg_of_mem_rowStochastic hH) _ i j

theorem offDiagonal_row_le (q : openSimplex E) (i : E) :
    ∑ j ∈ univ.erase i, metropolisMatrix H (q : EuclideanSpace ℝ E) i j ≤ maxOffDiagonal H :=
  (sum_le_sum fun _ hj => metropolisMatrix_le hH q (ne_of_mem_erase hj).symm).trans
    (offDiagonal_le H i)

include hsymm in
theorem offDiagonal_col_le (q : openSimplex E) (j : E) :
    ∑ i ∈ univ.erase j, metropolisMatrix H (q : EuclideanSpace ℝ E) i j ≤ maxOffDiagonal H := by
  refine (sum_le_sum fun i hi => metropolisMatrix_le hH q (ne_of_mem_erase hi)).trans ?_
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (offDiagonal_le H j)
  exact congrFun (congrFun hsymm j) i



theorem isTangentCoercive_metropolis :
    IsTangentCoercive (metropolis H hH hsymm) (1 - 2 * maxOffDiagonal H) := by
  intro q v _
  have h1 := quadraticForm_ge (K := metropolisMatrix H (q : EuclideanSpace ℝ E))
    (fun i j hij => by
      rw [metropolisMatrix_of_ne H _ hij]
      exact accepted_nonneg (fun i j => nonneg_of_mem_rowStochastic hH) q i j)
    (sum_metropolisMatrix H _) (offDiagonal_row_le hH q) (offDiagonal_col_le hH hsymm q) v.ofLp
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs, kernel_metropolis] using h1



theorem tangentEigenvalue_metropolis (hirr : H.IsIrreducible) (p : openSimplex E) {lam : ℂ}
    (h : IsTangentEigenvalue ((metropolis H hH hsymm).kernel p) lam) :
    lam.im = 0 ∧ 1 - 2 * maxOffDiagonal H ≤ lam.re ∧ lam.re < 1 := by
  have h1 := tangentEigenvalue_of_reversible ((metropolis H hH hsymm).rowStochastic p)
    (mul_metropolisMatrix_comm hsymm p) h
  exact ⟨h1.1, h1.2.2.2 _ (offDiagonal_row_le hH p),
    h1.2.2.1 (isIrreducible_metropolisMatrix hH hirr p)⟩

variable [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ}



theorem ae_tendsto_metropolis (ha : 0 < a) (q₀ p : openSimplex E)
    (hρ : maxOffDiagonal H < 1 / 2) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (metropolis H hH hsymm).state ha q₀ n (samplePrefix n ω)) atTop (𝓝 p) :=
  ae_tendsto_state_of_tangent _ ha q₀ p (by linarith) (isTangentCoercive_metropolis hH hsymm)

end Metropolis

end CovarianceLoss.PersistentCoverage
