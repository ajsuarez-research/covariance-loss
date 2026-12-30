import CovarianceLoss.SpectralCollapse.PersistentRule











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Matrix Finset

universe u

variable {E : Type u} [Fintype E] [DecidableEq E]

 
noncomputable def uniformPoint (E : Type u) [Fintype E] [Nonempty E] : openSimplex E :=
  ⟨WithLp.toLp 2 fun _ => (Fintype.card E : ℝ)⁻¹, fun _ => by positivity, by simp⟩

omit [DecidableEq E] in
theorem uniformPoint_apply [Nonempty E] (i : E) :
    (uniformPoint E : EuclideanSpace ℝ E) i = (Fintype.card E : ℝ)⁻¹ :=
  rfl

namespace PersistentSmoother

 
noncomputable def accepted (H : Matrix E E ℝ) (q : EuclideanSpace ℝ E) (i j : E) : ℝ :=
  H i j * min 1 (q j / q i)

 
noncomputable def metropolisMatrix (H : Matrix E E ℝ) (q : EuclideanSpace ℝ E) : Matrix E E ℝ :=
  Matrix.of fun i j => if i = j then 1 - ∑ l ∈ univ.erase i, accepted H q i l else accepted H q i j

theorem metropolisMatrix_diag (H : Matrix E E ℝ) (q : EuclideanSpace ℝ E) (i : E) :
    metropolisMatrix H q i i = 1 - ∑ l ∈ univ.erase i, accepted H q i l := by
  simp [metropolisMatrix]

theorem metropolisMatrix_of_ne (H : Matrix E E ℝ) (q : EuclideanSpace ℝ E) {i j : E}
    (hij : i ≠ j) : metropolisMatrix H q i j = H i j * min 1 (q j / q i) := by
  simp [metropolisMatrix, hij, accepted]

theorem sum_metropolisMatrix (H : Matrix E E ℝ) (q : EuclideanSpace ℝ E) (i : E) :
    ∑ j, metropolisMatrix H q i j = 1 := by
  rw [← add_sum_erase univ _ (mem_univ i), metropolisMatrix_diag]
  have h : ∑ j ∈ univ.erase i, metropolisMatrix H q i j = ∑ j ∈ univ.erase i, accepted H q i j :=
    sum_congr rfl fun j hj => metropolisMatrix_of_ne H q (ne_of_mem_erase hj).symm
  rw [h]
  ring

omit [DecidableEq E] in
theorem accepted_nonneg {H : Matrix E E ℝ} (hH : ∀ i j, 0 ≤ H i j) (q : openSimplex E) (i j : E) :
    0 ≤ accepted H q i j :=
  mul_nonneg (hH i j) (le_min zero_le_one (div_nonneg (q.2.1 j).le (q.2.1 i).le))

omit [Fintype E] [DecidableEq E] in
theorem accepted_le {H : Matrix E E ℝ} (hH : ∀ i j, 0 ≤ H i j) (q : EuclideanSpace ℝ E) (i j : E) :
    accepted H q i j ≤ H i j :=
  mul_le_of_le_one_right (hH i j) (min_le_left _ _)

 
theorem mul_metropolisMatrix_comm {H : Matrix E E ℝ} (hsymm : Hᵀ = H) (q : openSimplex E)
    (i j : E) : (q : EuclideanSpace ℝ E) i * metropolisMatrix H q i j =
      (q : EuclideanSpace ℝ E) j * metropolisMatrix H q j i := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have hi := q.2.1 i
  have hj := q.2.1 j
  have hH : H j i = H i j := congrFun (congrFun hsymm i) j
  rw [metropolisMatrix_of_ne H _ hij, metropolisMatrix_of_ne H _ hij.symm, hH]
  have h1 : (q : EuclideanSpace ℝ E) i * min 1 ((q : EuclideanSpace ℝ E) j / (q : EuclideanSpace ℝ E) i)
      = min ((q : EuclideanSpace ℝ E) i) ((q : EuclideanSpace ℝ E) j) := by
    rw [mul_min_of_nonneg _ _ hi.le, mul_one, mul_div_cancel₀ _ hi.ne']
  have h2 : (q : EuclideanSpace ℝ E) j * min 1 ((q : EuclideanSpace ℝ E) i / (q : EuclideanSpace ℝ E) j)
      = min ((q : EuclideanSpace ℝ E) j) ((q : EuclideanSpace ℝ E) i) := by
    rw [mul_min_of_nonneg _ _ hj.le, mul_one, mul_div_cancel₀ _ hj.ne']
  calc _ = H i j * ((q : EuclideanSpace ℝ E) i *
        min 1 ((q : EuclideanSpace ℝ E) j / (q : EuclideanSpace ℝ E) i)) := by ring
    _ = H i j * ((q : EuclideanSpace ℝ E) j *
        min 1 ((q : EuclideanSpace ℝ E) i / (q : EuclideanSpace ℝ E) j)) := by rw [h1, h2, min_comm]
    _ = _ := by ring

omit [DecidableEq E] in
theorem continuous_accepted (H : Matrix E E ℝ) (i j : E) :
    Continuous fun q : openSimplex E => accepted H (q : EuclideanSpace ℝ E) i j := by
  have h (l : E) : Continuous fun q : openSimplex E => (q : EuclideanSpace ℝ E) l :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp continuous_subtypeVal
  have h2 : Continuous fun q : openSimplex E =>
      (q : EuclideanSpace ℝ E) j / (q : EuclideanSpace ℝ E) i :=
    (h j).div (h i) fun q => (q.2.1 i).ne'
  have h3 : Continuous fun q : openSimplex E =>
      min 1 ((q : EuclideanSpace ℝ E) j / (q : EuclideanSpace ℝ E) i) :=
    continuous_const.min h2
  exact h3.const_mul (H i j)

theorem continuous_metropolisMatrix (H : Matrix E E ℝ) :
    Continuous fun q : openSimplex E => metropolisMatrix H (q : EuclideanSpace ℝ E) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  rcases eq_or_ne i j with rfl | hij
  · simp only [metropolisMatrix_diag]
    exact continuous_const.sub (continuous_finsetSum _ fun l _ => continuous_accepted H i l)
  · simp only [metropolisMatrix_of_ne H _ hij]
    exact continuous_accepted H i j

 
noncomputable def metropolis (H : Matrix E E ℝ) (hH : H ∈ Matrix.rowStochastic ℝ E) (hsymm : Hᵀ = H) :
    PersistentSmoother E where
  kernel q := metropolisMatrix H q
  measurable_kernel := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    exact ((continuous_apply j).comp
      ((continuous_apply i).comp (continuous_metropolisMatrix H))).measurable
  rowStochastic q := by
    have hH0 (i j : E) : 0 ≤ H i j := nonneg_of_mem_rowStochastic hH
    refine mem_rowStochastic_iff_sum.2 ⟨fun i j => ?_, sum_metropolisMatrix H _⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [metropolisMatrix_diag, sub_nonneg]
      calc ∑ l ∈ univ.erase i, accepted H q i l ≤ ∑ l ∈ univ.erase i, H i l :=
            sum_le_sum fun l _ => accepted_le hH0 _ i l
        _ ≤ ∑ l, H i l := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun l _ _ => hH0 i l
        _ = 1 := sum_row_of_mem_rowStochastic hH i
    · rw [metropolisMatrix_of_ne H _ hij]
      exact accepted_nonneg hH0 q i j
  invariant q := by
    funext j
    simp only [mulVec, dotProduct, transpose_apply]
    calc ∑ i, metropolisMatrix H q i j * (q : EuclideanSpace ℝ E) i
        = ∑ i, (q : EuclideanSpace ℝ E) j * metropolisMatrix H q j i := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_comm, mul_metropolisMatrix_comm hsymm q i j]
      _ = (q : EuclideanSpace ℝ E) j := by rw [← mul_sum, sum_metropolisMatrix, mul_one]

variable {H : Matrix E E ℝ} (hH : H ∈ Matrix.rowStochastic ℝ E) (hsymm : Hᵀ = H)

theorem kernel_metropolis (q : openSimplex E) :
    (metropolis H hH hsymm).kernel q = metropolisMatrix H (q : EuclideanSpace ℝ E) :=
  rfl

theorem continuous_kernel_metropolis : Continuous (metropolis H hH hsymm).kernel :=
  continuous_metropolisMatrix H

 
theorem kernel_metropolis_uniformPoint [Nonempty E] :
    (metropolis H hH hsymm).kernel (uniformPoint E) = H := by
  have hacc (i j : E) : accepted H (uniformPoint E : EuclideanSpace ℝ E) i j = H i j := by
    rw [accepted, uniformPoint_apply, uniformPoint_apply, div_self (by positivity), min_self,
      mul_one]
  rw [kernel_metropolis]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [metropolisMatrix_diag, sum_congr rfl fun l _ => hacc i l]
    have h := sum_row_of_mem_rowStochastic hH i
    rw [← add_sum_erase univ _ (mem_univ i)] at h
    linarith
  · rw [metropolisMatrix_of_ne H _ hij]
    exact hacc i j

end PersistentSmoother

end CovarianceLoss.GaussianInterval
