import CovarianceLoss.PersistentCoverage.SymmetricCoverage
import CovarianceLoss.SpectralCollapse.BenchmarkNumbers
import CovarianceLoss.SpectralCollapse.BinaryCollapse















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit CovarianceLoss.Interior
open CovarianceLoss.GaussianInterval.PersistentSmoother CovarianceLoss.GaussianInterval.SingleLevel
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Numbers

 
theorem limitCoverage_mem {ρ s₁ s₂ t₁ t₂ : ℝ} (h0 : 0 ≤ s₁) (h1 : s₁ ≤ √ρ) (h2 : √ρ ≤ s₂)
    (h3 : t₁ < 2 * stdCDF (1.9599 * s₁) - 1) (h4 : 2 * stdCDF (1.959967 * s₂) - 1 < t₂) :
    t₁ < limitCoverage (1 / 20) ρ ∧ limitCoverage (1 / 20) ρ < t₂ := by
  have hz := barrier_mem
  have hz' : barrier (1 / 20) = normalQuantile (1 - 1 / 20 / 2) := rfl
  rw [hz'] at hz
  have h5 := strictMono_stdCDF.monotone (mul_le_mul hz.1.le h1 h0 (by linarith [hz.1]))
  have h6 := strictMono_stdCDF.monotone
    (mul_le_mul hz.2.le h2 (Real.sqrt_nonneg _) (by norm_num))
  unfold limitCoverage
  constructor <;> linarith

 
theorem limitCoverage_nine_tenths : |limitCoverage (1 / 20) (2 * 0.9 - 1) - 0.9204| < 0.00005 := by
  obtain ⟨h1, h2⟩ := limitCoverage_mem (ρ := 2 * 0.9 - 1) (s₁ := 0.8944271) (s₂ := 0.8944272)
    (t₁ := 0.92039) (t₂ := 0.92041) (by norm_num) (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
    (by
      refine StepWeights.lt_two_mul_stdCDF (p := 1.153543) 5 (by norm_num) (by norm_num) ?_
        (by norm_num)
      norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial])
    (by
      refine StepWeights.two_mul_stdCDF_lt (p := 1.153559) 5 (by norm_num) (by norm_num) ?_
        (by norm_num)
      norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial])
  rw [abs_lt]
  constructor <;> linarith

 
theorem limitCoverage_seven_tenths :
    |limitCoverage (1 / 20) (2 * 0.7 - 1) - 0.7849| < 0.00005 := by
  obtain ⟨h1, h2⟩ := limitCoverage_mem (ρ := 2 * 0.7 - 1) (s₁ := 0.6324555) (s₂ := 0.6324556)
    (t₁ := 0.784855) (t₂ := 0.78488) (by norm_num) (Real.le_sqrt_of_sq_le (by norm_num))
    (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
    (by
      refine StepWeights.lt_two_mul_stdCDF (p := 0.983673) 5 (by norm_num) (by norm_num) ?_
        (by norm_num)
      norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial])
    (by
      refine StepWeights.two_mul_stdCDF_lt (p := 0.983694) 5 (by norm_num) (by norm_num) ?_
        (by norm_num)
      norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial])
  rw [abs_lt]
  constructor <;> linarith

end Numbers



theorem maxOffDiagonal_eq {E : Type*} [Fintype E] [DecidableEq E] {H : Matrix E E ℝ}
    (hsum : ∀ i, ∑ j, H i j = 1) {ρ : ℝ} (h1 : ∀ i, 1 - ρ ≤ H i i) {i₀ : E}
    (h2 : H i₀ i₀ = 1 - ρ) : maxOffDiagonal H = ρ := by
  have h3 (i : E) : ∑ j ∈ Finset.univ.erase i, H i j = 1 - H i i := by
    rw [← hsum i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  have _ : Nonempty E := ⟨i₀⟩
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · rw [h3]
    linarith [h1 i]
  · have h4 := offDiagonal_le H i₀
    rw [h3, h2] at h4
    linarith

section Path

 
noncomputable def pathProposal : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0.9, 0.1, 0; 0.1, 0.8, 0.1; 0, 0.1, 0.9]

theorem sum_pathProposal (i : Fin 3) : ∑ j, pathProposal i j = 1 := by
  fin_cases i <;> simp [pathProposal, Fin.sum_univ_three] <;> norm_num

theorem pathProposal_mem_rowStochastic : pathProposal ∈ rowStochastic ℝ (Fin 3) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun i j => ?_, sum_pathProposal⟩
  fin_cases i <;> fin_cases j <;> simp [pathProposal] <;> norm_num

theorem pathProposal_symm : pathProposalᵀ = pathProposal := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pathProposal]

theorem pathProposal_irreducible : pathProposal.IsIrreducible := by
  rw [isIrreducible_iff_transGen fun i j => nonneg_of_mem_rowStochastic pathProposal_mem_rowStochastic]
  have h1 (i : Fin 3) : 0 < pathProposal i 1 := by
    fin_cases i <;> simp [pathProposal] <;> norm_num
  have h2 (j : Fin 3) : 0 < pathProposal 1 j := by
    fin_cases j <;> simp [pathProposal] <;> norm_num
  exact fun i j => Relation.TransGen.tail (b := 1) (Relation.TransGen.single (h1 i)) (h2 j)

 
theorem maxOffDiagonal_pathProposal : maxOffDiagonal pathProposal = 0.2 := by
  refine maxOffDiagonal_eq sum_pathProposal (fun i => ?_) (i₀ := 1) ?_
  · fin_cases i <;> simp [pathProposal] <;> norm_num
  · simp [pathProposal]
    norm_num

 
theorem pathProposal_mulVec_one : pathProposal *ᵥ ![1, 0, -1] = (0.9 : ℝ) • ![1, 0, -1] := by
  ext i
  fin_cases i <;> simp [pathProposal, mulVec, dotProduct, Fin.sum_univ_three]

 
theorem pathProposal_mulVec_two : pathProposal *ᵥ ![1, -2, 1] = (0.7 : ℝ) • ![1, -2, 1] := by
  ext i
  fin_cases i <;> simp [pathProposal, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

 
noncomputable def pathSmoother : PersistentSmoother (Fin 3) :=
  metropolis pathProposal pathProposal_mem_rowStochastic pathProposal_symm

theorem kernel_pathSmoother : pathSmoother.kernel (uniformPoint (Fin 3)) = pathProposal :=
  kernel_metropolis_uniformPoint _ _

variable {a : ℝ} (ha : 0 < a) (q₀ : openSimplex (Fin 3))



theorem path_eigenfunction_coverage {f : Fin 3 → ℝ} (hf : ∃ i j, f i ≠ f j) {β : ℝ}
    (hβ : pathProposal *ᵥ f = β • f) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ =>
        vecLaw (uniformPoint (Fin 3) : EuclideanSpace ℝ (Fin 3))).real
      {ω | ∑ x, f x * (uniformPoint (Fin 3) : EuclideanSpace ℝ (Fin 3)) x ∈ equalTailed
        ((pathSmoother.rule ha q₀).terminalLaw f n (samplePrefix n ω)) α}) atTop
      (𝓝 (limitCoverage α (2 * β - 1))) := by
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis (Fin 3)
  have _ : Nonempty (Fin (Fintype.card (Fin 3) - 1)) := ⟨⟨0, by simp⟩⟩
  refine persistent_eigenfunction_coverage pathSmoother ha q₀
    (continuous_kernel_metropolis _ _).continuousAt hU hP (fun z hz => ?_) ?_ hf
    (by rw [kernel_pathSmoother]; exact hβ) hα
  · have h1 := (isTangentEigenvalue_iff_mem_spectrum
      (pathSmoother.rowStochastic (uniformPoint (Fin 3))) hU hP).2 hz
    have h2 := (tangentEigenvalue_metropolis pathProposal_mem_rowStochastic pathProposal_symm
      pathProposal_irreducible (uniformPoint (Fin 3)) h1).2.1
    rw [maxOffDiagonal_pathProposal] at h2
    norm_num at h2 ⊢
    linarith
  · have h1 : maxOffDiagonal pathProposal < 1 / 2 := by
      rw [maxOffDiagonal_pathProposal]
      norm_num
    filter_upwards [ae_tendsto_metropolis pathProposal_mem_rowStochastic pathProposal_symm ha q₀
      (uniformPoint (Fin 3)) h1] with ω hω
    exact (continuous_subtypeVal.tendsto _).comp hω





theorem path_coverage :
    (∃ L, |L - 0.9204| < 0.00005 ∧ Tendsto (fun n => (Measure.infinitePi fun _ : ℕ =>
        vecLaw (uniformPoint (Fin 3) : EuclideanSpace ℝ (Fin 3))).real
      {ω | ∑ x, ![(1 : ℝ), 0, -1] x * (uniformPoint (Fin 3) : EuclideanSpace ℝ (Fin 3)) x ∈
        equalTailed ((pathSmoother.rule ha q₀).terminalLaw ![(1 : ℝ), 0, -1] n
          (samplePrefix n ω)) (1 / 20)}) atTop (𝓝 L)) ∧
    ∃ L, |L - 0.7849| < 0.00005 ∧ Tendsto (fun n => (Measure.infinitePi fun _ : ℕ =>
        vecLaw (uniformPoint (Fin 3) : EuclideanSpace ℝ (Fin 3))).real
      {ω | ∑ x, ![(1 : ℝ), -2, 1] x * (uniformPoint (Fin 3) : EuclideanSpace ℝ (Fin 3)) x ∈
        equalTailed ((pathSmoother.rule ha q₀).terminalLaw ![(1 : ℝ), -2, 1] n
          (samplePrefix n ω)) (1 / 20)}) atTop (𝓝 L) :=
  ⟨⟨_, limitCoverage_nine_tenths, path_eigenfunction_coverage ha q₀
      ⟨0, 1, by simp⟩ pathProposal_mulVec_one (by constructor <;> norm_num)⟩,
    ⟨_, limitCoverage_seven_tenths, path_eigenfunction_coverage ha q₀
      ⟨0, 1, by norm_num⟩ pathProposal_mulVec_two (by constructor <;> norm_num)⟩⟩

end Path

section Table

variable {k : ℕ} {ρ δ a α : ℝ} {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]

 
def flipAt (x : Fin k → Bool) (i : Fin k) : Fin k → Bool := Function.update x i (!x i)

theorem flipAt_ne (x : Fin k → Bool) (i : Fin k) : flipAt x i ≠ x := fun h => by
  have h1 := congrFun h i
  simp [flipAt] at h1

theorem eq_flipAt_iff (x y : Fin k → Bool) (i : Fin k) : y = flipAt x i ↔ x = flipAt y i := by
  have h (x y : Fin k → Bool) (h1 : y = flipAt x i) : x = flipAt y i := by
    subst h1
    simp [flipAt]
  exact ⟨h x y, h y x⟩



noncomputable def singleFlip (k : ℕ) (ρ : ℝ) : Matrix (Fin k → Bool) (Fin k → Bool) ℝ :=
  Matrix.of fun x y => (if y = x then 1 - ρ else 0) + ∑ i, if y = flipAt x i then ρ / k else 0

theorem singleFlip_apply (x y : Fin k → Bool) : singleFlip k ρ x y =
    (if y = x then 1 - ρ else 0) + ∑ i, if y = flipAt x i then ρ / k else 0 := rfl

theorem singleFlip_diag (x : Fin k → Bool) : singleFlip k ρ x x = 1 - ρ := by
  rw [singleFlip_apply, Finset.sum_eq_zero fun i _ => ite_eq_right (flipAt_ne x i).symm]
  simp

theorem singleFlip_symm : (singleFlip k ρ)ᵀ = singleFlip k ρ := by
  ext x y
  rw [transpose_apply, singleFlip_apply, singleFlip_apply]
  simp only [eq_flipAt_iff y x, eq_comm (a := x) (b := y)]

theorem singleFlip_mem_rowStochastic (hk : k ≠ 0) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    singleFlip k ρ ∈ rowStochastic ℝ (Fin k → Bool) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun x y => ?_, fun x => ?_⟩
  · rw [singleFlip_apply]
    refine add_nonneg ?_ (Finset.sum_nonneg fun i _ => ?_)
    · split_ifs <;> linarith
    · split_ifs <;> positivity
  · simp only [singleFlip_apply]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have h2 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    simp
    field_simp
    ring

 
theorem maxOffDiagonal_singleFlip (hk : k ≠ 0) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    maxOffDiagonal (singleFlip k ρ) = ρ :=
  maxOffDiagonal_eq (sum_row_of_mem_rowStochastic (singleFlip_mem_rowStochastic hk h0 h1))
    (fun x => (singleFlip_diag x).ge) (i₀ := fun _ => false) (singleFlip_diag _)

 
theorem singleFlip_irreducible (hk : k ≠ 0) (h0 : 0 < ρ) (h1 : ρ < 1) :
    (singleFlip k ρ).IsIrreducible := by
  have hnn (x y : Fin k → Bool) : 0 ≤ singleFlip k ρ x y :=
    nonneg_of_mem_rowStochastic (singleFlip_mem_rowStochastic hk h0.le h1.le)
  rw [isIrreducible_iff_transGen hnn]
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hstep (x : Fin k → Bool) (i : Fin k) : 0 < singleFlip k ρ x (flipAt x i) := by
    rw [singleFlip_apply, ite_eq_right (flipAt_ne x i), zero_add]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · split_ifs <;> positivity
    · rw [ite_eq_left rfl]
      positivity
  intro x y
  have h2 (s : Finset (Fin k)) : Relation.TransGen (fun x y => 0 < singleFlip k ρ x y) x
      (fun i => if i ∈ s then y i else x i) := by
    induction s using Finset.induction_on with
    | empty =>
      refine Relation.TransGen.single ?_
      simp only [Finset.notMem_empty, ite_false]
      change 0 < singleFlip k ρ x x
      rw [singleFlip_diag]
      linarith
    | insert i s hi ih =>
      by_cases hxy : x i = y i
      · have h3 : (fun j => if j ∈ insert i s then y j else x j) =
            fun j => if j ∈ s then y j else x j := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp [hi, hxy]
          · simp [Finset.mem_insert, hj]
        rw [h3]
        exact ih
      · have h3 : (fun j => if j ∈ insert i s then y j else x j) =
            flipAt (fun j => if j ∈ s then y j else x j) i := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp only [flipAt, Finset.mem_insert_self, ite_true, Function.update_self, hi, ite_false]
            cases hx : x j <;> cases hy : y j <;> simp_all
          · simp [flipAt, Finset.mem_insert, hj]
        rw [h3]
        exact ih.tail (hstep _ i)
  have h3 := h2 Finset.univ
  simpa using h3



theorem singleFlip_undercoverage (hk : k ≠ 0) (h0 : 0 < ρ) (h1 : ρ < 1 / 4) (ha : 0 < a)
    (q₀ p : openSimplex (Fin k → Bool)) {U : Matrix (Fin k → Bool) m ℝ} (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector (Fin k → Bool)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictlyUndercovers (metropolis (singleFlip k ρ)
      (singleFlip_mem_rowStochastic hk h0.le (by linarith)) singleFlip_symm) ha q₀ p U α :=
  metropolis_undercoverage_of_lt_quarter _ _ ha q₀ p hU hP
    (singleFlip_irreducible hk h0 (by linarith))
    (by rwa [maxOffDiagonal_singleFlip hk h0.le (by linarith)]) hα

 
theorem flipMatrix_irreducible (h0 : 0 < δ) (h1 : δ < 1) : (flipMatrix k δ).IsIrreducible := by
  have hpos (x y : Fin k → Bool) : 0 < flipMatrix k δ x y := by
    rw [flipMatrix_apply]
    refine Finset.prod_pos fun i _ => ?_
    split_ifs <;> linarith
  rw [isIrreducible_iff_transGen fun x y => (hpos x y).le]
  exact fun x y => Relation.TransGen.single (hpos x y)





theorem flip_undercoverage (hk : k ≠ 0) (h0 : 0 < δ)
    (h1 : δ < (1 - (2 : ℝ) ^ (-(1 / (k : ℝ)))) / 2) (hδ : δ ≤ 1) (ha : 0 < a)
    (q₀ : openSimplex (Fin k → Bool)) {U : Matrix (Fin k → Bool) m ℝ} (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector (Fin k → Bool)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictlyUndercovers (flipSmoother k δ h0.le hδ) ha q₀ (uniformPoint (Fin k → Bool)) U α := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / (k : ℝ))) := by positivity
  have h3 : δ ≤ 1 / 2 := by linarith
  have hthr : 1 / 2 < (1 - 2 * δ) ^ k :=
    lt_of_not_ge fun h => absurd ((pow_le_half_iff hk h3).1 h) (not_le.2 h1)
  refine metropolis_undercoverage _ _ ha q₀ _ hU hP (flipMatrix_irreducible h0 (by linarith)) ?_
    (fun lam hlam => ?_) hα
  · obtain ⟨x, hx⟩ := exists_offDiagonal_eq (flipMatrix k δ)
    rw [← hx]
    exact sum_erase_flipMatrix_lt_half h0.le h3 hthr x
  · rw [kernel_metropolis_uniformPoint] at hlam
    obtain ⟨j, -, hj, rfl⟩ := isTangentEigenvalue_flipMatrix_iff_pow.1 hlam
    rw [Complex.ofReal_re]
    exact hthr.trans_le (pow_le_pow_of_le_one (by linarith) (by linarith) hj)

end Table

end CovarianceLoss.PersistentCoverage
