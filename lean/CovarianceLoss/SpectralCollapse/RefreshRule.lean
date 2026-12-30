import CovarianceLoss.SpectralCollapse.Collapse












namespace CovarianceLoss.GaussianInterval.PersistentSmoother

open MeasureTheory ProbabilityTheory Matrix Finset

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {c a : ℝ}

 
noncomputable def refreshMatrix (c : ℝ) (q : EuclideanSpace ℝ E) : Matrix E E ℝ :=
  c • (1 : Matrix E E ℝ) + (1 - c) • vecMulVec 1 q

omit [Fintype E] in
theorem refreshMatrix_apply (c : ℝ) (q : EuclideanSpace ℝ E) (i j : E) :
    refreshMatrix c q i j = c * (if i = j then 1 else 0) + (1 - c) * q j := by
  simp [refreshMatrix, Matrix.one_apply]

theorem continuous_refreshMatrix (c : ℝ) :
    Continuous fun q : openSimplex E => refreshMatrix c (q : EuclideanSpace ℝ E) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [refreshMatrix_apply]
  have h : Continuous fun q : openSimplex E => (q : EuclideanSpace ℝ E) j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtypeVal
  exact continuous_const.add (continuous_const.mul h)

 
noncomputable def refresh (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : PersistentSmoother E where
  kernel q := refreshMatrix c q
  measurable_kernel := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    exact ((continuous_apply j).comp
      ((continuous_apply i).comp (continuous_refreshMatrix c))).measurable
  rowStochastic q := by
    refine mem_rowStochastic_iff_sum.2 ⟨fun i j => ?_, fun i => ?_⟩
    · rw [refreshMatrix_apply]
      refine add_nonneg (mul_nonneg h0 ?_) (mul_nonneg (by linarith) (q.2.1 j).le)
      split_ifs <;> norm_num
    · simp only [refreshMatrix_apply, sum_add_distrib, ← mul_sum, q.2.2]
      simp
  invariant q := by
    funext j
    simp only [mulVec, dotProduct, transpose_apply, refreshMatrix_apply, add_mul, sum_add_distrib]
    have h2 : ∑ i, (1 - c) * (q : EuclideanSpace ℝ E) j * (q : EuclideanSpace ℝ E) i =
        (1 - c) * (q : EuclideanSpace ℝ E) j := by
      rw [← mul_sum, q.2.2, mul_one]
    have h3 : ∑ i, c * (if i = j then 1 else 0) * (q : EuclideanSpace ℝ E) i =
        c * (q : EuclideanSpace ℝ E) j := by
      simp
    rw [h2, h3]
    ring

variable (h0 : 0 ≤ c) (h1 : c ≤ 1)

theorem kernel_refresh (q : openSimplex E) :
    (refresh c h0 h1).kernel q = refreshMatrix c (q : EuclideanSpace ℝ E) :=
  rfl

 
theorem step_refresh (n : ℕ) (q : openSimplex E) (y : E) :
    (refresh c h0 h1).step a n q y = (q : EuclideanSpace ℝ E) +
      (c / (a + n + 1)) • (EuclideanSpace.single y (1 : ℝ) - (q : EuclideanSpace ℝ E)) := by
  ext j
  simp only [step, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, row_apply,
    kernel_refresh, refreshMatrix_apply, PiLp.single_apply, eq_comm (a := j)]
  ring

 
theorem state_refresh_zero (ha : 0 < a) (p : openSimplex E) (n : ℕ) (x : Fin n → E) :
    (refresh (0 : ℝ) le_rfl zero_le_one).state ha p n x = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Subtype.ext ?_
    change (refresh (0 : ℝ) le_rfl zero_le_one).step a n
      ((refresh (0 : ℝ) le_rfl zero_le_one).state ha p n (Fin.init x)) (x (Fin.last n)) = _
    rw [ih, step_refresh, zero_div, zero_smul, add_zero]

end CovarianceLoss.GaussianInterval.PersistentSmoother

namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
open PersistentSmoother
open scoped Topology

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {c a : ℝ}

 
theorem transpose_refreshMatrix_mulVec (c : ℝ) (p : EuclideanSpace ℝ E) {v : E → ℂ}
    (hv : ∑ i, v i = 0) :
    ((refreshMatrix c p).map ((↑) : ℝ → ℂ))ᵀ *ᵥ v = (c : ℂ) • v := by
  funext j
  simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, refreshMatrix_apply,
    Complex.ofReal_add, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib, Pi.smul_apply,
    smul_eq_mul]
  have h1 : ∑ i, ((1 - c : ℝ) : ℂ) * (p j : ℂ) * v i = 0 := by
    rw [← Finset.mul_sum, hv, mul_zero]
  rw [h1, add_zero, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

theorem isTangentEigenvalue_refreshMatrix [Nontrivial E] (c : ℝ) (p : EuclideanSpace ℝ E) :
    IsTangentEigenvalue (refreshMatrix c p) (c : ℂ) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne E
  have hv : ∑ l, (Pi.single i (1 : ℂ) - Pi.single j 1 : E → ℂ) l = 0 := by
    simp [Finset.sum_sub_distrib]
  refine ⟨Pi.single i 1 - Pi.single j 1, fun h => ?_, hv, transpose_refreshMatrix_mulVec c p hv⟩
  have h1 := congrFun h i
  simp [hij] at h1

variable [MeasurableSpace E] [MeasurableSingletonClass E]



theorem refresh_collapse [Nontrivial E] (h0 : 0 ≤ c) (h1 : c ≤ 1) (hc0 : c ≠ 0) (hc : c ≤ 1 / 2)
    (ha : 0 < a) (q₀ p : openSimplex E) :
    (∀ r : ℝ, Tendsto
      (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | √n * ‖((refresh (E := E) c h0 h1).state ha q₀ n (samplePrefix n ω) :
          EuclideanSpace ℝ E) - p‖ ≤ r}) atTop (𝓝 0)) ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, Tendsto
      (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | (p : EuclideanSpace ℝ E) ∈ ((refresh (E := E) c h0 h1).rule ha q₀).credibleBall
          (fun x => EuclideanSpace.single x (1 : ℝ)) α n (samplePrefix n ω)}) atTop (𝓝 0) :=
  spectral_threshold_collapse (refresh (E := E) c h0 h1) ha q₀ p
    (continuous_refreshMatrix c).continuousAt
    (isTangentEigenvalue_refreshMatrix c (p : EuclideanSpace ℝ E))
    (by exact_mod_cast hc0) (by rw [Complex.ofReal_re]; exact hc)



theorem mem_credibleBall_refresh_zero (ha : 0 < a) (p : openSimplex E) (α : ℝ) (n : ℕ)
    (x : Fin n → E) :
    (p : EuclideanSpace ℝ E) ∈ ((refresh (0 : ℝ) le_rfl zero_le_one).rule ha p).credibleBall
      (fun x => EuclideanSpace.single x (1 : ℝ)) α n x := by
  rw [HarmonicRule.credibleBall, Set.mem_ofPred_eq, ← massVec_eq_integral]
  change ‖(p : EuclideanSpace ℝ E) - HarmonicRule.stateVec _ n x‖ ≤ _
  rw [stateVec_rule, state_refresh_zero, sub_self, norm_zero]
  exact HarmonicRule.credibleRadius_nonneg _ _ _ _ _

end CovarianceLoss.SpectralCollapse
