import CovarianceLoss.SpectralCollapse.Collapse
import CovarianceLoss.SpectralCollapse.MetropolisRule



















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Matrix Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.PersistentSmoother
open CovarianceLoss.SpectralCollapse
open scoped Topology

 
noncomputable def minCoord (q : openSimplex (Fin 4)) : ℝ :=
  univ.inf' univ_nonempty fun i => (q : EuclideanSpace ℝ (Fin 4)) i

theorem minCoord_le (q : openSimplex (Fin 4)) (i : Fin 4) :
    minCoord q ≤ (q : EuclideanSpace ℝ (Fin 4)) i :=
  inf'_le _ (mem_univ i)

theorem minCoord_pos (q : openSimplex (Fin 4)) : 0 < minCoord q :=
  (lt_inf'_iff _).2 fun i _ => q.2.1 i

theorem minCoord_eq {q : openSimplex (Fin 4)} {i : Fin 4} {t : ℝ}
    (hi : (q : EuclideanSpace ℝ (Fin 4)) i = t)
    (h : ∀ j, t ≤ (q : EuclideanSpace ℝ (Fin 4)) j) : minCoord q = t :=
  le_antisymm (hi ▸ minCoord_le q i) (le_inf' _ _ fun j _ => h j)

theorem continuous_minCoord : Continuous minCoord := by
  refine Continuous.finset_inf'_apply univ_nonempty fun i _ => ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtypeVal



noncomputable def flowMatrix (q : openSimplex (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  (if j = i then 1 - minCoord q / (q : EuclideanSpace ℝ (Fin 4)) i else 0) +
    if j = i + 1 then minCoord q / (q : EuclideanSpace ℝ (Fin 4)) i else 0

theorem continuous_flowMatrix : Continuous flowMatrix := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous fun q : openSimplex (Fin 4) =>
      minCoord q / (q : EuclideanSpace ℝ (Fin 4)) i :=
    continuous_minCoord.div₀
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtypeVal)
      fun q => (q.2.1 i).ne'
  unfold flowMatrix
  split_ifs <;> fun_prop

 
noncomputable def cyclicFlow : PersistentSmoother (Fin 4) where
  kernel := flowMatrix
  measurable_kernel := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    exact ((continuous_apply j).comp
      ((continuous_apply i).comp continuous_flowMatrix)).measurable
  rowStochastic q := by
    refine mem_rowStochastic_iff_sum.2 ⟨fun i j => ?_, fun i => ?_⟩
    · have h1 : minCoord q / (q : EuclideanSpace ℝ (Fin 4)) i ≤ 1 :=
        div_le_one_of_le₀ (minCoord_le q i) (q.2.1 i).le
      have h2 : 0 ≤ minCoord q / (q : EuclideanSpace ℝ (Fin 4)) i :=
        div_nonneg (minCoord_pos q).le (q.2.1 i).le
      unfold flowMatrix
      split_ifs <;> linarith
    · simp [flowMatrix, sum_add_distrib]
  invariant q := by
    have h (i : Fin 4) := (q.2.1 i).ne'
    funext j
    fin_cases j <;> simp [mulVec, dotProduct, flowMatrix, Fin.sum_univ_four, sub_mul, h]

 
noncomputable def wave : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

theorem minCoord_uniform : minCoord (uniformPoint (Fin 4)) = 1 / 4 := by
  refine minCoord_eq (i := 0) ?_ fun j => ?_ <;> simp [uniformPoint]

 
theorem kernel_cyclicFlow_uniform (i j : Fin 4) :
    cyclicFlow.kernel (uniformPoint (Fin 4)) i j = if j = i + 1 then 1 else 0 := by
  change flowMatrix _ i j = _
  rw [flowMatrix, minCoord_uniform]
  simp [uniformPoint]

 
theorem mulVec_wave :
    (cyclicFlow.kernel (uniformPoint (Fin 4))).map ((↑) : ℝ → ℂ) *ᵥ wave = Complex.I • wave := by
  funext i
  fin_cases i <;>
    simp [mulVec, dotProduct, kernel_cyclicFlow_uniform, wave, Fin.sum_univ_four]

 
theorem isTangentEigenvalue_cyclicFlow :
    IsTangentEigenvalue (cyclicFlow.kernel (uniformPoint (Fin 4))) Complex.I := by
  refine ⟨![1, -Complex.I, -1, Complex.I], fun h => ?_, ?_, ?_⟩
  · simpa using congrFun h 0
  · simp [Fin.sum_univ_four]
  · funext i
    fin_cases i <;>
      simp [mulVec, dotProduct, kernel_cyclicFlow_uniform, Fin.sum_univ_four]

 
theorem cyclicFlow_collapse {a : ℝ} (ha : 0 < a) (q₀ : openSimplex (Fin 4)) (r : ℝ) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ =>
        vecLaw (uniformPoint (Fin 4) : EuclideanSpace ℝ (Fin 4))).real
      {ω | √n * ‖(cyclicFlow.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ (Fin 4)) -
        uniformPoint (Fin 4)‖ ≤ r}) atTop (𝓝 0) :=
  (spectral_threshold_collapse cyclicFlow ha q₀ (uniformPoint (Fin 4))
    continuous_flowMatrix.continuousAt isTangentEigenvalue_cyclicFlow Complex.I_ne_zero
    (by simp)).1 r

 
theorem integral_wave_step (a : ℝ) (n : ℕ) (q : openSimplex (Fin 4)) :
    ∫ x, ∑ j, wave j * (cyclicFlow.step a n q x j : ℂ)
        ∂(vecLaw (uniformPoint (Fin 4) : EuclideanSpace ℝ (Fin 4))) =
      ∑ j, wave j * ((q : EuclideanSpace ℝ (Fin 4)) j : ℂ) + ((a + n + 1 : ℝ) : ℂ)⁻¹ *
        ((∑ x, ∑ j, wave j * (flowMatrix q x j : ℂ)) / 4 -
          ∑ j, wave j * ((q : EuclideanSpace ℝ (Fin 4)) j : ℂ)) := by
  rw [integral_eq_sum_massVec, massVec_vecLaw fun j => ((uniformPoint (Fin 4)).2.1 j).le]
  have h (x j : Fin 4) : (cyclicFlow.step a n q x j : ℂ) =
      ((q : EuclideanSpace ℝ (Fin 4)) j : ℂ) + ((a + n + 1 : ℝ) : ℂ)⁻¹ *
        ((flowMatrix q x j : ℂ) - ((q : EuclideanSpace ℝ (Fin 4)) j : ℂ)) := by
    have h1 : cyclicFlow.row q x j = flowMatrix q x j := cyclicFlow.row_apply q x j
    simp only [step, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, h1]
    push_cast
    ring
  simp only [h, Fin.sum_univ_four, uniformPoint, Fintype.card_fin, Complex.real_smul]
  push_cast
  ring

 
noncomputable def stateOne : openSimplex (Fin 4) :=
  ⟨WithLp.toLp 2 ![1 / 4, 1 / 8, 1 / 4, 3 / 8], fun i => by fin_cases i <;> norm_num, by
    norm_num [Fin.sum_univ_four]⟩

 
noncomputable def stateTwo : openSimplex (Fin 4) :=
  ⟨WithLp.toLp 2 ![5 / 16, 1 / 16, 5 / 16, 5 / 16], fun i => by fin_cases i <;> norm_num, by
    norm_num [Fin.sum_univ_four]⟩

theorem minCoord_stateOne : minCoord stateOne = 1 / 8 := by
  refine minCoord_eq (i := 1) (by simp [stateOne]) fun j => ?_
  fin_cases j <;> norm_num [stateOne]

theorem minCoord_stateTwo : minCoord stateTwo = 1 / 16 := by
  refine minCoord_eq (i := 1) (by simp [stateTwo]) fun j => ?_
  fin_cases j <;> norm_num [stateTwo]



theorem not_exists_closed_recursion {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ¬∃ g : ℂ → ℂ, ∀ q : openSimplex (Fin 4),
      ∫ x, ∑ j, wave j * (cyclicFlow.step a n q x j : ℂ)
          ∂(vecLaw (uniformPoint (Fin 4) : EuclideanSpace ℝ (Fin 4))) =
        g (∑ j, wave j * ((q : EuclideanSpace ℝ (Fin 4)) j : ℂ)) := by
  rintro ⟨g, hg⟩
  have h1 := hg stateOne
  have h2 := hg stateTwo
  have h3 : ∑ j, wave j * ((stateOne : EuclideanSpace ℝ (Fin 4)) j : ℂ) =
      ∑ j, wave j * ((stateTwo : EuclideanSpace ℝ (Fin 4)) j : ℂ) := by
    simp [wave, stateOne, stateTwo, Fin.sum_univ_four]
    ring
  rw [integral_wave_step] at h1 h2
  rw [h3] at h1
  have h4 := h1.trans h2.symm
  have h5 : ((a + n + 1 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (by positivity : a + n + 1 ≠ 0))
  have h6 := mul_left_cancel₀ h5 (add_left_cancel h4)
  simp only [flowMatrix, minCoord_stateOne, minCoord_stateTwo] at h6
  have h7 := congrArg Complex.re h6
  norm_num [wave, stateOne, stateTwo, Fin.sum_univ_four] at h7

end CovarianceLoss.PrintedSteps
