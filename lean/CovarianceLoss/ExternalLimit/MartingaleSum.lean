import CovarianceLoss.GaussianInterval.MartingaleCLT
import CovarianceLoss.ExternalLimit.Comparison












namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse
open scoped Topology RealInnerProductSpace NNReal

universe u

theorem sum_range_ite_Ico (f : ℕ → ℝ) (N n : ℕ) :
    ∑ i ∈ range n, (if N ≤ i ∧ i < n then f i else 0) = ∑ i ∈ Ico N n, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range, mem_Ico]
  omega

theorem norm_star_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) : ‖star T‖ = ‖T‖ := by
  rw [ContinuousLinearMap.star_eq_adjoint,
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H) (F := H)).norm_map]

variable {E : Type u} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {P : Measure E} [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] (R : GainRecursion P H) (G Sg : H →L[ℝ] H) (u : H)
  (N n : ℕ) {ρ : ℝ}

 
noncomputable def rowVec (j : ℕ) (x : Fin j → E) : H :=
  star (windowProd G (j + 1) n * R.gain j x) u

 
noncomputable def rowFun (j : ℕ) (x : Fin j → E) (y : E) : ℝ :=
  if N ≤ j ∧ j < n then √(n : ℝ) * (((j : ℝ) + 1)⁻¹ * ⟪rowVec R G u n j x, R.noise y⟫) else 0

 
noncomputable def gainCov (ω : ℕ → E) (j : ℕ) : H →L[ℝ] H :=
  R.gainAt j ω * Sg * star (R.gainAt j ω)

omit [Fintype E] [MeasurableSingletonClass E] [IsProbabilityMeasure P] in
theorem inner_rowVec (j : ℕ) (x : Fin j → E) (v : H) :
    ⟪rowVec R G u n j x, v⟫ = ⟪u, windowProd G (j + 1) n (R.gain j x v)⟫ := by
  rw [rowVec, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem nextMean_rowFun (j : ℕ) (x : Fin j → E) : nextMean P (rowFun R G u N n) j x = 0 := by
  unfold nextMean rowFun
  split_ifs
  · rw [integral_const_mul, integral_const_mul, integral_inner Integrable.of_finite,
      R.integral_noise, inner_zero_right, mul_zero, mul_zero]
  · rw [integral_zero]

 
theorem centredSum_rowFun (ω : ℕ → E) :
    centredSum P (rowFun R G u N n) n ω = √(n : ℝ) * ⟪u, cmp R G N n ω⟫ := by
  have h1 : ∀ i, rowFun R G u N n i (samplePrefix i ω) (ω i) -
      nextMean P (rowFun R G u N n) i (samplePrefix i ω) =
      if N ≤ i ∧ i < n then √(n : ℝ) *
        ⟪u, ((i : ℝ) + 1)⁻¹ • windowProd G (i + 1) n (R.gainAt i ω (R.noise (ω i)))⟫ else 0 := by
    intro i
    rw [nextMean_rowFun, sub_zero, rowFun]
    split_ifs
    · rw [inner_rowVec, real_inner_smul_right]
      rfl
    · rfl
  rw [centredSum, cmp, inner_sum, mul_sum]
  simp only [h1]
  exact sum_range_ite_Ico _ N n

variable {Sg} in
theorem nextVariance_rowFun (hSg : ∀ w, ∫ y, ⟪w, R.noise y⟫ ^ 2 ∂P = ⟪w, Sg w⟫) (j : ℕ)
    (x : Fin j → E) :
    nextVariance P (rowFun R G u N n) j x = if N ≤ j ∧ j < n then
      (n : ℝ) * ((((j : ℝ) + 1)⁻¹) ^ 2 * ⟪u, (windowProd G (j + 1) n *
        (R.gain j x * Sg * star (R.gain j x)) * star (windowProd G (j + 1) n)) u⟫) else 0 := by
  unfold nextVariance
  simp only [nextMean_rowFun, sub_zero, Real.norm_eq_abs, sq_abs]
  unfold rowFun
  split_ifs
  · have e : ∀ y, (√(n : ℝ) * (((j : ℝ) + 1)⁻¹ * ⟪rowVec R G u n j x, R.noise y⟫)) ^ 2 =
        (n : ℝ) * ((((j : ℝ) + 1)⁻¹) ^ 2 * ⟪rowVec R G u n j x, R.noise y⟫ ^ 2) := fun y => by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp only [e]
    rw [integral_const_mul, integral_const_mul, hSg]
    congr 2
    rw [rowVec, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, star_mul]
    rfl
  · simp

variable {Sg} in
 
theorem sum_nextVariance_rowFun (hSg : ∀ w, ∫ y, ⟪w, R.noise y⟫ ^ 2 ∂P = ⟪w, Sg w⟫)
    (ω : ℕ → E) :
    ∑ j ∈ range n, nextVariance P (rowFun R G u N n) j (samplePrefix j ω) =
      ⟪u, ((n : ℝ) • covSum G (gainCov R Sg ω) N n) u⟫ := by
  simp only [nextVariance_rowFun R G u N n hSg]
  rw [sum_range_ite_Ico, smul_apply, real_inner_smul_right, covSum, sum_apply, inner_sum,
    mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_apply, real_inner_smul_right]
  rfl

omit [Fintype E] [MeasurableSingletonClass E] [IsProbabilityMeasure P] in
variable {G N} in
 
theorem norm_rowFun_le (hρ : 1 / 2 < ρ) (hN : startTime ρ ≤ N)
    (hG : ∀ n, N ≤ n → ‖1 - ((n : ℝ) + 1)⁻¹ • G‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹) (j : ℕ)
    (x : Fin j → E) (y : E) :
    ‖rowFun R G u N n j x y‖ ≤
      √((‖u‖ * R.gainBound * R.noiseBound) ^ 2 * incBound (ρ - 1 / 2) n) := by
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  unfold rowFun
  split_ifs with hc
  · have h1 := sq_norm_windowProd_le hρ hN hG hc.1 hc.2
    have h0 : 0 ≤ ‖windowProd G (j + 1) n‖ * R.gainBound * ‖u‖ :=
      mul_nonneg (mul_nonneg (norm_nonneg _) R.gainBound_nonneg) (norm_nonneg _)
    have h2 : ‖rowVec R G u n j x‖ ≤ ‖windowProd G (j + 1) n‖ * R.gainBound * ‖u‖ := by
      rw [rowVec]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_star_eq]
      exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (R.norm_gain_le j x) (norm_nonneg _))) (norm_nonneg _)
    have h3 : |⟪rowVec R G u n j x, R.noise y⟫| ≤
        ‖windowProd G (j + 1) n‖ * R.gainBound * ‖u‖ * R.noiseBound :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul h2 (R.norm_noise_le y) (norm_nonneg _) h0)
    have h4 : ⟪rowVec R G u n j x, R.noise y⟫ ^ 2 ≤
        (‖windowProd G (j + 1) n‖ * R.gainBound * ‖u‖ * R.noiseBound) ^ 2 :=
      sq_le_sq' (neg_le_of_abs_le h3) (le_of_abs_le h3)
    have h5 : (0 : ℝ) ≤ (n : ℝ) * (((j : ℝ) + 1)⁻¹) ^ 2 := by positivity
    calc (√(n : ℝ) * (((j : ℝ) + 1)⁻¹ * ⟪rowVec R G u n j x, R.noise y⟫)) ^ 2
        = (n : ℝ) * (((j : ℝ) + 1)⁻¹) ^ 2 * ⟪rowVec R G u n j x, R.noise y⟫ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          ring
      _ ≤ (n : ℝ) * (((j : ℝ) + 1)⁻¹) ^ 2 *
            (‖windowProd G (j + 1) n‖ * R.gainBound * ‖u‖ * R.noiseBound) ^ 2 :=
          mul_le_mul_of_nonneg_left h4 h5
      _ = (‖u‖ * R.gainBound * R.noiseBound) ^ 2 *
            ((n : ℝ) * ((((j : ℝ) + 1)⁻¹) ^ 2 * ‖windowProd G (j + 1) n‖ ^ 2)) := by ring
      _ ≤ (‖u‖ * R.gainBound * R.noiseBound) ^ 2 * incBound (ρ - 1 / 2) n :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  · rw [zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg _) (incBound_nonneg _ _)

variable {G Sg N} in



theorem tendsto_law_cmp {V : H →L[ℝ] H} (hρ : 1 / 2 < ρ) (hN : startTime ρ ≤ N)
    (hG : ∀ n, N ≤ n → ‖1 - ((n : ℝ) + 1)⁻¹ • G‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹)
    (hlim : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => R.gainAt n ω) atTop (𝓝 G))
    (hSg : ∀ w, ∫ y, ⟪w, R.noise y⟫ ^ 2 ∂P = ⟪w, Sg w⟫)
    (hV : G * V + V * star G - V = G * Sg * star G) (hu : 0 ≤ ⟪u, V u⟫) :
    Tendsto (fun n : ℕ => ((Measure.infinitePi fun _ : ℕ => P).map
      fun ω => √(n : ℝ) * ⟪u, cmp R G N n ω⟫).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (⟪u, V u⟫).toNNReal).toProbabilityMeasure) := by
  have : Nonempty E := P.nonempty_of_neZero
  have hκ : 0 < ρ - 1 / 2 := by linarith
  have hrow (n : ℕ) := martingaleRow_centredSum (P := P) (g := rowFun R G u N n)
    (C := √((‖u‖ * R.gainBound * R.noiseBound) ^ 2 * incBound (ρ - 1 / 2) n))
    (fun i => StronglyMeasurable.of_discrete) (norm_rowFun_le R u n hρ hN hG) n
  have hb : Tendsto (fun n =>
      2 * √((‖u‖ * R.gainBound * R.noiseBound) ^ 2 * incBound (ρ - 1 / 2) n)) atTop (𝓝 0) := by
    have h1 := (tendsto_incBound hκ).const_mul ((‖u‖ * R.gainBound * R.noiseBound) ^ 2)
    have h2 := ((Real.continuous_sqrt.tendsto _).comp h1).const_mul 2
    simpa using h2
  have hcov : ∀ ω j, ‖gainCov R Sg ω j - G * Sg * star G‖ ≤
      R.gainBound ^ 2 * ‖Sg‖ + ‖G * Sg * star G‖ := fun ω j => by
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    calc ‖R.gainAt j ω * Sg * star (R.gainAt j ω)‖
        ≤ ‖R.gainAt j ω‖ * ‖Sg‖ * ‖star (R.gainAt j ω)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖R.gainAt j ω‖ ^ 2 * ‖Sg‖ := by
          rw [norm_star_eq]
          ring
      _ ≤ R.gainBound ^ 2 * ‖Sg‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (R.norm_gain_le j _) 2)
            (norm_nonneg _)
  have hM : ∀ n, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      ∑ j ∈ range n, nextVariance P (rowFun R G u N n) j (samplePrefix j ω) ≤
        ‖u‖ ^ 2 * (max ‖V‖ ((R.gainBound ^ 2 * ‖Sg‖ + ‖G * Sg * star G‖ +
          ‖G * V * star G - G * Sg * star G‖) / (ρ - 1 / 2)) + ‖V‖) := fun n =>
    ae_of_all _ fun ω => by
      rw [sum_nextVariance_rowFun R G u N n hSg ω]
      rcases le_total N n with h | h
      · have h1 := norm_scaled_covSum_le (C := gainCov R Sg ω) hρ hV hN hG
          (fun n _ => hcov ω n) n h
        have h2 : ‖(n : ℝ) • covSum G (gainCov R Sg ω) N n‖ ≤
            max ‖V‖ ((R.gainBound ^ 2 * ‖Sg‖ + ‖G * Sg * star G‖ +
              ‖G * V * star G - G * Sg * star G‖) / (ρ - 1 / 2)) + ‖V‖ := by
          calc ‖(n : ℝ) • covSum G (gainCov R Sg ω) N n‖
              = ‖((n : ℝ) • covSum G (gainCov R Sg ω) N n - V) + V‖ := by rw [sub_add_cancel]
            _ ≤ ‖(n : ℝ) • covSum G (gainCov R Sg ω) N n - V‖ + ‖V‖ := norm_add_le _ _
            _ ≤ _ := add_le_add h1 le_rfl
        calc ⟪u, ((n : ℝ) • covSum G (gainCov R Sg ω) N n) u⟫
            ≤ ‖u‖ * ‖((n : ℝ) • covSum G (gainCov R Sg ω) N n) u‖ := real_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖(n : ℝ) • covSum G (gainCov R Sg ω) N n‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ‖u‖ * ((max ‖V‖ ((R.gainBound ^ 2 * ‖Sg‖ + ‖G * Sg * star G‖ +
                ‖G * V * star G - G * Sg * star G‖) / (ρ - 1 / 2)) + ‖V‖) * ‖u‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
                (norm_nonneg _)
          _ = _ := by ring
      · rw [covSum_of_le _ _ h, smul_zero, zero_apply, inner_zero_right]
        exact mul_nonneg (sq_nonneg _)
          (add_nonneg (le_max_of_le_left (norm_nonneg _)) (norm_nonneg _))
  have hae : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n =>
      ∑ j ∈ range n, nextVariance P (rowFun R G u N n) j (samplePrefix j ω)) atTop
      (𝓝 ⟪u, V u⟫) := by
    filter_upwards [hlim] with ω hω
    have hstar : Tendsto (fun j => star (R.gainAt j ω)) atTop (𝓝 (star G)) := by
      simp only [ContinuousLinearMap.star_eq_adjoint]
      exact ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous.tendsto G).comp hω
    have hC : Tendsto (gainCov R Sg ω) atTop (𝓝 (G * Sg * star G)) :=
      (hω.mul_const Sg).mul hstar
    have h1 := tendsto_scaled_covSum hρ hV hN le_rfl hG hC
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) • covSum G (gainCov R Sg ω) N n) u) atTop
        (𝓝 (V u)) := ((ContinuousLinearMap.apply ℝ H u).continuous.tendsto V).comp h1
    refine (tendsto_const_nhds.inner h2).congr fun n => ?_
    exact (sum_nextVariance_rowFun R G u N n hSg ω).symm
  have hv : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ε ≤ |∑ j ∈ range n, nextVariance P (rowFun R G u N n) j (samplePrefix j ω) -
        (((⟪u, V u⟫).toNNReal : ℝ≥0) : ℝ)|}) atTop (𝓝 0) := by
    rw [Real.coe_toNNReal _ hu]
    have h3 := tendstoInMeasure_of_tendsto_ae (μ := Measure.infinitePi fun _ : ℕ => P)
      (f := fun n ω => ∑ j ∈ range n, nextVariance P (rowFun R G u N n) j (samplePrefix j ω))
      (g := fun _ => ⟪u, V u⟫)
      (fun n => (Finset.stronglyMeasurable_fun_sum _ fun j _ =>
        stronglyMeasurable_comp_samplePrefix _).aestronglyMeasurable) hae
    rw [tendstoInMeasure_iff_norm] at h3
    intro ε hε
    simpa [Real.norm_eq_abs] using h3 ε hε
  have hclt := tendsto_martingaleRow_gaussianReal
    (μ := fun _ : ℕ => Measure.infinitePi fun _ : ℕ => P)
    (ℱ := fun _ => prefixFiltration E) (S := fun n => centredSum P (rowFun R G u N n))
    (v := fun n k ω => nextVariance P (rowFun R G u N n) k (samplePrefix k ω))
    (b := fun n => 2 * √((‖u‖ * R.gainBound * R.noiseBound) ^ 2 * incBound (ρ - 1 / 2) n))
    (K := fun n => n) (w := (⟪u, V u⟫).toNNReal) hrow (fun n => by positivity) hb hM hv
  refine hclt.congr fun n => ?_
  have e : centredSum P (rowFun R G u N n) n = fun ω => √(n : ℝ) * ⟪u, cmp R G N n ω⟫ :=
    funext (centredSum_rowFun R G u N n)
  simp only [e]

end CovarianceLoss.ExternalLimit
