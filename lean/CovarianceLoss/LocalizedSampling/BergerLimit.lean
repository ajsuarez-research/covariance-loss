import CovarianceLoss.LocalizedSampling.BergerHypotheses
import CovarianceLoss.LocalizedSampling.BrownianMoments


















namespace CovarianceLoss.LocalizedSampling

open MeasureTheory Filter Function Set SpectralCollapse ExternalLimit
open scoped Topology RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A Γ : H →L[ℝ] H} {C ρ : ℝ}

section Powers

 
theorem stronglyMeasurable_algPow (A : H →L[ℝ] H) : StronglyMeasurable (algPow A) := by
  have : NormedAlgebra ℚ (H →L[ℝ] H) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp_stronglyMeasurable
    (Real.measurable_log.stronglyMeasurable.smul_const A)

 
theorem norm_algPow_sub_one_le_rpow {s : ℝ} (hs : 0 < s) (h : ‖algPow A s‖ ≤ C * s ^ ρ) :
    ‖algPow (A - 1) s‖ ≤ C * s ^ (ρ - 1) := by
  rw [algPow_sub_one A hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
    Real.rpow_sub_one hs.ne']
  calc s⁻¹ * ‖algPow A s‖ ≤ s⁻¹ * (C * s ^ ρ) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hs.le)
    _ = _ := by ring

 
theorem hasDerivAt_star_algPow (D : H →L[ℝ] H) (u : H) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => star (algPow D s) u) (star (D * algPow (D - 1) s) u) s := by
  have h1 : HasDerivAt (algPow D) (D * algPow (D - 1) s) s := by
    have h := (hasDerivAt_exp_smul_const' D (Real.log s)).scomp s (Real.hasDerivAt_log hs.ne')
    rw [algPow_sub_one D hs, mul_smul_comm]
    exact h
  exact (ContinuousLinearMap.apply ℝ H u).hasFDerivAt.comp_hasDerivAt s h1.star

end Powers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → H}



theorem sqrt_moment_weightedPath_le (hW : BrownianMoments P Γ W) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (h : ‖algPow A s‖ ≤ C * s ^ ρ) (u : H) :
    √(∫ ω, ⟪u, algPow (A - 1) s (W s ω)⟫ ^ 2 ∂P) ≤ √‖Γ‖ * C * ‖u‖ * s ^ (ρ - 1 / 2) := by
  have h1 := hW.sqrt_moment_le hs (star (algPow (A - 1) s) u)
  simp only [inner_star_apply] at h1
  refine h1.trans ?_
  have h2 : ‖star (algPow (A - 1) s) u‖ ≤ C * s ^ (ρ - 1) * ‖u‖ := by
    refine ((star (algPow (A - 1) s)).le_opNorm u).trans ?_
    rw [norm_star_eq]
    exact mul_le_mul_of_nonneg_right (norm_algPow_sub_one_le_rpow hs.1 h) (norm_nonneg _)
  have h3 : √s * s ^ (ρ - 1) = s ^ (ρ - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs.1]
    congr 1
    ring
  calc √‖Γ‖ * (√s * ‖star (algPow (A - 1) s) u‖)
      ≤ √‖Γ‖ * (√s * (C * s ^ (ρ - 1) * ‖u‖)) := by gcongr
    _ = √‖Γ‖ * C * ‖u‖ * (√s * s ^ (ρ - 1)) := by ring
    _ = _ := by rw [h3]



noncomputable def bergerLimit (A : H →L[ℝ] H) (W : ℝ → Ω → H) (ω : Ω) : H :=
  W 1 ω - (A - 1) (∫ s in Ioo (0 : ℝ) 1, algPow (A - 1 - 1) s (W s ω))

 
noncomputable def endpointMeasure : Measure ℝ :=
  Measure.dirac 1 + volume.restrict (Ioo (0 : ℝ) 1)

noncomputable instance : IsFiniteMeasure endpointMeasure := by
  unfold endpointMeasure
  infer_instance

theorem ae_endpointMeasure : ∀ᵐ s ∂endpointMeasure, s ∈ Ioc (0 : ℝ) 1 := by
  refine ae_add_measure_iff.2 ⟨(ae_dirac_iff measurableSet_Ioc).2 ⟨one_pos, le_rfl⟩, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact ⟨hs.1, hs.2.le⟩



noncomputable def endpointWeight (A : H →L[ℝ] H) (u : H) (s : ℝ) : H :=
  if s = 1 then u else -(star ((A - 1) * algPow (A - 1 - 1) s) u)

theorem stronglyMeasurable_endpointWeight (A : H →L[ℝ] H) (u : H) :
    StronglyMeasurable (endpointWeight A u) := by
  refine StronglyMeasurable.ite (measurableSet_singleton 1) stronglyMeasurable_const ?_
  have h1 : StronglyMeasurable fun s => star ((A - 1) * algPow (A - 1 - 1) s) :=
    continuous_star.comp_stronglyMeasurable
      (stronglyMeasurable_const.mul (stronglyMeasurable_algPow _))
  exact ((ContinuousLinearMap.apply ℝ H u).continuous.comp_stronglyMeasurable h1).neg

theorem norm_star_mul_algPow_le {s : ℝ} (hs : 0 < s) (h : ‖algPow A s‖ ≤ C * s ^ ρ)
    (D : H →L[ℝ] H) (u : H) :
    ‖star (D * algPow (A - 1 - 1) s) u‖ ≤ ‖D‖ * C * ‖u‖ * s ^ (ρ - 2) := by
  have h1 := norm_algPow_sub_one_le_rpow hs (norm_algPow_sub_one_le_rpow hs h)
  refine ((star (D * algPow (A - 1 - 1) s)).le_opNorm u).trans ?_
  rw [norm_star_eq]
  calc ‖D * algPow (A - 1 - 1) s‖ * ‖u‖ ≤ ‖D‖ * (C * s ^ (ρ - 1 - 1)) * ‖u‖ := by
        refine mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := by
        rw [show ρ - 1 - 1 = ρ - 2 by ring]
        ring

theorem integrableOn_rpow_weight (hρ : 1 / 2 < ρ) (c : ℝ) :
    IntegrableOn (fun s : ℝ => c * s ^ (ρ - 3 / 2)) (Ioo 0 1) := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (show -1 < ρ - 3 / 2 by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  exact h.const_mul c

theorem sqrt_mul_rpow {s : ℝ} (hs : 0 < s) : √s * s ^ (ρ - 2) = s ^ (ρ - 3 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs]
  congr 1
  ring

theorem integrable_endpointWeight (hρ : 1 / 2 < ρ)
    (hA : ∀ s ∈ Ioc (0 : ℝ) 1, ‖algPow A s‖ ≤ C * s ^ ρ) (u : H) :
    Integrable (fun s => √s * ‖endpointWeight A u s‖) endpointMeasure := by
  have hm : StronglyMeasurable fun s => √s * ‖endpointWeight A u s‖ :=
    Real.continuous_sqrt.stronglyMeasurable.mul (stronglyMeasurable_endpointWeight A u).norm
  refine integrable_add_measure.2 ⟨integrable_dirac (by simp), ?_⟩
  refine (integrableOn_rpow_weight hρ (‖A - 1‖ * C * ‖u‖)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_of_nonneg (by positivity), endpointWeight, ite_eq_right hs.2.ne, norm_neg]
  calc √s * ‖star ((A - 1) * algPow (A - 1 - 1) s) u‖
      ≤ √s * (‖A - 1‖ * C * ‖u‖ * s ^ (ρ - 2)) :=
        mul_le_mul_of_nonneg_left (norm_star_mul_algPow_le hs.1 (hA s ⟨hs.1, hs.2.le⟩) _ _)
          (Real.sqrt_nonneg _)
    _ = ‖A - 1‖ * C * ‖u‖ * (√s * s ^ (ρ - 2)) := by ring
    _ = _ := by rw [sqrt_mul_rpow hs.1]



theorem integral_tail_endpointWeight (hρ : 1 / 2 < ρ)
    (hA : ∀ s ∈ Ioc (0 : ℝ) 1, ‖algPow A s‖ ≤ C * s ^ ρ) (u : H) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫ s, (Ioi r).indicator (endpointWeight A u) s ∂endpointMeasure =
      star (algPow (A - 1) r) u := by
  have hi := integrable_tail (ν := endpointMeasure) (stronglyMeasurable_endpointWeight A u)
    (integrable_endpointWeight hρ hA u) hr.1
  have h1 : ∫ s, (Ioi r).indicator (endpointWeight A u) s ∂Measure.dirac (1 : ℝ) = u := by
    rw [integral_dirac, indicator_of_mem (show (1 : ℝ) ∈ Ioi r from hr.2), endpointWeight,
      ite_eq_left rfl]
  have h2 : Ioo (0 : ℝ) 1 ∩ Ioi r = Ioo r 1 := by
    ext s
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hr.1.trans h.1, h.2⟩, h.1⟩⟩
  have h3 : ∫ s in Ioo r 1, star ((A - 1) * algPow (A - 1 - 1) s) u =
      u - star (algPow (A - 1) r) u := by
    have hpos (s : ℝ) (hs : s ∈ uIcc r 1) : 0 < s := by
      rw [uIcc_of_le hr.2.le] at hs
      exact hr.1.trans_le hs.1
    have hc : ContinuousOn (fun s => star ((A - 1) * algPow (A - 1 - 1) s) u) (uIcc r 1) := by
      have h4 : ContinuousOn (fun s => star ((A - 1) * algPow (A - 1 - 1) s)) (uIcc r 1) :=
        continuous_star.comp_continuousOn
          (continuousOn_const.mul ((continuousOn_algPow (A - 1 - 1)).mono hpos))
      exact (ContinuousLinearMap.apply ℝ H u).continuous.comp_continuousOn h4
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hasDerivAt_star_algPow (A - 1) u (hpos s hs)) hc.intervalIntegrable
    rw [intervalIntegral.integral_of_le hr.2.le, integral_Ioc_eq_integral_Ioo, algPow_one,
      star_one] at h5
    exact h5
  unfold endpointMeasure at hi ⊢
  rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure, h1,
    setIntegral_indicator measurableSet_Ioi, h2]
  have h6 : ∫ s in Ioo r 1, endpointWeight A u s =
      ∫ s in Ioo r 1, -(star ((A - 1) * algPow (A - 1 - 1) s) u) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs => ite_eq_right hs.2.ne
  rw [h6, integral_neg, h3]
  abel

variable [IsProbabilityMeasure P]

 
theorem ae_integrable_weightedPath [FiniteDimensional ℝ H] (hW : BrownianMoments P Γ W)
    (hρ : 1 / 2 < ρ) (hA : ∀ s ∈ Ioc (0 : ℝ) 1, ‖algPow A s‖ ≤ C * s ^ ρ) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s => algPow (A - 1 - 1) s (W s ω)) (Ioo 0 1) := by
  set b := stdOrthonormalBasis ℝ H
  have hm (j) : StronglyMeasurable fun s => star (1 * algPow (A - 1 - 1) s) (b j) := by
    have h1 : StronglyMeasurable fun s => star (1 * algPow (A - 1 - 1) s) :=
      continuous_star.comp_stronglyMeasurable
        (stronglyMeasurable_const.mul (stronglyMeasurable_algPow _))
    exact (ContinuousLinearMap.apply ℝ H (b j)).continuous.comp_stronglyMeasurable h1
  have hν : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), s ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact ⟨hs.1, hs.2.le⟩
  have hb (j) : Integrable (fun s => √s * ‖star (1 * algPow (A - 1 - 1) s) (b j)‖)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (integrableOn_rpow_weight hρ (‖(1 : H →L[ℝ] H)‖ * C * ‖b j‖)).mono'
      (Real.continuous_sqrt.stronglyMeasurable.mul (hm j).norm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (by positivity)]
    calc √s * ‖star (1 * algPow (A - 1 - 1) s) (b j)‖
        ≤ √s * (‖(1 : H →L[ℝ] H)‖ * C * ‖b j‖ * s ^ (ρ - 2)) :=
          mul_le_mul_of_nonneg_left (norm_star_mul_algPow_le hs.1 (hA s ⟨hs.1, hs.2.le⟩) _ _)
            (Real.sqrt_nonneg _)
      _ = ‖(1 : H →L[ℝ] H)‖ * C * ‖b j‖ * (√s * s ^ (ρ - 2)) := by ring
      _ = _ := by rw [sqrt_mul_rpow hs.1]
  have h1 : ∀ᵐ ω ∂P, ∀ j, Integrable
      (fun s => ⟪star (1 * algPow (A - 1 - 1) s) (b j), W s ω⟫) (volume.restrict (Ioo 0 1)) :=
    ae_all_iff.2 fun j => (hW.integrable_weighted (hm j) hν (hb j)).prod_left_ae
  filter_upwards [h1] with ω hω
  have e : (fun s => algPow (A - 1 - 1) s (W s ω)) = fun s =>
      ∑ j, ⟪star (1 * algPow (A - 1 - 1) s) (b j), W s ω⟫ • b j := by
    funext s
    simp only [inner_star_apply, one_mul]
    exact (b.sum_repr' _).symm
  rw [IntegrableOn, e]
  exact integrable_finsetSum _ fun j _ => (hω j).smul_const (b j)

 
theorem ae_inner_bergerLimit [FiniteDimensional ℝ H] (hW : BrownianMoments P Γ W)
    (hρ : 1 / 2 < ρ) (hA : ∀ s ∈ Ioc (0 : ℝ) 1, ‖algPow A s‖ ≤ C * s ^ ρ) (u : H) :
    ∀ᵐ ω ∂P, ⟪u, bergerLimit A W ω⟫ =
      ∫ s, ⟪endpointWeight A u s, W s ω⟫ ∂endpointMeasure := by
  filter_upwards [(hW.integrable_weighted (stronglyMeasurable_endpointWeight A u)
    ae_endpointMeasure (integrable_endpointWeight hρ hA u)).prod_left_ae,
    ae_integrable_weightedPath hW hρ hA] with ω h1 h2
  have h1' : Integrable (fun s => ⟪endpointWeight A u s, W s ω⟫) endpointMeasure := h1
  unfold endpointMeasure at h1' ⊢
  rw [integral_add_measure h1'.left_of_add_measure h1'.right_of_add_measure, integral_dirac,
    endpointWeight, ite_eq_left rfl]
  have h3 : ∫ s in Ioo (0 : ℝ) 1, ⟪endpointWeight A u s, W s ω⟫ =
      ∫ s in Ioo (0 : ℝ) 1, -⟪star (A - 1) u, algPow (A - 1 - 1) s (W s ω)⟫ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    simp only [endpointWeight, ite_eq_right hs.2.ne, inner_neg_left, inner_star_apply]
    rfl
  rw [h3, integral_neg, integral_inner h2, inner_star_apply, bergerLimit, inner_sub_right,
    sub_eq_add_neg]



theorem integral_sq_bergerLimit [FiniteDimensional ℝ H] (hW : BrownianMoments P Γ W)
    (hρ : 1 / 2 < ρ) (hA : ∀ s ∈ Ioc (0 : ℝ) 1, ‖algPow A s‖ ≤ C * s ^ ρ) (u : H) :
    ∫ ω, ⟪u, bergerLimit A W ω⟫ ^ 2 ∂P = Scheme.limitVariance A Γ u := by
  have h1 : ∫ ω, ⟪u, bergerLimit A W ω⟫ ^ 2 ∂P =
      ∫ ω, (∫ s, ⟪endpointWeight A u s, W s ω⟫ ∂endpointMeasure) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_inner_bergerLimit hW hρ hA u] with ω hω
    rw [hω]
  rw [h1, hW.integral_sq (stronglyMeasurable_endpointWeight A u) ae_endpointMeasure
    (integrable_endpointWeight hρ hA u), Scheme.limitVariance, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp only [integral_tail_endpointWeight hρ hA u hr]
  rfl

 
theorem integral_bergerLimit [FiniteDimensional ℝ H] (hW : BrownianMoments P Γ W)
    (hρ : 1 / 2 < ρ) (hA : ∀ s ∈ Ioc (0 : ℝ) 1, ‖algPow A s‖ ≤ C * s ^ ρ) (u : H) :
    ∫ ω, ⟪u, bergerLimit A W ω⟫ ∂P = 0 := by
  rw [integral_congr_ae (ae_inner_bergerLimit hW hρ hA u)]
  exact hW.integral_eq_zero (stronglyMeasurable_endpointWeight A u) ae_endpointMeasure
    (integrable_endpointWeight hρ hA u)

section Matrix

open Matrix CovarianceOrder

variable {m : Type*} [Fintype m] [DecidableEq m]

 
theorem exists_norm_algPow_le {A : Matrix m m ℝ} {ρ' : ℝ}
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), ρ' < z.re) :
    ∃ C, ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖algPow (toEuclideanCLM (n := m) (𝕜 := ℝ) A) s‖ ≤ C * s ^ ρ' := by
  obtain ⟨G, hG, hco⟩ := exists_lyapunov_norm hs
  obtain ⟨T, T', hTT', hT'T, -, hin⟩ := exists_sqrt_coordinates hG
  set A₀ := toEuclideanCLM (n := m) (𝕜 := ℝ) A
  refine ⟨‖T'‖ * ‖T‖, fun s hs => ?_⟩
  have hlog : 0 ≤ -Real.log s := neg_nonneg.2 (Real.log_nonpos hs.1.le hs.2)
  have h1 : ‖algPow (T * A₀ * T') s‖ ≤ s ^ ρ' := by
    have h := norm_exp_neg_le (coercive_coordinates hco hTT' hin) hlog
    rw [neg_smul_neg] at h
    refine h.trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hs.1]
    congr 1
    ring
  have h2 : algPow A₀ s = T' * algPow (T * A₀ * T') s * T := by
    rw [algPow_conj hTT' hT'T]
    calc algPow A₀ s = (T' * T) * algPow A₀ s * (T' * T) := by rw [hT'T, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  rw [h2]
  calc ‖T' * algPow (T * A₀ * T') s * T‖ ≤ ‖T'‖ * ‖algPow (T * A₀ * T') s‖ * ‖T‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖T'‖ * s ^ ρ' * ‖T‖ := by gcongr
    _ = _ := by ring





theorem moments_bergerLimit {A Γ V : Matrix m m ℝ} {W : ℝ → Ω → EuclideanSpace ℝ m}
    (hW : BrownianMoments P (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ) W)
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = Γ) (u : EuclideanSpace ℝ m) :
    ∫ ω, ⟪u, bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) A) W ω⟫ ∂P = 0 ∧
      ∫ ω, ⟪u, bergerLimit (toEuclideanCLM (n := m) (𝕜 := ℝ) A) W ω⟫ ^ 2 ∂P =
        u.ofLp ⬝ᵥ V *ᵥ u.ofLp := by
  obtain ⟨ρ', hρ', hAρ⟩ := exists_half_lt_re hs
  obtain ⟨C, hC⟩ := exists_norm_algPow_le hAρ
  refine ⟨integral_bergerLimit hW hρ' hC u, ?_⟩
  rw [integral_sq_bergerLimit hW hρ' hC u, limitVariance_eq hs hV]

end Matrix

end CovarianceLoss.LocalizedSampling
