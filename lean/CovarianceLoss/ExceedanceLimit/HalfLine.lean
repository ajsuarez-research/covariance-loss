import CovarianceLoss.ExceedanceLimit.HjortFenstad
import CovarianceLoss.LocalizedSampling.VectorBrownian
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

















namespace CovarianceLoss.ExceedanceLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.HilbertCoupling CovarianceLoss.LocalizedSampling
open CovarianceLoss.ExceedanceCounts
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {Ω H : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {Γ : H →L[ℝ] H} {W : ℝ → Ω → H}

 
noncomputable def halfLinePath (W : ℝ → Ω → H) (t : ℝ≥0) (ω : Ω) : H :=
  if t = 0 then 0 else (1 + (t : ℝ)) • W (t / (1 + t)) ω - (t : ℝ) • W 1 ω

omit [MeasurableSpace Ω] [InnerProductSpace ℝ H] in
theorem time_mem {t : ℝ≥0} (ht : t ≠ 0) : (t : ℝ) / (1 + t) ∈ Set.Ioc (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

omit [MeasurableSpace Ω] in
theorem inner_halfLinePath {t : ℝ≥0} (ht : t ≠ 0) (x : H) (ω : Ω) :
    ⟪x, halfLinePath W t ω⟫ = (1 + (t : ℝ)) * ⟪x, W (t / (1 + t)) ω⟫ - t * ⟪x, W 1 ω⟫ := by
  rw [halfLinePath, ite_eq_right ht, inner_sub_right, real_inner_smul_right, real_inner_smul_right]

omit [MeasurableSpace Ω] in
theorem halfLinePath_zero (ω : Ω) : halfLinePath W 0 ω = 0 := by simp [halfLinePath]

omit [MeasurableSpace Ω] in
 
theorem continuous_halfLinePath {ω : Ω} (h0 : W 0 ω = 0) (hc : Continuous fun s => W s ω) :
    Continuous fun t => halfLinePath W t ω := by
  have h1 : (fun t : ℝ≥0 => halfLinePath W t ω) =
      fun t : ℝ≥0 => (1 + (t : ℝ)) • W (t / (1 + t)) ω - (t : ℝ) • W 1 ω := by
    funext t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [halfLinePath_zero, h0]
    · rw [halfLinePath, ite_eq_right ht]
  have h2 : Continuous fun t : ℝ≥0 => (t : ℝ) / (1 + t) :=
    NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe) fun t => by positivity
  rw [h1]
  exact ((continuous_const.add NNReal.continuous_coe).smul (hc.comp h2)).sub
    (NNReal.continuous_coe.smul continuous_const)

 
theorem integral_four_terms {f₁ f₂ f₃ f₄ : Ω → ℝ} (h₁ : Integrable f₁ Q) (h₂ : Integrable f₂ Q)
    (h₃ : Integrable f₃ Q) (h₄ : Integrable f₄ Q) :
    ∫ ω, (f₁ ω - f₂ ω - f₃ ω + f₄ ω) ∂Q =
      ∫ ω, f₁ ω ∂Q - ∫ ω, f₂ ω ∂Q - ∫ ω, f₃ ω ∂Q + ∫ ω, f₄ ω ∂Q := by
  have h5 : Integrable (fun ω => f₁ ω - f₂ ω) Q := h₁.sub h₂
  have h6 : Integrable (fun ω => f₁ ω - f₂ ω - f₃ ω) Q := h5.sub h₃
  rw [integral_add h6 h₄, integral_sub h5 h₃, integral_sub h₁ h₂]

section Moments

variable (hW : BrownianMoments Q Γ W)

include hW

theorem memLp_inner_halfLinePath (t : ℝ≥0) (x : H) :
    MemLp (fun ω => ⟪x, halfLinePath W t ω⟫) 2 Q := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [halfLinePath_zero, inner_zero_right]
    exact MemLp.zero
  · simp only [inner_halfLinePath ht]
    exact ((hW.memLp _ (time_mem ht) x).const_mul _).sub
      ((hW.memLp 1 (by simp) x).const_mul _)

theorem integral_inner_halfLinePath [IsFiniteMeasure Q] (t : ℝ≥0) (x : H) :
    ∫ ω, ⟪x, halfLinePath W t ω⟫ ∂Q = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [halfLinePath_zero, inner_zero_right, integral_zero]
  · simp only [inner_halfLinePath ht]
    rw [integral_sub (((hW.memLp _ (time_mem ht) x).integrable one_le_two).const_mul _)
      (((hW.memLp 1 (by simp) x).integrable one_le_two).const_mul _), integral_const_mul,
      integral_const_mul, hW.centred _ (time_mem ht), hW.centred 1 (by simp)]
    ring

 
theorem integral_inner_mul_halfLinePath (s t : ℝ≥0) (x y : H) :
    ∫ ω, ⟪x, halfLinePath W s ω⟫ * ⟪y, halfLinePath W t ω⟫ ∂Q =
      min (s : ℝ) t * ⟪x, Γ y⟫ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [halfLinePath_zero, inner_zero_right, zero_mul, integral_zero, NNReal.coe_zero]
    rw [min_eq_left t.coe_nonneg, zero_mul]
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [halfLinePath_zero, inner_zero_right, mul_zero, integral_zero, NNReal.coe_zero]
    rw [min_eq_right s.coe_nonneg, zero_mul]
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by simp
  have hs' := time_mem hs
  have ht' := time_mem ht
  have hs0 : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have ht0 : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  have hi (a : ℝ) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (b : ℝ) (hb : b ∈ Set.Ioc (0 : ℝ) 1) (c : ℝ) :
      Integrable (fun ω => c * (⟪x, W a ω⟫ * ⟪y, W b ω⟫)) Q :=
    ((hW.memLp a ha x).integrable_mul (hW.memLp b hb y)).const_mul c
  have e (ω : Ω) : ⟪x, halfLinePath W s ω⟫ * ⟪y, halfLinePath W t ω⟫ =
      (1 + (s : ℝ)) * (1 + t) * (⟪x, W (s / (1 + s)) ω⟫ * ⟪y, W (t / (1 + t)) ω⟫) -
        (1 + (s : ℝ)) * t * (⟪x, W (s / (1 + s)) ω⟫ * ⟪y, W 1 ω⟫) -
          s * (1 + (t : ℝ)) * (⟪x, W 1 ω⟫ * ⟪y, W (t / (1 + t)) ω⟫) +
            s * t * (⟪x, W 1 ω⟫ * ⟪y, W 1 ω⟫) := by
    rw [inner_halfLinePath hs, inner_halfLinePath ht]
    ring
  simp only [e]
  rw [integral_four_terms (hi _ hs' _ ht' _) (hi _ hs' _ h1 _) (hi _ h1 _ ht' _) (hi _ h1 _ h1 _)]
  simp only [integral_const_mul]
  rw [hW.moment _ hs' _ ht', hW.moment _ hs' _ h1, hW.moment _ h1 _ ht', hW.moment _ h1 _ h1,
    min_eq_left hs'.2, min_eq_right ht'.2, min_self]
  rcases le_total (s : ℝ) t with h | h
  · have h2 : (s : ℝ) / (1 + s) ≤ t / (1 + t) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [min_eq_left h2, min_eq_left h]
    field_simp
    ring
  · have h2 : (t : ℝ) / (1 + t) ≤ s / (1 + s) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [min_eq_right h2, min_eq_right h]
    field_simp
    ring

 
theorem integral_inner_mul_increments (a b c d : ℝ≥0) (x y : H) :
    ∫ ω, ⟪x, halfLinePath W b ω - halfLinePath W a ω⟫ *
      ⟪y, halfLinePath W d ω - halfLinePath W c ω⟫ ∂Q =
        (min (b : ℝ) d - min (b : ℝ) c - min (a : ℝ) d + min (a : ℝ) c) * ⟪x, Γ y⟫ := by
  have hi (s t : ℝ≥0) :
      Integrable (fun ω => ⟪x, halfLinePath W s ω⟫ * ⟪y, halfLinePath W t ω⟫) Q :=
    (memLp_inner_halfLinePath hW s x).integrable_mul (memLp_inner_halfLinePath hW t y)
  have e (ω : Ω) : ⟪x, halfLinePath W b ω - halfLinePath W a ω⟫ *
      ⟪y, halfLinePath W d ω - halfLinePath W c ω⟫ =
        ⟪x, halfLinePath W b ω⟫ * ⟪y, halfLinePath W d ω⟫ -
          ⟪x, halfLinePath W b ω⟫ * ⟪y, halfLinePath W c ω⟫ -
            ⟪x, halfLinePath W a ω⟫ * ⟪y, halfLinePath W d ω⟫ +
              ⟪x, halfLinePath W a ω⟫ * ⟪y, halfLinePath W c ω⟫ := by
    rw [inner_sub_right, inner_sub_right]
    ring
  simp only [e]
  rw [integral_four_terms (hi _ _) (hi _ _) (hi _ _) (hi _ _)]
  simp only [integral_inner_mul_halfLinePath hW]
  ring

end Moments

section Path

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [CompleteSpace H] in
 
theorem isGaussianProcess_halfLinePath
    (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) Q) :
    IsGaussianProcess (halfLinePath W) Q := by
  classical
  refine hG.of_isGaussianProcess fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · exact ⟨∅, 0, fun ω => halfLinePath_zero ω⟩
  · refine ⟨{⟨_, time_mem ht⟩, ⟨1, by simp⟩},
      (1 + (t : ℝ)) • ContinuousLinearMap.proj ⟨⟨_, time_mem ht⟩, by simp⟩ -
        (t : ℝ) • ContinuousLinearMap.proj ⟨⟨1, by simp⟩, by simp⟩, fun ω => ?_⟩
    rw [halfLinePath, ite_eq_right ht]
    rfl



theorem isBrownianPath_halfLinePath [IsProbabilityMeasure Q] (hW : BrownianMoments Q Γ W)
    (hG : IsGaussianProcess (fun s : Set.Ioc (0 : ℝ) 1 => W s) Q) :
    IsBrownianPath Q Γ (halfLinePath W) where
  measurable := by
    have hWm : Measurable (Function.uncurry W) := hW.measurable.measurable
    have hc : Measurable fun q : ℝ≥0 × Ω => (q.1 : ℝ) := measurable_fst.coe_nnreal_real
    have h1 : Measurable fun q : ℝ≥0 × Ω =>
        (1 + (q.1 : ℝ)) • W (q.1 / (1 + q.1)) q.2 - (q.1 : ℝ) • W 1 q.2 :=
      ((measurable_const.add hc).smul (hWm.comp
        ((hc.div (measurable_const.add hc)).prodMk measurable_snd))).sub
          (hc.smul (hWm.comp (measurable_const.prodMk measurable_snd)))
    exact Measurable.ite (measurable_fst (measurableSet_singleton 0)) measurable_const h1
  zero := ae_of_all _ halfLinePath_zero
  indep n τ hτ := by
    have hL (a b : ℝ≥0) (x : H) :
        MemLp (fun ω => ⟪x, halfLinePath W b ω - halfLinePath W a ω⟫) 2 Q := by
      simp only [inner_sub_right]
      exact (memLp_inner_halfLinePath hW b x).sub (memLp_inner_halfLinePath hW a x)
    have h0 (a b : ℝ≥0) (x : H) :
        ∫ ω, ⟪x, halfLinePath W b ω - halfLinePath W a ω⟫ ∂Q = 0 := by
      simp only [inner_sub_right]
      rw [integral_sub ((memLp_inner_halfLinePath hW b x).integrable one_le_two)
        ((memLp_inner_halfLinePath hW a x).integrable one_le_two),
        integral_inner_halfLinePath hW, integral_inner_halfLinePath hW, sub_zero]
    refine HasGaussianLaw.iIndepFun_of_covariance_inner
      (isGaussianProcess_halfLinePath hG).hasGaussianLaw_increments fun i j hij x y => ?_
    rw [covariance_eq_sub (hL _ _ x) (hL _ _ y), h0, zero_mul, sub_zero]
    refine (integral_inner_mul_increments hW _ _ _ _ x y).trans ?_
    have hle {i j : Fin n} (h : i < j) : (τ i.succ : ℝ) ≤ τ j.castSucc := by
      exact_mod_cast hτ (by rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact h)
    have hst (i : Fin n) : (τ i.castSucc : ℝ) ≤ τ i.succ := by
      exact_mod_cast hτ (Fin.castSucc_le_succ i)
    rcases lt_or_gt_of_ne hij with h | h
    · have h1 := hle h
      have h2 := hst i
      have h3 := hst j
      rw [min_eq_left (h1.trans h3), min_eq_left h1, min_eq_left ((h2.trans h1).trans h3),
        min_eq_left (h2.trans h1)]
      ring
    · have h1 := hle h
      have h2 := hst i
      have h3 := hst j
      rw [min_eq_right (h1.trans h2), min_eq_right ((h3.trans h1).trans h2), min_eq_right h1,
        min_eq_right (h3.trans h1)]
      ring
  increment s t h u := by
    have h1 : HasGaussianLaw (fun ω => ⟪u, halfLinePath W t ω - halfLinePath W s ω⟫) Q :=
      ((isGaussianProcess_halfLinePath hG).hasGaussianLaw_fun_sub (s := t) (t := s)).map_fun
        (innerSL ℝ u)
    have h2 : ∫ ω, ⟪u, halfLinePath W t ω - halfLinePath W s ω⟫ ∂Q = 0 := by
      simp only [inner_sub_right]
      rw [integral_sub ((memLp_inner_halfLinePath hW t u).integrable one_le_two)
        ((memLp_inner_halfLinePath hW s u).integrable one_le_two),
        integral_inner_halfLinePath hW, integral_inner_halfLinePath hW, sub_zero]
    have h' : (s : ℝ) ≤ t := by exact_mod_cast h
    have h3 := integral_inner_mul_increments hW s t s t u u
    rw [min_self, min_eq_right h', min_eq_left h', min_self] at h3
    rw [h1.map_eq_gaussianReal, h2, variance_of_integral_eq_zero h1.aemeasurable h2]
    congr 2
    simp only [sq]
    rw [h3, real_inner_comm]
    ring



theorem isBrownianPath_vectorBrownian {ι : Type*} [Fintype ι] (v : ι → H)
    (hΓ : ∀ x y, ⟪x, Γ y⟫ = ∑ j, ⟪x, v j⟫ * ⟪y, v j⟫) :
    IsBrownianPath (brownianLaw ι) Γ (halfLinePath (vectorBrownian v)) :=
  isBrownianPath_halfLinePath (brownianMoments_vectorBrownian v hΓ)
    (isGaussianProcess_vectorBrownian v)

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem ae_continuous_vectorBrownian {ι : Type*} [Fintype ι] (v : ι → H) :
    ∀ᵐ ω ∂brownianLaw ι, Continuous fun t => halfLinePath (vectorBrownian v) t ω := by
  have h1 (j : ι) : ∀ᵐ ω ∂brownianLaw ι, brownian 0 (ω j) = 0 :=
    (measurePreserving_brownianLaw j).quasiMeasurePreserving.ae
      isBrownianReal_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [ae_all_iff.2 h1] with ω hω
  refine continuous_halfLinePath ?_ (continuous_vectorBrownian v ω)
  simp [vectorBrownian, hω]



theorem exists_isBrownianPath [FiniteDimensional ℝ H] {S : H →L[ℝ] H} (hS : S.IsPositive) :
    ∃ (k : ℕ) (B : ℝ≥0 → (Fin k → ℝ≥0 → ℝ) → H), IsBrownianPath (brownianLaw (Fin k)) S B ∧
      ∀ᵐ ω ∂brownianLaw (Fin k), Continuous fun t => B t ω := by
  obtain ⟨k, v, hv⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.1 hS
  refine ⟨k, _, isBrownianPath_vectorBrownian v fun x y => ?_, ae_continuous_vectorBrownian v⟩
  rw [hv, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [InnerProductSpace.rankOne_apply, real_inner_smul_right, real_inner_comm, mul_comm]










theorem exists_tendstoInDistribution_count [FiniteDimensional ℝ H] {Ω₀ E : Type*}
    {m₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀} [IsProbabilityMeasure μ] [MeasurableSpace E]
    {P : Measure E} [IsProbabilityMeasure P] {Φ : E → H} {X : Ω₀ → ℕ → E} {R : ℕ → Ω₀ → H}
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (hX : MeasurePreserving X μ (Measure.infinitePi fun _ : ℕ => P))
    (hRm : ∀ n, Measurable (R n)) (hR : IsUniformRemainder μ R) :
    ∃ (k : ℕ) (B : ℝ≥0 → (Fin k → ℝ≥0 → ℝ) → H),
      IsBrownianPath (brownianLaw (Fin k)) (featureCovariance P Φ) B ∧
      (∀ᵐ ω ∂brownianLaw (Fin k), Continuous fun t => B t ω) ∧
      ∀ (p : Seminorm ℝ H) (r : ℝ → ℝ → Prop) (a : ℝ), IsLevelRelation r → 0 ≤ a →
        TendstoInDistribution
          (fun (ε : ℝ) ω => ε ^ 2 * ({n : ℕ | 1 ≤ n ∧ a / ε ^ 2 ≤ n ∧
            r ε (p (sampleError P Φ n (X ω) + R n ω))}.ncard : ℝ)) (𝓝[>] 0)
          (timeOutside p B a) (fun _ => μ) (brownianLaw (Fin k)) := by
  obtain ⟨k, B, hB, hc⟩ := exists_isBrownianPath (featureCovariance_positive P Φ)
  refine ⟨k, B, hB, hc, fun p r a hr ha => ?_⟩
  exact tendstoInDistribution_count_sampleError hB p.convexOn.locallyLipschitz.continuous hr hΦ hi
    hX hRm hR ha

end Path

end CovarianceLoss.ExceedanceLimit
