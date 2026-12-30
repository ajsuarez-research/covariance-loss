import CovarianceLoss.SpectralCollapse.NextDraw
import CovarianceLoss.SpectralCollapse.SquareMartingale
import CovarianceLoss.SpectralCollapse.StepWeights
















namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal Topology RealInnerProductSpace

universe u

namespace StepWeights

variable {E : Type u} [MeasurableSpace E] (w : StepWeights) (Q₀ : Measure E)

 
noncomputable def future (n k : ℕ) : Kernel (History (Fin n → E) E k) E :=
  (w.opinion Q₀ (n + k)).comap (fun z => Fin.append z.1 z.2) (measurable_fin_append n k)

theorem future_zero (n : ℕ) (x : Fin n → E) :
    w.future Q₀ n 0 (start x) = w.opinion Q₀ n x := by
  change w.opinion Q₀ n (Fin.append x Fin.elim0) = _
  rw [Fin.append_elim0]
  rfl

theorem future_append (n k : ℕ) (z : History (Fin n → E) E k) (y : E) :
    w.future Q₀ n (k + 1) (append (z, y)) = mixDirac (w (n + k)) (w.future Q₀ n k z) y := by
  have h := w.opinion_snoc Q₀ (n + k) (Fin.append z.1 z.2) y
  rw [← Fin.append_snoc] at h
  exact h

variable [IsProbabilityMeasure Q₀]

instance markov_future (n k : ℕ) : IsMarkovKernel (w.future Q₀ n k) := by
  unfold future
  infer_instance

 
noncomputable def continuationLaw (n : ℕ) (x : Fin n → E) : Measure (ℕ → E) :=
  continuation (w.future Q₀ n) x

instance (n : ℕ) (x : Fin n → E) : IsProbabilityMeasure (w.continuationLaw Q₀ n x) := by
  unfold continuationLaw
  infer_instance

 
noncomputable def forecast (n : ℕ) (x : Fin n → E) (k : ℕ) : Kernel (ℕ → E) E :=
  (w.future Q₀ n k).comap (withStart x k) (measurable_withStart x k)

instance (n : ℕ) (x : Fin n → E) (k : ℕ) : IsMarkovKernel (w.forecast Q₀ n x k) := by
  unfold forecast
  infer_instance

omit [IsProbabilityMeasure Q₀] in
theorem forecast_zero (n : ℕ) (x : Fin n → E) (y : ℕ → E) :
    w.forecast Q₀ n x 0 y = w.opinion Q₀ n x := by
  have h : withStart x 0 y = start x := Prod.ext rfl (Subsingleton.elim _ _)
  rw [forecast, Kernel.comap_apply, h, future_zero]

omit [IsProbabilityMeasure Q₀] in
theorem forecast_succ (n : ℕ) (x : Fin n → E) (k : ℕ) (y : ℕ → E) :
    w.forecast Q₀ n x (k + 1) y = mixDirac (w (n + k)) (w.forecast Q₀ n x k y) (y k) := by
  rw [forecast, Kernel.comap_apply, withStart_succ, future_append]
  rfl

variable (n : ℕ) (x : Fin n → E)

 
theorem comp_forecast (k : ℕ) :
    w.forecast Q₀ n x k ∘ₘ w.continuationLaw Q₀ n x = w.opinion Q₀ n x := by
  induction k with
  | zero =>
    have h : w.forecast Q₀ n x 0 = Kernel.const _ (w.opinion Q₀ n x) := by
      ext1 y
      rw [forecast_zero, Kernel.const_apply]
    rw [h, Measure.const_comp, measure_univ, one_smul]
  | succ k ih =>
    ext s hs
    have h1 := congrFun (congrArg DFunLike.coe (map_next (w.future Q₀ n) x k)) s
    rw [Measure.map_apply (measurable_pi_apply k) hs] at h1
    have h2 : (fun y : ℕ → E => (Measure.dirac (y k) : Measure E) s) =
        ((fun y : ℕ → E => y k) ⁻¹' s).indicator 1 := by
      funext y
      rw [Measure.dirac_apply' _ hs]
      rfl
    have h3 : ∫⁻ y, (Measure.dirac (y k) : Measure E) s ∂(w.continuationLaw Q₀ n x) =
        w.opinion Q₀ n x s := by
      rw [h2, lintegral_indicator_one (measurable_pi_apply k hs), ← ih]
      exact h1
    have h4 : ∫⁻ y, w.forecast Q₀ n x k y s ∂(w.continuationLaw Q₀ n x) = w.opinion Q₀ n x s := by
      rw [← Measure.bind_apply hs (Kernel.aemeasurable _), ih]
    have h5 : Measurable fun y : ℕ → E => (Measure.dirac (y k) : Measure E) s := by
      rw [h2]
      exact measurable_one.indicator (measurable_pi_apply k hs)
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp only [forecast_succ, mixDirac, add_apply, smul_apply, smul_eq_mul]
    rw [lintegral_add_left ((Kernel.measurable_coe _ hs).const_mul _),
      lintegral_const_mul _ (Kernel.measurable_coe _ hs), lintegral_const_mul _ h5, h3, h4,
      ← add_mul, Intervention.ofReal_one_sub_add (w.nonneg _) (w.le_one _), one_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

 
noncomputable def meanPath (Φ : E → H) (n : ℕ) (x : Fin n → E) (k : ℕ) (y : ℕ → E) : H :=
  ∫ z, Φ z ∂(w.forecast Q₀ n x k y)

omit [CompleteSpace H] [IsProbabilityMeasure Q₀] in
theorem meanPath_zero (y : ℕ → E) : w.meanPath Q₀ Φ n x 0 y = ∫ z, Φ z ∂(w.opinion Q₀ n x) := by
  rw [meanPath, forecast_zero]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem memLp_comp_forecast (hi : MemLp Φ 2 (w.opinion Q₀ n x)) (k : ℕ) :
    MemLp Φ 2 (w.forecast Q₀ n x k ∘ₘ w.continuationLaw Q₀ n x) := by
  rwa [comp_forecast]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem ae_memLp_forecast (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (w.opinion Q₀ n x)) (k : ℕ) :
    ∀ᵐ y ∂(w.continuationLaw Q₀ n x), MemLp Φ 2 (w.forecast Q₀ n x k y) := by
  filter_upwards [Measure.ae_integrable_of_integrable_comp
    (w.memLp_comp_forecast Q₀ n x hi k).norm.integrable_sq] with y hy
  exact (memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2 hy

theorem memLp_meanPath (hi : MemLp Φ 2 (w.opinion Q₀ n x)) (k : ℕ) :
    MemLp (w.meanPath Q₀ Φ n x k) 2 (w.continuationLaw Q₀ n x) :=
  memLp_feature_mean (w.memLp_comp_forecast Q₀ n x hi k)

 
theorem meanPath_succ (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (w.opinion Q₀ n x)) (k : ℕ) :
    ∀ᵐ y ∂(w.continuationLaw Q₀ n x), w.meanPath Q₀ Φ n x (k + 1) y =
      w.meanPath Q₀ Φ n x k y + w (n + k) • (Φ (y k) - w.meanPath Q₀ Φ n x k y) := by
  filter_upwards [w.ae_memLp_forecast Q₀ n x hΦ hi k] with y hy
  rw [meanPath, forecast_succ, integral_mixDirac (w.nonneg _) (w.le_one _) hΦ
    (hy.integrable one_le_two), meanPath]
  module

omit [IsProbabilityMeasure Q₀] [CompleteSpace H] in
 
theorem stronglyMeasurable_next (hΦ : StronglyMeasurable Φ) (k : ℕ) :
    StronglyMeasurable fun p : History (Fin n → E) E k × E =>
      Φ p.2 - ∫ z, Φ z ∂(w.future Q₀ n k p.1) :=
  (hΦ.comp_measurable measurable_snd).sub
    ((hΦ.integral_kernel (κ := w.future Q₀ n k)).comp_measurable measurable_fst)

 
theorem integral_innovation_sq (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (w.opinion Q₀ n x))
    (k : ℕ) :
    MemLp (fun y => Φ (y k) - w.meanPath Q₀ Φ n x k y) 2 (w.continuationLaw Q₀ n x) ∧
      ∫ y, ‖Φ (y k) - w.meanPath Q₀ Φ n x k y‖ ^ 2 ∂(w.continuationLaw Q₀ n x) =
        ∫ y, featureVariance (w.forecast Q₀ n x k y) Φ ∂(w.continuationLaw Q₀ n x) := by
  have hG := w.stronglyMeasurable_next Q₀ n hΦ k
  have hae := w.ae_memLp_forecast Q₀ n x hΦ hi k
  have hvar : (fun y => ∫ e, ‖Φ e - w.meanPath Q₀ Φ n x k y‖ ^ 2 ∂(w.forecast Q₀ n x k y))
      =ᵐ[w.continuationLaw Q₀ n x] fun y => featureVariance (w.forecast Q₀ n x k y) Φ := by
    filter_upwards [hae] with y hy
    exact (featureVariance_eq hy).symm
  have hint : Integrable (fun y => featureVariance (w.forecast Q₀ n x k y) Φ)
      (w.continuationLaw Q₀ n x) :=
    (integrable_feature_mean (w.memLp_comp_forecast Q₀ n x hi k).norm.integrable_sq).sub
      (w.memLp_meanPath Q₀ n x hi k).norm.integrable_sq
  have hi2 : Integrable (fun y => ‖Φ (y k) - w.meanPath Q₀ Φ n x k y‖ ^ 2)
      (w.continuationLaw Q₀ n x) := by
    refine (integrable_next_iff (w.future Q₀ n) x k (hG.norm.pow 2)).2 ⟨?_, ?_⟩
    · filter_upwards [hae] with y hy
      have h1 : MemLp (fun e => Φ e - w.meanPath Q₀ Φ n x k y) 2 (w.forecast Q₀ n x k y) :=
        hy.sub (memLp_const _)
      exact h1.norm.integrable_sq
    · refine (hint.congr hvar.symm).congr (ae_of_all _ fun y => ?_)
      refine integral_congr_ae (ae_of_all _ fun e => ?_)
      simp only [Pi.pow_apply, norm_pow, norm_norm]
      rfl
  refine ⟨(memLp_two_iff_integrable_sq_norm ?_).2 hi2, ?_⟩
  · exact (hG.comp_measurable
      ((measurable_withStart x k).prodMk (measurable_pi_apply k))).aestronglyMeasurable
  · exact (integral_next (w.future Q₀ n) x k (hG.norm.pow 2) hi2).trans (integral_congr_ae hvar)



theorem integral_featureVariance_forecast (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (w.opinion Q₀ n x)) (k : ℕ) :
    ∫ y, featureVariance (w.forecast Q₀ n x k y) Φ ∂(w.continuationLaw Q₀ n x) =
      (∏ j ∈ range k, (1 - w (n + j) ^ 2)) * featureVariance (w.opinion Q₀ n x) Φ := by
  induction k with
  | zero => simp [forecast_zero]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := w.integral_innovation_sq Q₀ n x hΦ hi k
    have hint : Integrable (fun y => featureVariance (w.forecast Q₀ n x k y) Φ)
        (w.continuationLaw Q₀ n x) :=
      (integrable_feature_mean (w.memLp_comp_forecast Q₀ n x hi k).norm.integrable_sq).sub
        (w.memLp_meanPath Q₀ n x hi k).norm.integrable_sq
    have h3 : (fun y => featureVariance (w.forecast Q₀ n x (k + 1) y) Φ)
        =ᵐ[w.continuationLaw Q₀ n x] fun y =>
          (1 - w (n + k)) * featureVariance (w.forecast Q₀ n x k y) Φ +
            w (n + k) * (1 - w (n + k)) * ‖Φ (y k) - w.meanPath Q₀ Φ n x k y‖ ^ 2 := by
      filter_upwards [w.ae_memLp_forecast Q₀ n x hΦ hi k] with y hy
      rw [forecast_succ, featureVariance_mixDirac (w.nonneg _) (w.le_one _) hΦ hy, meanPath]
    rw [integral_congr_ae h3, integral_add (hint.const_mul _) (h1.norm.integrable_sq.const_mul _),
      integral_const_mul, integral_const_mul, h2, ih, prod_range_succ]
    ring

 
theorem martingale_meanPath (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (w.opinion Q₀ n x)) :
    Martingale (w.meanPath Q₀ Φ n x) (futureFiltration E x) (w.continuationLaw Q₀ n x) := by
  have hadapted (k : ℕ) : StronglyMeasurable[futureFiltration E x k] (w.meanPath Q₀ Φ n x k) :=
    (hΦ.integral_kernel (κ := w.future Q₀ n k)).comp_measurable
      (show Measurable[futureFiltration E x k] (withStart x k : (ℕ → E) → _) from
        Measurable.of_comap_le le_rfl)
  have hint (k : ℕ) : Integrable (w.meanPath Q₀ Φ n x k) (w.continuationLaw Q₀ n x) :=
    (w.memLp_meanPath Q₀ n x hi k).integrable one_le_two
  refine martingale_nat hadapted hint fun k => ?_
  obtain ⟨h1, -⟩ := w.integral_innovation_sq Q₀ n x hΦ hi k
  have h1' := h1.integrable one_le_two
  have h2 : (w.continuationLaw Q₀ n x)[fun y => Φ (y k) - w.meanPath Q₀ Φ n x k y |
      futureFiltration E x k] =ᵐ[w.continuationLaw Q₀ n x] 0 := by
    refine (condExp_next (w.future Q₀ n) x k (w.stronglyMeasurable_next Q₀ n hΦ k) h1').trans ?_
    filter_upwards [w.ae_memLp_forecast Q₀ n x hΦ hi k] with y hy
    change ∫ e, (Φ e - w.meanPath Q₀ Φ n x k y) ∂(w.forecast Q₀ n x k y) = 0
    rw [integral_sub (hy.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, meanPath, sub_self]
  have h3 : w.meanPath Q₀ Φ n x (k + 1) =ᵐ[w.continuationLaw Q₀ n x]
      w.meanPath Q₀ Φ n x k + w (n + k) • fun y => Φ (y k) - w.meanPath Q₀ Φ n x k y :=
    w.meanPath_succ Q₀ n x hΦ hi k
  have h4 := (condExp_congr_ae (m := futureFiltration E x k) h3).trans
    ((condExp_add (hint k) (h1'.smul (w (n + k))) _).trans
      ((condExp_of_stronglyMeasurable ((futureFiltration E x).le k) (hadapted k) (hint k)
        ).eventuallyEq.add (condExp_smul (w (n + k)) _ _)))
  filter_upwards [h4, h2] with y h5 h6
  rw [h5, Pi.add_apply, Pi.smul_apply, h6, Pi.zero_apply, smul_zero, add_zero]

 
theorem integral_increment_sq (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (w.opinion Q₀ n x))
    (k : ℕ) :
    ∫ y, ‖w.meanPath Q₀ Φ n x (k + 1) y - w.meanPath Q₀ Φ n x k y‖ ^ 2 ∂(w.continuationLaw Q₀ n x) =
      w (n + k) ^ 2 * (∏ j ∈ range k, (1 - w (n + j) ^ 2)) *
        featureVariance (w.opinion Q₀ n x) Φ := by
  have h1 : (fun y => ‖w.meanPath Q₀ Φ n x (k + 1) y - w.meanPath Q₀ Φ n x k y‖ ^ 2)
      =ᵐ[w.continuationLaw Q₀ n x]
        fun y => w (n + k) ^ 2 * ‖Φ (y k) - w.meanPath Q₀ Φ n x k y‖ ^ 2 := by
    filter_upwards [w.meanPath_succ Q₀ n x hΦ hi k] with y hy
    rw [hy, add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae h1, integral_const_mul, (w.integral_innovation_sq Q₀ n x hΦ hi k).2,
    w.integral_featureVariance_forecast Q₀ n x hΦ hi k, mul_assoc]

 
theorem integral_meanPath_sub_sq (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (w.opinion Q₀ n x))
    (K : ℕ) :
    ∫ y, ‖w.meanPath Q₀ Φ n x K y - ∫ z, Φ z ∂(w.opinion Q₀ n x)‖ ^ 2 ∂(w.continuationLaw Q₀ n x) =
      (1 - ∏ j ∈ range K, (1 - w (n + j) ^ 2)) * featureVariance (w.opinion Q₀ n x) Φ := by
  have hM := w.martingale_meanPath Q₀ n x hΦ hi
  have h2 := w.memLp_meanPath Q₀ n x hi
  have h3 : ∑ k ∈ range K, ∫ y, ‖w.meanPath Q₀ Φ n x (k + 1) y - w.meanPath Q₀ Φ n x k y‖ ^ 2
      ∂(w.continuationLaw Q₀ n x) = ∫ y, ‖w.meanPath Q₀ Φ n x K y‖ ^ 2 ∂(w.continuationLaw Q₀ n x) -
        ∫ y, ‖w.meanPath Q₀ Φ n x 0 y‖ ^ 2 ∂(w.continuationLaw Q₀ n x) := by
    rw [← sum_range_sub fun k => ∫ y, ‖w.meanPath Q₀ Φ n x k y‖ ^ 2 ∂(w.continuationLaw Q₀ n x)]
    exact sum_congr rfl fun k _ => integral_norm_sq_sub_of_le hM h2 k.le_succ
  have h4 := integral_norm_sq_sub_of_le hM h2 (Nat.zero_le K)
  simp only [meanPath_zero] at h3 h4
  rw [h4, ← h3, ← w.sum_sq_mul_prod, sum_mul]
  exact sum_congr rfl fun k _ => w.integral_increment_sq Q₀ n x hΦ hi k

variable [SecondCountableTopology H]



theorem exists_terminal (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (w.opinion Q₀ n x)) :
    ∃ Θ : (ℕ → E) → H, MemLp Θ 2 (w.continuationLaw Q₀ n x) ∧
      (∀ k, w.meanPath Q₀ Φ n x k =ᵐ[w.continuationLaw Q₀ n x]
        (w.continuationLaw Q₀ n x)[Θ | futureFiltration E x k]) ∧
      (∀ᵐ y ∂(w.continuationLaw Q₀ n x),
        Tendsto (fun k => w.meanPath Q₀ Φ n x k y) atTop (𝓝 (Θ y))) ∧
      Tendsto (fun k => ∫ y, ‖w.meanPath Q₀ Φ n x k y - Θ y‖ ^ 2 ∂(w.continuationLaw Q₀ n x))
        atTop (𝓝 0) := by
  have h1 (k : ℕ) := integral_meanPath_sub_sq w Q₀ n x hΦ hi k
  refine exists_limit_of_integral_norm_sq_le (w.martingale_meanPath Q₀ n x hΦ hi)
    (w.memLp_meanPath Q₀ n x hi)
    (C := featureVariance (w.opinion Q₀ n x) Φ + ‖∫ z, Φ z ∂(w.opinion Q₀ n x)‖ ^ 2) fun k => ?_
  have h4 := integral_norm_sq_sub_of_le (w.martingale_meanPath Q₀ n x hΦ hi)
    (w.memLp_meanPath Q₀ n x hi) (Nat.zero_le k)
  simp only [meanPath_zero] at h4
  rw [h1 k, integral_const, probReal_univ, one_smul] at h4
  have h5 : 0 ≤ featureVariance (w.opinion Q₀ n x) Φ := by
    rw [featureVariance_eq hi]
    exact integral_nonneg fun _ => sq_nonneg _
  have h6 : 0 ≤ ∏ j ∈ range k, (1 - w (n + j) ^ 2) := prod_nonneg fun j _ => (w.sq_mem _).1
  nlinarith



theorem featureVariance_terminal (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (w.opinion Q₀ n x))
    {Θ : (ℕ → E) → H} (hΘ : ∀ᵐ y ∂(w.continuationLaw Q₀ n x),
      Tendsto (fun k => w.meanPath Q₀ Φ n x k y) atTop (𝓝 (Θ y))) :
    MemLp Θ 2 (w.continuationLaw Q₀ n x) ∧
      ∫ y, Θ y ∂(w.continuationLaw Q₀ n x) = ∫ z, Φ z ∂(w.opinion Q₀ n x) ∧
      featureVariance (w.continuationLaw Q₀ n x) Θ =
        w.tailFactor n * featureVariance (w.opinion Q₀ n x) Φ := by
  obtain ⟨T, hT2, hTc, hTa, hTm⟩ := w.exists_terminal Q₀ n x hΦ hi
  have he : Θ =ᵐ[w.continuationLaw Q₀ n x] T := by
    filter_upwards [hΘ, hTa] with y h1 h2
    exact tendsto_nhds_unique h1 h2
  have hmean : ∫ y, T y ∂(w.continuationLaw Q₀ n x) = ∫ z, Φ z ∂(w.opinion Q₀ n x) := by
    have h1 := integral_congr_ae (hTc 0)
    rw [integral_condExp ((futureFiltration E x).le 0)] at h1
    rw [← h1]
    simp only [meanPath_zero, integral_const, probReal_univ, one_smul]
  have hvar : featureVariance (w.continuationLaw Q₀ n x) T =
      w.tailFactor n * featureVariance (w.opinion Q₀ n x) Φ := by
    have h1 (k : ℕ) : ∫ y, ‖w.meanPath Q₀ Φ n x k y - T y‖ ^ 2 ∂(w.continuationLaw Q₀ n x) =
        featureVariance (w.continuationLaw Q₀ n x) T -
          (1 - ∏ j ∈ range k, (1 - w (n + j) ^ 2)) * featureVariance (w.opinion Q₀ n x) Φ := by
      rw [featureVariance_eq hT2, hmean, ← w.integral_meanPath_sub_sq Q₀ n x hΦ hi k,
        ← orthogonality_cost ((futureFiltration E x).le k) hT2 (hTc k)]
      simp only [norm_sub_rev]
    have h2 : Tendsto (fun k => featureVariance (w.continuationLaw Q₀ n x) T -
        (1 - ∏ j ∈ range k, (1 - w (n + j) ^ 2)) * featureVariance (w.opinion Q₀ n x) Φ) atTop
        (𝓝 (featureVariance (w.continuationLaw Q₀ n x) T -
          (1 - (1 - w.tailFactor n)) * featureVariance (w.opinion Q₀ n x) Φ)) :=
      ((((w.tendsto_prod n).const_sub 1).mul_const _).const_sub _)
    have h3 := tendsto_nhds_unique (hTm.congr h1) h2
    linarith
  refine ⟨hT2.ae_eq he.symm, (integral_congr_ae he).trans hmean, ?_⟩
  have hsq : ∫ y, ‖Θ y‖ ^ 2 ∂(w.continuationLaw Q₀ n x) =
      ∫ y, ‖T y‖ ^ 2 ∂(w.continuationLaw Q₀ n x) :=
    integral_congr_ae (he.mono fun y hy => by simp only [hy])
  rw [← hvar, featureVariance, featureVariance, integral_congr_ae he, hsq]

end StepWeights

end CovarianceLoss.SpectralCollapse
