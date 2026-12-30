import CovarianceLoss.MeanSquareLimit










namespace CovarianceLoss.SpectralCollapse

open MeasureTheory Filter
open CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℕ m₀}
  {M : ℕ → Ω → H}

 
theorem integral_norm_sq_sub_of_le (hM : Martingale M ℱ μ) (h2 : ∀ k, MemLp (M k) 2 μ) {k l : ℕ}
    (hkl : k ≤ l) : ∫ ω, ‖M l ω - M k ω‖ ^ 2 ∂μ =
      ∫ ω, ‖M l ω‖ ^ 2 ∂μ - ∫ ω, ‖M k ω‖ ^ 2 ∂μ := by
  have h := squared_error (W := fun _ => (0 : H)) (ℱ.le k) (h2 l) (hM.condExp_ae_eq hkl).symm
    (memLp_const 0) stronglyMeasurable_const.aestronglyMeasurable
  simpa only [sub_zero] using h

 
theorem monotone_integral_norm_sq (hM : Martingale M ℱ μ) (h2 : ∀ k, MemLp (M k) 2 μ) :
    Monotone fun k => ∫ ω, ‖M k ω‖ ^ 2 ∂μ := by
  intro k l hkl
  have h1 := integral_norm_sq_sub_of_le hM h2 hkl
  have h3 : 0 ≤ ∫ ω, ‖M l ω - M k ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  simp only
  linarith



theorem exists_limit_of_integral_norm_sq_le [TopologicalSpace.SeparableSpace H]
    (hM : Martingale M ℱ μ) (h2 : ∀ k, MemLp (M k) 2 μ) {C : ℝ}
    (hC : ∀ k, ∫ ω, ‖M k ω‖ ^ 2 ∂μ ≤ C) :
    ∃ T : Ω → H, MemLp T 2 μ ∧ (∀ k, M k =ᵐ[μ] μ[T | ℱ k]) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k => M k ω) atTop (𝓝 (T ω))) ∧
      Tendsto (fun k => ∫ ω, ‖M k ω - T ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hmono := monotone_integral_norm_sq hM h2
  have hlim := tendsto_atTop_ciSup hmono ⟨C, by rintro _ ⟨k, rfl⟩; exact hC k⟩
  have hdist (k l : ℕ) : dist ((h2 l).toLp (M l)) ((h2 k).toLp (M k)) =
      √(∫ ω, ‖M l ω - M k ω‖ ^ 2 ∂μ) := by
    have h3 := integral_sq_eq ((h2 l).sub (h2 k))
    simp only [Pi.sub_apply] at h3
    rw [Lp.dist_def, h3, Real.sqrt_sq ENNReal.toReal_nonneg]
    exact congrArg ENNReal.toReal
      (eLpNorm_congr_ae ((h2 l).coeFn_toLp.sub (h2 k).coeFn_toLp))
  have hcauchy : CauchySeq fun k => (h2 k).toLp (M k) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (ε ^ 2) (by positivity)
    refine ⟨N, fun l hl => ?_⟩
    have h3 := hN l hl
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmono hl))] at h3
    rw [hdist, integral_norm_sq_sub_of_le hM h2 hl]
    exact (Real.sqrt_lt' hε).2 h3
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hV2 : MemLp V 2 μ := Lp.memLp V
  have hV1 : Tendsto (fun l => eLpNorm (M l - ⇑V) 1 μ) atTop (𝓝 0) := by
    have h3 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hV
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun l => ?_
    refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (le_of_eq ?_)
    exact eLpNorm_congr_ae ((h2 l).coeFn_toLp.symm.sub EventuallyEq.rfl)
  have hclosed (k : ℕ) : M k =ᵐ[μ] μ[V | ℱ k] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) (hV2.integrable one_le_two)
      (fun _ _ _ => ((h2 k).integrable one_le_two).integrableOn) (fun s hs _ => ?_)
      (hM.stronglyAdapted k).aestronglyMeasurable
    have h3 := tendsto_setIntegral_of_L1' (μ := μ) V
      (Eventually.of_forall fun l => (h2 l).integrable one_le_two) hV1 s
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h3
    filter_upwards [eventually_ge_atTop k] with l hl
    exact hM.setIntegral_eq hl hs
  have hT : MemLp (μ[V | ⨆ k, ℱ k]) 2 μ := hV2.condExp one_le_two
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun k => M k ω) atTop (𝓝 (μ[V | ⨆ k, ℱ k] ω)) := by
    filter_upwards [ae_all_iff.2 hclosed, tendsto_ae_condExp (μ := μ) ℱ V] with ω h3 h4
    exact h4.congr fun k => (h3 k).symm
  refine ⟨μ[V | ⨆ k, ℱ k], hT, fun k => (hclosed k).trans
    (condExp_condExp_of_le (le_iSup (fun j => ℱ j) k) (iSup_le ℱ.le)).symm, hae, ?_⟩
  have h3 := feature_mean_square_limit ℱ M 0 _ hV2 (fun k => by simpa only [zero_add] using hclosed k)
    (by simpa only [zero_add] using hae)
  simpa only [zero_add] using h3

end CovarianceLoss.SpectralCollapse
