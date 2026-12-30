import CovarianceLoss.DirectPosterior.SquareMartingale
import CovarianceLoss.DirectPosterior.IdenticallyDistributed
import Mathlib.MeasureTheory.Measure.LevyConvergence














namespace CovarianceLoss.GeneralGains

open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace

section Frequencies

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F]

 
theorem dist_charFun_le {ρ : Measure F} [IsProbabilityMeasure ρ] {R : ℝ}
    (hi : Integrable (fun x => ‖x‖ ^ 2) ρ) (hR : ∫ x, ‖x‖ ^ 2 ∂ρ ≤ R) (s t : F) :
    dist (charFun ρ s) (charFun ρ t) ≤ (1 + R) * dist s t := by
  have he (u : F) : Integrable (fun x => Complex.exp (⟪x, u⟫_ℝ * Complex.I)) ρ :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun x => by rw [Complex.norm_exp_ofReal_mul_I])
  have h1 (x : F) : ‖Complex.exp (⟪x, s⟫_ℝ * Complex.I) - Complex.exp (⟪x, t⟫_ℝ * Complex.I)‖ ≤
      (1 + ‖x‖ ^ 2) * ‖s - t‖ := by
    have h2 : Complex.exp (⟪x, s⟫_ℝ * Complex.I) - Complex.exp (⟪x, t⟫_ℝ * Complex.I) =
        Complex.exp (⟪x, t⟫_ℝ * Complex.I) *
          (Complex.exp (Complex.I * (⟪x, s - t⟫_ℝ : ℝ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, inner_sub_right]
      congr 2
      push_cast
      ring
    rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((norm_inner_le_norm _ _).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  have h2 : Integrable (fun x => 1 + ‖x‖ ^ 2) ρ := (integrable_const 1).add hi
  have h3 : ∫ x, (1 + ‖x‖ ^ 2) ∂ρ = 1 + ∫ x, ‖x‖ ^ 2 ∂ρ := by
    rw [integral_add (integrable_const _) hi]
    simp
  rw [dist_eq_norm, dist_eq_norm, charFun_apply, charFun_apply, ← integral_sub (he s) (he t)]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono ((he s).sub (he t)).norm (h2.mul_const _) h1).trans ?_)
  rw [integral_mul_const, h3]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

 
theorem tendsto_of_charFun_denseSeq [FiniteDimensional ℝ F] {ρ : ℕ → ProbabilityMeasure F}
    {ρ₀ : ProbabilityMeasure F} {R : ℝ} (hi : ∀ n, Integrable (fun x => ‖x‖ ^ 2) (ρ n : Measure F))
    (hR : ∀ n, ∫ x, ‖x‖ ^ 2 ∂(ρ n : Measure F) ≤ R)
    (h : ∀ k, Tendsto (fun n => charFun (ρ n : Measure F) (TopologicalSpace.denseSeq F k)) atTop
      (𝓝 (charFun (ρ₀ : Measure F) (TopologicalSpace.denseSeq F k)))) :
    Tendsto ρ atTop (𝓝 ρ₀) := by
  have hequi : Equicontinuous fun n => charFun (ρ n : Measure F) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r => (1 + R) * r) ?_ _ fun s t n =>
      dist_charFun_le (hi n) (hR n) s t
    have h1 : Continuous fun r : ℝ => (1 + R) * r := by fun_prop
    simpa using h1.tendsto 0
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  have h1 := hequi.isClosed_setOfPred_tendsto (l := atTop)
    (continuous_charFun (μ := (ρ₀ : Measure F)))
  refine h1.closure_subset_iff.2 ?_ (TopologicalSpace.denseRange_denseSeq F t)
  rintro _ ⟨k, rfl⟩
  exact h k

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]



theorem ae_tendsto_condLaw [FiniteDimensional ℝ F] {𝒴 : ℕ → Type*}
    [m𝒴 : ∀ n, MeasurableSpace (𝒴 n)] {Y : ∀ n, Ω → 𝒴 n} (hY : ∀ n, Measurable (Y n))
    {D : ℕ → Ω → F} (hD : ∀ n, Measurable (D n)) {κ : ∀ n, Kernel (𝒴 n) F}
    [∀ n, IsMarkovKernel (κ n)] (h : ∀ n, HasCondDistrib (D n) (Y n) (κ n) μ)
    (hi : ∀ n, Integrable (fun ω => ‖D n ω‖ ^ 2) μ) {R : ℝ}
    (hR : ∀ n, ∀ᵐ ω ∂μ, (μ[fun ω => ‖D n ω‖ ^ 2 | (m𝒴 n).comap (Y n)]) ω ≤ R)
    {N : Ω → ProbabilityMeasure F}
    (hN : ∀ u, ∀ᵐ ω ∂μ, Tendsto (fun n =>
      (μ[fun ω => Complex.exp (⟪D n ω, u⟫_ℝ * Complex.I) | (m𝒴 n).comap (Y n)]) ω) atTop
        (𝓝 (charFun (N ω : Measure F) u))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (κ n (Y n ω)).toProbabilityMeasure) atTop (𝓝 (N ω)) := by
  have := FiniteDimensional.completeSpace ℝ F
  have h1 (n : ℕ) (u : F) : μ[fun ω => Complex.exp (⟪D n ω, u⟫_ℝ * Complex.I) | (m𝒴 n).comap (Y n)]
      =ᵐ[μ] fun ω => charFun (κ n (Y n ω)) u := by
    have hc : Continuous fun x : F => Complex.exp (⟪x, u⟫_ℝ * Complex.I) := by fun_prop
    refine (DirectPosterior.condExp_of_condDistrib (hY n) (hD n) (h n)
      (g := fun p => Complex.exp (⟪p.2, u⟫_ℝ * Complex.I))
      (hc.measurable.comp measurable_snd).stronglyMeasurable (.of_bound
        (hc.measurable.comp (hD n)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
          rw [Complex.norm_exp_ofReal_mul_I]))).trans (ae_of_all _ fun ω => ?_)
    exact (charFun_apply u).symm
  have h2 (n : ℕ) : μ[fun ω => ‖D n ω‖ ^ 2 | (m𝒴 n).comap (Y n)] =ᵐ[μ]
      fun ω => ∫ x, ‖x‖ ^ 2 ∂κ n (Y n ω) :=
    DirectPosterior.condExp_of_condDistrib (hY n) (hD n) (h n) (g := fun p => ‖p.2‖ ^ 2)
      ((measurable_snd.norm.pow_const 2).stronglyMeasurable) (hi n)
  have h3 (n : ℕ) : ∀ᵐ ω ∂μ, Integrable (fun x => ‖x‖ ^ 2) (κ n (Y n ω)) := by
    have h4 : Integrable (fun p : 𝒴 n × F => ‖p.2‖ ^ 2) (μ.map (Y n) ⊗ₘ κ n) := by
      rw [← (h n).map_eq]
      exact (integrable_map_measure (measurable_snd.norm.pow_const 2).aestronglyMeasurable
        ((hY n).prodMk (hD n)).aemeasurable).2 (hi n)
    exact ae_of_ae_map (hY n).aemeasurable
      ((Measure.integrable_compProd_iff h4.aestronglyMeasurable).1 h4).1
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun k =>
      h1 n (TopologicalSpace.denseSeq F k), ae_all_iff.2 h2, ae_all_iff.2 h3, ae_all_iff.2 hR,
    ae_all_iff.2 fun k => hN (TopologicalSpace.denseSeq F k)] with ω h4 h5 h6 h7 h8
  refine tendsto_of_charFun_denseSeq h6 (R := R) (fun n => ?_) fun k => ?_
  · exact (h5 n).symm.le.trans (h7 n)
  · exact (h8 k).congr fun n => h4 n k



theorem ae_tendsto_condExp_of_condLaw [FiniteDimensional ℝ F] {𝒴 : ℕ → Type*}
    [m𝒴 : ∀ n, MeasurableSpace (𝒴 n)] {Y : ∀ n, Ω → 𝒴 n} (hY : ∀ n, Measurable (Y n))
    {D : ℕ → Ω → F} (hD : ∀ n, Measurable (D n)) {κ : ∀ n, Kernel (𝒴 n) F}
    [∀ n, IsMarkovKernel (κ n)] (h : ∀ n, HasCondDistrib (D n) (Y n) (κ n) μ)
    {N : Ω → ProbabilityMeasure F}
    (hN : ∀ᵐ ω ∂μ, Tendsto (fun n => (κ n (Y n ω)).toProbabilityMeasure) atTop (𝓝 (N ω)))
    (φ : BoundedContinuousFunction F ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω => φ (D n ω) | (m𝒴 n).comap (Y n)]) ω) atTop
      (𝓝 (∫ x, φ x ∂(N ω : Measure F))) := by
  have := FiniteDimensional.completeSpace ℝ F
  have h1 (n : ℕ) : μ[fun ω => φ (D n ω) | (m𝒴 n).comap (Y n)] =ᵐ[μ]
      fun ω => ∫ x, φ x ∂κ n (Y n ω) :=
    DirectPosterior.condExp_of_condDistrib (hY n) (hD n) (h n) (g := fun p => φ p.2)
      (φ.continuous.stronglyMeasurable.comp_measurable measurable_snd)
      (.of_bound (φ.continuous.measurable.comp (hD n)).aestronglyMeasurable ‖φ‖
        (ae_of_all _ fun ω => φ.norm_coe_le_norm _))
  filter_upwards [hN, ae_all_iff.2 h1] with ω h2 h3
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h2 φ).congr fun n => ?_
  exact (h3 n).symm

end Frequencies

section Stable

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m₀}

 
theorem ae_abs_condExp_le_of_bound {m : MeasurableSpace Ω} (hm : m ≤ m₀) {f : Ω → ℝ} {C : ℝ}
    (hf : Integrable f μ) (h : ∀ᵐ ω ∂μ, |f ω| ≤ C) : ∀ᵐ ω ∂μ, |(μ[f | m]) ω| ≤ C := by
  filter_upwards [norm_condExp_le (μ := μ) (m := m) (f := f),
    condExp_mono (m := m) hf.norm (integrable_const C) h] with ω h1 h2
  rw [condExp_const hm] at h2
  exact h1.trans h2



theorem tendsto_integral_mul_of_condExp {e : ℕ → Ω → ℝ} {C D : ℝ}
    (he : ∀ n, AEStronglyMeasurable (e n) μ) (hC : ∀ n, ∀ᵐ ω ∂μ, |e n ω| ≤ C) {L : Ω → ℝ}
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[e n | ℱ n]) ω) atTop (𝓝 (L ω))) {Z : Ω → ℝ}
    (hZ : AEStronglyMeasurable[⨆ n, ℱ n] Z μ) (hD : ∀ᵐ ω ∂μ, |Z ω| ≤ D) :
    Tendsto (fun n => ∫ ω, Z ω * e n ω ∂μ) atTop (𝓝 (∫ ω, Z ω * L ω ∂μ)) := by
  have hle : ⨆ n, ℱ n ≤ m₀ := iSup_le ℱ.le
  have hZm : AEStronglyMeasurable Z μ := hZ.mono hle
  have hZi : Integrable Z μ := .of_bound hZm D hD
  have hei (n : ℕ) : Integrable (e n) μ := .of_bound (he n) C (hC n)
  have hZn (n : ℕ) : ∀ᵐ ω ∂μ, |(μ[Z | ℱ n]) ω| ≤ D :=
    ae_abs_condExp_le_of_bound (ℱ.le n) hZi hD
  have hen (n : ℕ) : ∀ᵐ ω ∂μ, |(μ[e n | ℱ n]) ω| ≤ C :=
    ae_abs_condExp_le_of_bound (ℱ.le n) (hei n) (hC n)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[Z | ℱ n]) ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [tendsto_ae_condExp (μ := μ) (ℱ := ℱ) Z,
      condExp_of_aestronglyMeasurable' hle hZ hZi] with ω h1 h2
    rwa [h2] at h1
  have h1 (n : ℕ) : ∫ ω, Z ω * e n ω ∂μ = ∫ ω, (Z ω - (μ[Z | ℱ n]) ω) * e n ω ∂μ +
      ∫ ω, (μ[Z | ℱ n]) ω * (μ[e n | ℱ n]) ω ∂μ := by
    have h2 : Integrable (fun ω => (μ[Z | ℱ n]) ω * e n ω) μ :=
      (hei n).bdd_mul integrable_condExp.aestronglyMeasurable (hZn n)
    have h3 : Integrable (fun ω => Z ω * e n ω) μ := (hei n).bdd_mul hZm hD
    have h4 : ∫ ω, (μ[Z | ℱ n]) ω * (μ[e n | ℱ n]) ω ∂μ = ∫ ω, (μ[Z | ℱ n]) ω * e n ω ∂μ := by
      rw [← integral_condExp (ℱ.le n) (f := fun ω => (μ[Z | ℱ n]) ω * e n ω)]
      exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
        h2 (hei n)).symm
    have h5 : Integrable (fun ω => (Z ω - (μ[Z | ℱ n]) ω) * e n ω) μ :=
      (h3.sub h2).congr (ae_of_all _ fun ω => (sub_mul _ _ _).symm)
    rw [h4, ← integral_add h5 h2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  have h2 : Tendsto (fun n => ∫ ω, (Z ω - (μ[Z | ℱ n]) ω) * e n ω ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * D * C) (fun n =>
      (hZm.sub integrable_condExp.aestronglyMeasurable).mul (he n)) (integrable_const _)
        (fun n => ?_) ?_
    · filter_upwards [hD, hZn n, hC n] with ω h3 h4 h5
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ((abs_sub _ _).trans (by linarith)) h5 (abs_nonneg _) ?_
      linarith [abs_nonneg (Z ω)]
    · filter_upwards [hlim, ae_all_iff.2 hC] with ω h3 h4
      have h5 : Tendsto (fun n => |Z ω - (μ[Z | ℱ n]) ω| * C) atTop (𝓝 0) := by
        simpa using ((h3.const_sub (Z ω)).abs).mul_const C
      refine squeeze_zero_norm (fun n => ?_) h5
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (h4 n) (abs_nonneg _)
  have h3 : Tendsto (fun n => ∫ ω, (μ[Z | ℱ n]) ω * (μ[e n | ℱ n]) ω ∂μ) atTop
      (𝓝 (∫ ω, Z ω * L ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => D * C) (fun n =>
      integrable_condExp.aestronglyMeasurable.mul integrable_condExp.aestronglyMeasurable)
        (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [hZn n, hen n] with ω h4 h5
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h4 h5 (abs_nonneg _) ((abs_nonneg _).trans h4)
    · filter_upwards [hlim, h] with ω h4 h5
      exact h4.mul h5
  have h4 := h2.add h3
  rw [zero_add] at h4
  exact h4.congr fun n => (h1 n).symm

end Stable

end CovarianceLoss.GeneralGains
