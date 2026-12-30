import CovarianceLoss.Intervention.EmpiricalVariance
import CovarianceLoss.SequenceTransfer.FergusonDirichlet
















namespace CovarianceLoss.SequenceTransfer

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.FixedKernel CovarianceLoss.GaussianInterval CovarianceLoss.Interior
open CovarianceLoss.Dirichlet CovarianceLoss.Intervention
open scoped ENNReal NNReal Topology

universe u

section Integrability

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

 
theorem uniformIntegrable_of_integral_sq_le {f : ι → Ω → ℝ} {c : ℝ} (hf : ∀ i, MemLp (f i) 2 μ)
    (hc : ∀ i, ∫ ω, f i ω ^ 2 ∂μ ≤ c) : UniformIntegrable f 1 μ := by
  have h1 (i : ι) : eLpNorm (f i) 2 μ ≤ ENNReal.ofReal √c := by
    rw [(hf i).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs, one_div]
    exact Real.rpow_le_rpow (integral_nonneg fun ω => sq_nonneg _) (hc i) (by norm_num)
  have h2 (i : ι) (s : Set Ω) :
      eLpNorm (f i) 1 (μ.restrict s) ≤ ENNReal.ofReal √c * μ s ^ (1 / 2 : ℝ) := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
      (hf i).aestronglyMeasurable.restrict).trans ?_
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      show (1 / 1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    exact mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans (h1 i)) le_rfl
  refine ⟨?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos (ENNReal.ofReal_ne_top (r := √c))
        (one_half_pos (α := ℝ))) (fun _ => bot_le) fun δ => ?_
    exact iSup_le fun i => iSup₂_le fun s hs => (h2 i s).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hs (by norm_num)))
  · refine lt_of_le_of_lt (iSup_le fun i => ?_) (ENNReal.mul_lt_top
      (ENNReal.ofReal_lt_top (r := √c)) (ENNReal.rpow_lt_top_of_nonneg
        (one_half_pos (α := ℝ)).le (measure_ne_top μ Set.univ)))
    have h4 := h2 i Set.univ
    rwa [Measure.restrict_univ] at h4

end Integrability

section Independent

variable {S : Type u} [MeasurableSpace S] {B : Set S} {D : Set (Set S)}

 
theorem isCid_infinitePi (P₀ : Measure S) [IsProbabilityMeasure P₀] :
    IsCid (Measure.infinitePi fun _ : ℕ => P₀) := by
  have h (B : Set S) (hB : MeasurableSet B) (n : ℕ) :
      prediction (Measure.infinitePi fun _ : ℕ => P₀) B n =ᵐ[Measure.infinitePi fun _ : ℕ => P₀]
        fun _ => P₀.real B := prediction_ae_eq (hasCondDistrib_next P₀ n) hB
  refine isCid_of_condExp_succ fun B hB n => ?_
  refine ((prefixFiltration S).condExp_condExp (hit B (n + 1)) n.le_succ).symm.trans
    ((condExp_congr_ae (h B hB (n + 1))).trans ?_)
  rw [condExp_const ((prefixFiltration S).le n)]
  exact (h B hB n).symm

 
theorem isCid_mixture {Θ : Type*} [MeasurableSpace Θ] {κ : Kernel Θ (ℕ → S)} {π : Measure Θ}
    (h : ∀ θ, IsCid (κ θ)) : IsCid (κ ∘ₘ π) := by
  intro n k hnk
  have hpre (k : ℕ) : Measurable fun ω : ℕ → S => (samplePrefix n ω, ω k) :=
    (measurable_samplePrefix n).prodMk (measurable_pi_apply k)
  rw [Measure.map_comp _ _ (hpre k), Measure.map_comp _ _ (hpre n)]
  refine Measure.comp_congr (ae_of_all _ fun θ => ?_)
  rw [Kernel.map_apply _ (hpre k), Kernel.map_apply _ (hpre n), h θ n k hnk]

 
theorem lintegral_sq_samplingError_infinitePi_le (P₀ : Measure S) [IsProbabilityMeasure P₀]
    (hB : MeasurableSet B) (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (samplingError B n ω ^ 2)
      ∂(Measure.infinitePi fun _ : ℕ => P₀) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [samplingError]
  have hf : Measurable (B.indicator (1 : S → ℝ)) := measurable_one.indicator hB
  have hb (x : S) : |B.indicator (1 : S → ℝ) x| ≤ 1 := by
    by_cases hx : x ∈ B <;> simp [hx]
  have h1 := integral_sq_empMean_sub (P := P₀) hf
    (MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)) hn
  have h2 := variance_le_sq_of_abs_le P₀ hf hb
  have h3 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P₀), samplingError B n ω =
      √n * (empMean (B.indicator 1) n (samplePrefix n ω) - ∫ y, B.indicator 1 y ∂P₀) := by
    filter_upwards [ae_tendsto_frequency hB P₀] with ω hω
    have h4 : limitFrequency B ω = P₀.real B := hω.limsup_eq
    rw [samplingError, h4, integral_indicator_one hB]
    rfl
  have h5 : Integrable (fun ω => samplingError B n ω ^ 2) (Measure.infinitePi fun _ : ℕ => P₀) :=
    Integrable.of_bound ((measurable_samplingError hB n).pow_const 2).aestronglyMeasurable (√n ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_samplingError_le n ω) 2)
  rw [← ofReal_integral_eq_lintegral_ofReal h5 (ae_of_all _ fun ω => sq_nonneg _),
    integral_congr_ae (h3.mono fun ω hω => by rw [hω]), h1]
  exact ENNReal.ofReal_le_one.2 (by simpa using h2)

 
theorem lintegral_mixture_le {Θ : Type*} [MeasurableSpace Θ] {κ : Kernel Θ (ℕ → S)} {π : Measure Θ}
    [IsProbabilityMeasure π] {F : (ℕ → S) → ℝ≥0∞} (hF : Measurable F) {c : ℝ≥0∞}
    (h : ∀ θ, ∫⁻ ω, F ω ∂(κ θ) ≤ c) : ∫⁻ ω, F ω ∂(κ ∘ₘ π) ≤ c := by
  rw [Measure.lintegral_bind κ.aemeasurable hF.aemeasurable]
  exact (lintegral_mono h).trans (by rw [lintegral_const, measure_univ, mul_one])

omit [MeasurableSpace S] in
theorem errorNorm_sq_le (hD : D.Finite) (n : ℕ) (ω : ℕ → S) :
    errorNorm D n ω ^ 2 ≤ ∑ B ∈ hD.toFinset, samplingError B n ω ^ 2 := by
  have h1 : errorNorm D n ω ≤ √(∑ B ∈ hD.toFinset, samplingError B n ω ^ 2) :=
    classNorm_le (Real.sqrt_nonneg _) fun B hB => Real.abs_le_sqrt
      (Finset.single_le_sum (f := fun B => samplingError B n ω ^ 2) (fun B _ => sq_nonneg _)
        (hD.mem_toFinset.2 hB))
  refine (pow_le_pow_left₀ (errorNorm_nonneg n ω) h1 2).trans_eq ?_
  exact Real.sq_sqrt (Finset.sum_nonneg fun B _ => sq_nonneg _)

 
theorem integral_sq_errorNorm_le {P : Measure (ℕ → S)} [IsFiniteMeasure P] (hD : D.Finite)
    (hm : ∀ B ∈ D, MeasurableSet B)
    (h : ∀ B ∈ D, ∀ n, ∫⁻ ω, ENNReal.ofReal (samplingError B n ω ^ 2) ∂P ≤ 1) (n : ℕ) :
    ∫ ω, errorNorm D n ω ^ 2 ∂P ≤ hD.toFinset.card := by
  have hi (B : Set S) (hB : B ∈ hD.toFinset) : Integrable (fun ω => samplingError B n ω ^ 2) P :=
    Integrable.of_bound ((measurable_samplingError (hm B (hD.mem_toFinset.1 hB)) n).pow_const
      2).aestronglyMeasurable (√n ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_samplingError_le n ω) 2)
  have h1 (B : Set S) (hB : B ∈ hD.toFinset) : ∫ ω, samplingError B n ω ^ 2 ∂P ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
      (hi B hB).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using h B (hD.mem_toFinset.1 hB) n)
  have h2 : Integrable (fun ω => ∑ B ∈ hD.toFinset, samplingError B n ω ^ 2) P :=
    integrable_finsetSum _ hi
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) h2
    (ae_of_all _ fun ω => errorNorm_sq_le hD n ω)).trans ?_
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_sum h1).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

 
theorem uniformIntegrable_errorNorm {P : Measure (ℕ → S)} [IsFiniteMeasure P] (hD : D.Finite)
    (hm : ∀ B ∈ D, MeasurableSet B)
    (h : ∀ B ∈ D, ∀ n, ∫⁻ ω, ENNReal.ofReal (samplingError B n ω ^ 2) ∂P ≤ 1) :
    UniformIntegrable (errorNorm D) 1 P := by
  refine uniformIntegrable_of_integral_sq_le (fun n => ?_) (integral_sq_errorNorm_le hD hm h)
  refine MemLp.of_bound (measurable_errorNorm (determines_self hD.countable hm)
    n).aestronglyMeasurable (√n) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (errorNorm_nonneg n ω)]
  exact errorNorm_le n ω

end Independent

section Mixtures

variable {S : Type u} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] {B : Set S}
  {D : Set (Set S)} {π : Measure (ProbabilityMeasure S)} [IsProbabilityMeasure π]

omit [IsProbabilityMeasure π] in


theorem isCid_drawSequence : IsCid (drawSequence S ∘ₘ π) :=
  isCid_mixture fun m => isCid_infinitePi (m : Measure S)

 
theorem lintegral_sq_samplingError_drawSequence_le (hB : MeasurableSet B) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (samplingError B n ω ^ 2) ∂(drawSequence S ∘ₘ π) ≤ 1 :=
  lintegral_mixture_le ((measurable_samplingError hB n).pow_const 2).ennreal_ofReal
    fun m => lintegral_sq_samplingError_infinitePi_le (m : Measure S) hB n




theorem tendstoInMeasure_predictiveError_of_prior {ν₀ : Measure S} [IsProbabilityMeasure ν₀]
    {α : ℝ} (hα : 0 < α) (hπ : π ≪ stickLaw α hα ν₀) (hD : D.Finite)
    (hm : ∀ B ∈ D, MeasurableSet B) {a : ∀ n, Kernel (Fin n → S) S} [∀ n, IsMarkovKernel (a n)]
    (ha : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (a n) (drawSequence S ∘ₘ π)) :
    TendstoInMeasure (drawSequence S ∘ₘ π) (predictiveError a D) atTop fun _ => 0 :=
  tendstoInMeasure_predictiveError_of_urn (isUrnLaw_dirichletMixture hα) hα isCid_drawSequence
    (hπ.comp_right (drawSequence S)) (determines_self hD.countable hm) ha
    (uniformIntegrable_errorNorm hD hm fun _ hB n =>
      lintegral_sq_samplingError_drawSequence_le (hm _ hB) n)
    (uniformIntegrable_errorNorm hD hm fun _ hB n =>
      lintegral_sq_samplingError_drawSequence_le (hm _ hB) n)

end Mixtures

end CovarianceLoss.SequenceTransfer
