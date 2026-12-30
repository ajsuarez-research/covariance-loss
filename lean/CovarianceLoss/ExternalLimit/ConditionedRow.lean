import CovarianceLoss.GaussianInterval.MartingaleCLT
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Martingale.Convergence



















namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset GaussianInterval
open scoped Topology ENNReal symmDiff

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}



theorem condExp_cond_ae_eq [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀) {F : Set Ω}
    (hF : MeasurableSet[m] F) (hF0 : μ F ≠ 0) {f : Ω → ℝ} (hf : Integrable f μ) :
    (cond μ F)[f | m] =ᵐ[cond μ F] μ[f | m] := by
  have : IsProbabilityMeasure (cond μ F) := cond_isProbabilityMeasure hF0
  have hc : (μ F)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hF0
  have hi {g : Ω → ℝ} (hg : Integrable g μ) : Integrable g (cond μ F) :=
    (hg.restrict (s := F)).smul_measure hc
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hi hf)
    (fun s _ _ => (hi integrable_condExp).integrableOn) (fun s hs _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  have hr : (cond μ F).restrict s = (μ F)⁻¹ • μ.restrict (s ∩ F) := by
    rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict (hm s hs)]
  rw [hr, integral_smul_measure, integral_smul_measure, setIntegral_condExp hm hf (hs.inter hF)]

 
theorem integral_cond_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : Set Ω)
    (f : Ω → G) : ∫ ω, f ω ∂(cond μ F) = (μ.real F)⁻¹ • ∫ ω in F, f ω ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv]
  rfl




theorem martingaleRow_conditioned
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {S v : ℕ → Ω → ℝ} {b : ℝ} {K : ℕ}
    (h : MartingaleRow μ ℱ S v b K) {j : ℕ} {F : Set Ω} (hF : MeasurableSet[ℱ j] F)
    (hF0 : μ F ≠ 0) (h0 : ∀ k < j, ∀ᵐ ω ∂μ, S (k + 1) ω = S k ω)
    (hv0 : ∀ k < j, ∀ᵐ ω ∂μ, v k ω = 0) : MartingaleRow (cond μ F) ℱ S v b K := by
  have hac : cond μ F ≪ μ := cond_absolutelyContinuous
  refine ⟨hac.ae_le h.start, h.adapted, h.adapted_variance, fun k hk => hac.ae_le (h.bound k hk),
    fun k hk => ?_, fun k hk => ?_⟩
  · rcases lt_or_ge k j with hkj | hkj
    · have h1 : (fun ω => S (k + 1) ω - S k ω) =ᵐ[cond μ F] 0 := by
        filter_upwards [hac.ae_le (h0 k hkj)] with ω hω
        rw [hω, sub_self, Pi.zero_apply]
      exact (condExp_congr_ae h1).trans (.of_eq condExp_zero)
    · exact (condExp_cond_ae_eq (ℱ.le k) (ℱ.mono hkj _ hF) hF0
        ((h.memLp_increment hk 1).integrable le_rfl)).trans (hac.ae_eq (h.centred k hk))
  · rcases lt_or_ge k j with hkj | hkj
    · have h1 : (fun ω => (S (k + 1) ω - S k ω) ^ 2) =ᵐ[cond μ F] 0 := by
        filter_upwards [hac.ae_le (h0 k hkj)] with ω hω
        rw [hω, sub_self, Pi.zero_apply]
        exact zero_pow two_ne_zero
      have h2 : (0 : Ω → ℝ) =ᵐ[cond μ F] v k := by
        filter_upwards [hac.ae_le (hv0 k hkj)] with ω hω
        rw [hω, Pi.zero_apply]
      exact ((condExp_congr_ae h1).trans (.of_eq condExp_zero)).trans h2
    · exact (condExp_cond_ae_eq (ℱ.le k) (ℱ.mono hkj _ hF) hF0
        (h.memLp_increment hk 2).integrable_sq).trans (hac.ae_eq (h.variance k hk))

 
theorem exists_measurableSet_measureReal_symmDiff_le [IsFiniteMeasure μ] (ℱ : Filtration ℕ m₀)
    {E : Set Ω} (hE : MeasurableSet[⨆ k, ℱ k] E) {η : ℝ} (hη : 0 < η) :
    ∃ j, ∃ F, MeasurableSet[ℱ j] F ∧ μ.real (E ∆ F) ≤ η := by
  have hle : ⨆ k, ℱ k ≤ m₀ := iSup_le ℱ.le
  have hEm : MeasurableSet E := hle E hE
  obtain ⟨g, hg⟩ : ∃ g : Ω → ℝ, g = E.indicator fun _ => 1 := ⟨_, rfl⟩
  have hgm : StronglyMeasurable[⨆ k, ℱ k] g := by
    rw [hg]
    exact stronglyMeasurable_const.indicator hE
  have hgi : Integrable g μ := by
    rw [hg]
    exact (integrable_const 1).indicator hEm
  obtain ⟨j, hj⟩ := (ENNReal.tendsto_atTop_zero.1 (hgi.tendsto_eLpNorm_condExp hgm))
    (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.2 (half_pos hη))
  have hj' := hj j le_rfl
  obtain ⟨F, hFdef⟩ : ∃ F : Set Ω, F = {ω | 1 / 2 < (μ[g | ℱ j]) ω} := ⟨_, rfl⟩
  have hFj : MeasurableSet[ℱ j] F := by
    rw [hFdef]
    exact measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hFm : MeasurableSet F := ℱ.le j F hFj
  have hdi : Integrable (μ[g | ℱ j] - g) μ := integrable_condExp.sub hgi
  have hpt (ω : Ω) : (E ∆ F).indicator (fun _ => (1 : ℝ)) ω ≤ 2 * ‖(μ[g | ℱ j] - g) ω‖ := by
    rw [Pi.sub_apply, Real.norm_eq_abs]
    by_cases hω : ω ∈ E ∆ F
    · rw [Set.indicator_of_mem hω]
      rcases hω with ⟨hωE, hωF⟩ | ⟨hωF, hωE⟩
      · have h1 : (μ[g | ℱ j]) ω ≤ 1 / 2 := by
          rw [hFdef] at hωF
          exact not_lt.1 hωF
        have h2 : g ω = 1 := by rw [hg, Set.indicator_of_mem hωE]
        rw [h2, abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have h1 : 1 / 2 < (μ[g | ℱ j]) ω := by
          rw [hFdef] at hωF
          exact hωF
        have h2 : g ω = 0 := by rw [hg, Set.indicator_of_notMem hωE]
        rw [h2, sub_zero, abs_of_nonneg (by linarith)]
        linarith
    · rw [Set.indicator_of_notMem hω]
      positivity
  have h1 : μ.real (E ∆ F) ≤ 2 * ∫ ω, ‖(μ[g | ℱ j] - g) ω‖ ∂μ := by
    have h2 : ∫ ω, (E ∆ F).indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real (E ∆ F) := by
      rw [integral_indicator_const _ (hEm.symmDiff hFm), smul_eq_mul, mul_one]
    rw [← h2, ← integral_const_mul]
    exact integral_mono ((integrable_const 1).indicator (hEm.symmDiff hFm))
      (hdi.norm.const_mul 2) hpt
  have h3 : ∫ ω, ‖(μ[g | ℱ j] - g) ω‖ ∂μ ≤ η / 2 := by
    rw [integral_norm_eq_lintegral_eNorm hdi.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hdi.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hη).le hj'
  exact ⟨j, F, hFj, h1.trans (by linarith)⟩



theorem norm_setIntegral_sub_setIntegral_le [IsFiniteMeasure μ] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) {f : Ω → G}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ ω, ‖f ω‖ ≤ C) :
    ‖∫ ω in E, f ω ∂μ - ∫ ω in F, f ω ∂μ‖ ≤ C * μ.real (E ∆ F) := by
  have hi : Integrable f μ := .of_bound hf C (.of_forall hC)
  have hC0 (ω : Ω) : 0 ≤ C := (norm_nonneg _).trans (hC ω)
  have hpt (ω : Ω) : ‖E.indicator f ω - F.indicator f ω‖ ≤ (E ∆ F).indicator (fun _ => C) ω := by
    by_cases hωE : ω ∈ E <;> by_cases hωF : ω ∈ F
    · rw [Set.indicator_of_mem hωE, Set.indicator_of_mem hωF, sub_self, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hC0 ω) _
    · rw [Set.indicator_of_mem hωE, Set.indicator_of_notMem hωF, sub_zero,
        Set.indicator_of_mem (Or.inl ⟨hωE, hωF⟩)]
      exact hC ω
    · rw [Set.indicator_of_notMem hωE, Set.indicator_of_mem hωF, zero_sub, norm_neg,
        Set.indicator_of_mem (Or.inr ⟨hωF, hωE⟩)]
      exact hC ω
    · rw [Set.indicator_of_notMem hωE, Set.indicator_of_notMem hωF, sub_self, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hC0 ω) _
  rw [← integral_indicator hE, ← integral_indicator hF, ← integral_sub (hi.indicator hE)
    (hi.indicator hF)]
  refine (norm_integral_le_of_norm_le ((integrable_const C).indicator (hE.symmDiff hF))
    (.of_forall hpt)).trans (le_of_eq ?_)
  rw [integral_indicator_const _ (hE.symmDiff hF), smul_eq_mul, mul_comm]

end CovarianceLoss.ExternalLimit
