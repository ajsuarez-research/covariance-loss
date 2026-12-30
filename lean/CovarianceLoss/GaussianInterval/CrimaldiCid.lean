import CovarianceLoss.GaussianInterval.CrimaldiTheorem
import Mathlib.Probability.IdentDistrib

















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}




structure IsAdaptedCid (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (Y : ℕ → Ω → ℝ) : Prop where
  adapted : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (Y n)
  same_law : ∀ n j κ, IsCondLaw μ (𝒢 n) (Y n) κ → IsCondLaw μ (𝒢 n) (Y (n + j)) κ

section UniformIntegrability

variable [IsFiniteMeasure μ]



theorem uniformIntegrable_condExp_sequence {Y : ℕ → Ω → ℝ} (hY : UniformIntegrable Y 1 μ)
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ n, 𝒢 n ≤ m₀) :
    UniformIntegrable (fun n => μ[Y n | 𝒢 n]) 1 μ := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ n, eLpNorm (Y n) 1 μ ≤ C :=
    ⟨(⨆ n, eLpNorm (Y n) 1 μ).toNNReal, fun n => by
      rw [ENNReal.coe_toNNReal hY.iSup_eLpNorm_lt.ne]
      exact le_iSup (fun n => eLpNorm (Y n) 1 μ) n⟩
  have hYi (n : ℕ) : Integrable (Y n) μ := memLp_one_iff_integrable.1 (hY.memLp one_ne_zero n)
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun n => (stronglyMeasurable_condExp.mono (h𝒢 n)).aestronglyMeasurable) fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := unifIntegrable_iff.1 hY.unifIntegrable ε hε
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ≥0, 0 < K ∧ (C : ℝ≥0∞) / K ≤ δ := by
    rcases eq_or_ne δ ∞ with rfl | hδt
    · exact ⟨1, one_pos, le_top⟩
    · lift δ to ℝ≥0 using hδt
      have h1 : 0 < δ := by exact_mod_cast hδ
      refine ⟨C / δ + 1, by positivity, ?_⟩
      rw [← ENNReal.coe_div (by positivity), ENNReal.coe_le_coe, div_le_iff₀ (by positivity),
        mul_add, mul_div_cancel₀ _ h1.ne']
      exact le_add_of_nonneg_right (by positivity)
  refine ⟨K, fun n => ?_⟩
  set s : Set Ω := {x | K ≤ ‖(μ[Y n | 𝒢 n]) x‖₊} with hs
  have hsm : MeasurableSet[𝒢 n] s :=
    (measurable_nnNorm.comp stronglyMeasurable_condExp.measurable) measurableSet_Ici
  have h1 : μ s ≤ δ := by
    have h2 := mul_meas_ge_le_lintegral₀ (μ := μ) (f := fun x => ‖(μ[Y n | 𝒢 n]) x‖ₑ)
      (stronglyMeasurable_condExp.mono (h𝒢 n)).measurable.eNorm.aemeasurable K
    have h3 : ∫⁻ x, ‖(μ[Y n | 𝒢 n]) x‖ₑ ∂μ ≤ C := by
      rw [← eLpNorm_one_eq_lintegral_eNorm
        (stronglyMeasurable_condExp.mono (h𝒢 n)).aestronglyMeasurable]
      exact (eLpNorm_condExp_le_eLpNorm (Y n) le_rfl).trans (hC n)
    have h4 : s = {x | (K : ℝ≥0∞) ≤ ‖(μ[Y n | 𝒢 n]) x‖ₑ} := by
      ext x
      simp only [hs, Set.mem_ofPred_eq, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    rw [h4]
    refine le_trans ?_ hK
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hK0.ne')) (Or.inl ENNReal.coe_ne_top),
      mul_comm]
    exact h2.trans h3
  have h2 := condExp_indicator (m := 𝒢 n) (hYi n) hsm
  rw [← eLpNorm_congr_ae h2]
  refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (h𝒢 n _ hsm).nullMeasurableSet]
  exact h n s h1

end UniformIntegrability

namespace IsAdaptedCid

variable [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m₀} {Y : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem measurable (h : IsAdaptedCid μ 𝒢 Y) (n : ℕ) : Measurable (Y n) :=
  ((h.adapted n).mono (𝒢.le _)).measurable

 
theorem condExp_add (h : IsAdaptedCid μ 𝒢 Y) (hi : ∀ n, Integrable (Y n) μ) (n j : ℕ) :
    μ[Y (n + j) | 𝒢 n] =ᵐ[μ] μ[Y n | 𝒢 n] := by
  obtain ⟨κ, hκ⟩ := exists_isCondLaw (μ := μ) (𝒢.le n) (h.measurable n).aemeasurable
  have h1 := hκ.condExp_comp (𝒢.le n) (h.measurable n).aemeasurable stronglyMeasurable_id (hi n)
  have h2 := (h.same_law n j κ hκ).condExp_comp (𝒢.le n) (h.measurable (n + j)).aemeasurable
    stronglyMeasurable_id (hi (n + j))
  exact h2.trans h1.symm

 
theorem identDistrib (h : IsAdaptedCid μ 𝒢 Y) (j : ℕ) : IdentDistrib (Y j) (Y 0) μ μ where
  aemeasurable_fst := (h.measurable j).aemeasurable
  aemeasurable_snd := (h.measurable 0).aemeasurable
  map_eq := by
    obtain ⟨κ, hκ⟩ := exists_isCondLaw (μ := μ) (𝒢.le 0) (h.measurable 0).aemeasurable
    have h1 := h.same_law 0 j κ hκ
    rw [zero_add] at h1
    ext B hB
    have h2 := (h1.condExp B hB).symm.trans (hκ.condExp B hB)
    have h3 (i : ℕ) : ∫ ω, (μ[(Y i ⁻¹' B).indicator fun _ => (1 : ℝ) | 𝒢 0]) ω ∂μ =
        μ.real (Y i ⁻¹' B) := by
      rw [integral_condExp (𝒢.le 0), integral_indicator_const _ (h.measurable i hB), smul_eq_mul,
        mul_one]
    have h4 := (h3 j).symm.trans ((integral_congr_ae h2).trans (h3 0))
    rw [Measure.map_apply (h.measurable j) hB, Measure.map_apply (h.measurable 0) hB]
    exact (measureReal_eq_measureReal_iff).1 h4

 
theorem martingale (h : IsAdaptedCid μ 𝒢 Y) (hi : ∀ n, Integrable (Y n) μ) :
    Martingale (fun n => μ[Y n | 𝒢 n]) 𝒢 μ := by
  refine martingale_nat (fun n => stronglyMeasurable_condExp) (fun n => integrable_condExp)
    fun n => ?_
  exact (h.condExp_add hi n 1).symm.trans
    (condExp_condExp_of_le (𝒢.mono (Nat.le_succ n)) (𝒢.le (n + 1))).symm

theorem uniformIntegrable (h : IsAdaptedCid μ 𝒢 Y) (hi : ∀ n, Integrable (Y n) μ) :
    UniformIntegrable (fun n => μ[Y n | 𝒢 n]) 1 μ :=
  uniformIntegrable_condExp_sequence (MemLp.uniformIntegrable_of_identDistrib le_rfl
    ENNReal.one_ne_top (memLp_one_iff_integrable.2 (hi 0)) h.identDistrib) fun n => 𝒢.le n




theorem exists_limit (h : IsAdaptedCid μ 𝒢 Y) (hi : ∀ n, Integrable (Y n) μ) :
    ∃ V : Ω → ℝ, Integrable V μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => (μ[Y n | 𝒢 n]) ω) atTop (𝓝 (V ω))) ∧
      Tendsto (fun n => eLpNorm (μ[Y n | 𝒢 n] - V) 1 μ) atTop (𝓝 0) ∧
      ∀ n, μ[Y n | 𝒢 n] =ᵐ[μ] μ[V | 𝒢 n] := by
  have hm := h.martingale hi
  have hu := h.uniformIntegrable hi
  have h1 := hm.submartingale.tendsto_eLpNorm_one_limitProcess hu
  have h2 : Integrable (𝒢.limitProcess (fun n => μ[Y n | 𝒢 n]) μ) μ :=
    memLp_one_iff_integrable.1
      (hm.submartingale.memLp_limitProcess hu.iSup_eLpNorm_lt one_ne_zero)
  exact ⟨_, h2, hm.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hu, h1,
    hm.eq_condExp_of_tendsto_eLpNorm h2 h1⟩



theorem limit_of_ae (h : IsAdaptedCid μ 𝒢 Y) (hi : ∀ n, Integrable (Y n) μ) {V : Ω → ℝ}
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[Y n | 𝒢 n]) ω) atTop (𝓝 (V ω))) :
    Integrable V μ ∧ Tendsto (fun n => eLpNorm (μ[Y n | 𝒢 n] - V) 1 μ) atTop (𝓝 0) := by
  obtain ⟨V', h1, h2, h3, -⟩ := h.exists_limit hi
  have h4 : V' =ᵐ[μ] V := by
    filter_upwards [hV, h2] with ω h5 h6 using tendsto_nhds_unique h6 h5
  refine ⟨h1.congr h4, h3.congr fun n => eLpNorm_congr_ae ?_⟩
  filter_upwards [h4] with ω hω
  rw [Pi.sub_apply, Pi.sub_apply, hω]

end IsAdaptedCid

section Corollaries

variable [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m₀} {Y : ℕ → Ω → ℝ} {V U : Ω → ℝ}





theorem crimaldi_cid (h : IsAdaptedCid μ 𝒢 Y) (hi : ∀ n, Integrable (Y n) μ)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[Y n | 𝒢 n]) ω) atTop (𝓝 (V ω)))
    (ha : ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√(k : ℝ) *
      |(μ[Y k | 𝒢 k]) ω - (μ[Y (k + 1) | 𝒢 (k + 1)]) ω|) ∂μ ≠ ∞) (hU0 : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    (hb : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ∑' k, ENNReal.ofReal
      (((μ[Y (n + k) | 𝒢 (n + k)]) ω - (μ[Y (n + k + 1) | 𝒢 (n + k + 1)]) ω) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (U ω)))) :
    ConvergesConditionally μ (fun n => 𝒢 n) (fun n ω => √(n : ℝ) * ((μ[Y n | 𝒢 n]) ω - V ω))
      (randomNormal 0 U) :=
  crimaldi_martingale (h.martingale hi) (h.limit_of_ae hi hV).1 (h.limit_of_ae hi hV).2 ha hU0 hb

omit [IsProbabilityMeasure μ] in



theorem ConvergesConditionally.add_known [IsFiniteMeasure μ] {𝒢 : ℕ → MeasurableSpace Ω}
    (h𝒢 : ∀ n, 𝒢 n ≤ m₀) {X Z : ℕ → Ω → ℝ} {Z' : Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) μ)
    (hZm : ∀ n, StronglyMeasurable[𝒢 n] (Z n)) (hU0 : ∀ᵐ ω ∂μ, 0 ≤ U ω) (hUm : AEMeasurable U μ)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 (Z' ω)))
    (h : ConvergesConditionally μ 𝒢 X (randomNormal 0 U)) :
    ConvergesConditionally μ 𝒢 (fun n ω => Z n ω + X n ω) (randomNormal Z' U) := by
  have hZm' (n : ℕ) : Measurable (Z n) := ((hZm n).mono (h𝒢 n)).measurable
  have hZ'm : AEMeasurable Z' μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hZm' n).aemeasurable) hZ
  refine ConvergesConditionally.congr_limit ?_
    (randomNormal_congr hZ'm.ae_eq_mk.symm hUm.ae_eq_mk.symm)
  have h1 := (convergesConditionally_iff_condExp_exp h𝒢 hX
    (measurable_randomNormal (Z := 0) measurable_zero hUm.measurable_mk)).1
      (h.congr_limit (randomNormal_congr (EventuallyEq.refl _ (0 : Ω → ℝ)) hUm.ae_eq_mk))
  refine (convergesConditionally_iff_condExp_exp h𝒢 (fun n => (hZm' n).aemeasurable.add (hX n))
    (measurable_randomNormal hZ'm.measurable_mk hUm.measurable_mk)).2 fun t => ?_
  have hE {R : Ω → ℝ} (hR : AEMeasurable R μ) :
      Integrable (fun ω => Complex.exp (((t * R ω : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => by
      rw [Complex.norm_exp_ofReal_mul_I])
  have hmul (n : ℕ) (ω : Ω) : Complex.exp (((t * (Z n ω + X n ω) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t * Z n ω : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t * X n ω : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, mul_add]
  have h2 : ∀ᵐ ω ∂μ, ∀ n,
      (μ[fun ω' => Complex.exp (((t * (Z n ω' + X n ω') : ℝ) : ℂ) * Complex.I) | 𝒢 n]) ω =
        Complex.exp (((t * Z n ω : ℝ) : ℂ) * Complex.I) *
          (μ[fun ω' => Complex.exp (((t * X n ω' : ℝ) : ℂ) * Complex.I) | 𝒢 n]) ω := by
    refine ae_all_iff.2 fun n => ?_
    have h3 : StronglyMeasurable[𝒢 n] fun ω =>
        Complex.exp (((t * Z n ω : ℝ) : ℂ) * Complex.I) :=
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I))
        |>.comp_stronglyMeasurable (hZm n)
    have h4 := hE ((hZm' n).aemeasurable.add (hX n))
    simp only [Pi.add_apply, hmul] at h4
    simp only [hmul]
    exact condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) h3 h4 (hE (hX n))
  filter_upwards [h1 t, h2, hZ, hZ'm.ae_eq_mk, hU0, hUm.ae_eq_mk] with ω h3 h4 h5 h6 h7 h8
  rw [h8] at h7
  rw [charFun_randomNormal h7, Pi.zero_apply, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul] at h3
  rw [charFun_randomNormal h7, ← h6]
  have h9 : Tendsto (fun n => Complex.exp (((t * Z n ω : ℝ) : ℂ) * Complex.I)) atTop
      (𝓝 (Complex.exp (((t * Z' ω : ℝ) : ℂ) * Complex.I))) :=
    ((by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)).tendsto _).comp h5
  exact (h9.mul h3).congr fun n => (h4 n).symm




theorem crimaldi_cid_empirical {Z : Ω → ℝ} (h : IsAdaptedCid μ 𝒢 Y) (hi : ∀ n, Integrable (Y n) μ)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[Y n | 𝒢 n]) ω) atTop (𝓝 (V ω)))
    (ha : ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√(k : ℝ) *
      |(μ[Y k | 𝒢 k]) ω - (μ[Y (k + 1) | 𝒢 (k + 1)]) ω|) ∂μ ≠ ∞) (hU0 : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    (hb : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ∑' k, ENNReal.ofReal
      (((μ[Y (n + k) | 𝒢 (n + k)]) ω - (μ[Y (n + k + 1) | 𝒢 (n + k + 1)]) ω) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (U ω))))
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => √(n : ℝ) * ((∑ j ∈ range n, Y j ω) / n -
      (μ[Y n | 𝒢 n]) ω)) atTop (𝓝 (Z ω))) :
    ConvergesConditionally μ (fun n => 𝒢 n) (fun n ω => √(n : ℝ) * ((∑ j ∈ range n, Y j ω) / n -
      V ω)) (randomNormal Z U) := by
  have hVi := (h.limit_of_ae hi hV).1
  have hm (n : ℕ) : StronglyMeasurable[𝒢 n] fun ω => (∑ j ∈ range n, Y j ω) / n := by
    have h1 : StronglyMeasurable[𝒢 n] fun ω => ∑ j ∈ range n, Y j ω :=
      Finset.stronglyMeasurable_fun_sum _ fun j hj =>
        (h.adapted j).mono (𝒢.mono (Nat.succ_le_of_lt (mem_range.1 hj)))
    simp only [div_eq_mul_inv]
    exact h1.mul_const _
  have hUm : AEMeasurable U μ := by
    obtain ⟨U', h1, h2⟩ := exists_measurable_version (𝒰 := m₀) (μ := μ) (fun n =>
      (measurable_tsum_ofReal_sq fun k =>
        ((stronglyMeasurable_condExp.mono (𝒢.le (n + k))).measurable.sub
          (stronglyMeasurable_condExp.mono (𝒢.le (n + k + 1))).measurable)).const_mul _) hU0 hb
    exact ⟨U', h1, h2⟩
  have h1 := (crimaldi_cid h hi hV ha hU0 hb).add_known (fun n => 𝒢.le n)
    (fun n => ((integrable_condExp.sub hVi).const_mul _).aestronglyMeasurable.aemeasurable)
    (fun n => ((hm n).sub stronglyMeasurable_condExp).const_mul (√(n : ℝ))) hU0 hUm hZ
  refine fun κ hκ => h1 κ fun n => ?_
  convert hκ n using 1
  funext ω
  simp only [Pi.sub_apply]
  ring

end Corollaries

end CovarianceLoss.GaussianInterval
