import CovarianceLoss.FeatureLimit

open MeasureTheory Filter Topology
open scoped ENNReal

namespace CovarianceLoss.HilbertCoupling

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {V : Ω → H}

theorem unifIntegrable_condExp_Lp (ℱ : Filtration ℕ m₀) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hfin : p ≠ ∞) (hV : MemLp V p μ) :
    UnifIntegrable (fun k ↦ μ[V | ℱ k]) p μ := by
  have hp' : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one, ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin]
    exact hp
  have hpos := zero_lt_one.trans_le hp'
  have hi := hV.integrable_norm_rpow (zero_lt_one.trans_le hp).ne' hfin
  have h := hi.uniformIntegrable_condExp ℱ.le
  refine unifIntegrable_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hs⟩ := unifIntegrable_iff.1 h.unifIntegrable _
    (ENNReal.rpow_pos_of_nonneg hε hpos.le)
  refine ⟨δ, hδ, fun k s hμs ↦ (ENNReal.rpow_le_rpow_iff hpos).1 ?_⟩
  have hmeas : AEStronglyMeasurable (μ[V | ℱ k]) (μ.restrict s) :=
    integrable_condExp.1.restrict
  have he := eLpNorm_norm_rpow (p := 1) _ hmeas hpos
  rw [one_mul, ENNReal.ofReal_toReal hfin] at he
  rw [← he]
  refine le_trans (eLpNorm_mono_ae_real
    (hmeas.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_) (hs k s hμs)
  filter_upwards [(Integrable.norm_condExp_rpow_le (m := ℱ k) hp' hi).filter_mono ae_restrict_le]
    with ω hω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact hω

theorem tendsto_Lp_condExp [TopologicalSpace.SeparableSpace H]
    (ℱ : Filtration ℕ m₀) {p : ℝ≥0∞} (hp : 1 ≤ p) (hfin : p ≠ ∞) (hV : MemLp V p μ) :
    Tendsto (fun k ↦ eLpNorm (μ[V | ℱ k] - μ[V | ⨆ j, ℱ j]) p μ) atTop (𝓝 0) :=
  tendsto_Lp_finite_of_tendsto_ae hp hfin (fun _ ↦ integrable_condExp.1) (hV.condExp hp)
    (unifIntegrable_condExp_Lp ℱ hp hfin hV) (tendsto_ae_condExp ℱ V)

omit [IsFiniteMeasure μ] [NormedSpace ℝ H] [CompleteSpace H] in
theorem integral_sq_eq (hV : MemLp V 2 μ) :
    (∫ ω, ‖V ω‖ ^ 2 ∂μ) = (eLpNorm V 2 μ).toReal ^ 2 := by
  rw [hV.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt]
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem feature_mean_square_limit [TopologicalSpace.SeparableSpace H]
    (ℱ : Filtration ℕ m₀) (Q : ℕ → Ω → H) (n : ℕ) (Θ : Ω → H) (hV : MemLp V 2 μ)
    (hQ : ∀ k, Q (n + k) =ᵐ[μ] μ[V | ℱ k])
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Q (n + k) ω) atTop (𝓝 (Θ ω))) :
    Tendsto (fun k ↦ ∫ ω, ‖Q (n + k) ω - Θ ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have he := terminal_condExp ℱ Q n Θ hQ hΘ
  have hlim := tendsto_Lp_condExp ℱ (by norm_num) (by norm_num) hV
  have ht := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).pow 2
  simp only [Function.comp_def, ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at ht
  refine ht.congr fun k ↦ ?_
  have hm : MemLp (Q (n + k) - Θ) 2 μ :=
    ((hV.condExp (by norm_num)).ae_eq (hQ k).symm).sub
      ((hV.condExp (by norm_num)).ae_eq he.symm)
  exact (integral_sq_eq hm).trans (by rw [eLpNorm_congr_ae ((hQ k).sub he)]) |>.symm

end CovarianceLoss.HilbertCoupling
