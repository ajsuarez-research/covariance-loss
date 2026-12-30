import CovarianceLoss.GaussianInterval.RareRule
import CovarianceLoss.GaussianInterval.StableProjection
import CovarianceLoss.Intervention.LocalConvergence









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]



theorem exists_lintegral_iSup_error_le {X : ℕ → Ω → ℝ} (hX : UniformIntegrable X 2 μ)
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ n, 𝒢 n ≤ m₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n →
      ∫⁻ ω, ⨆ j ∈ range n, ENNReal.ofReal |X j ω - (μ[X j | 𝒢 j]) ω| ∂μ ≤
        ENNReal.ofReal (B + 2 * ε * √(n : ℝ)) := by
  obtain ⟨C, hC⟩ := hX.spec two_ne_zero ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.2 hε)
  refine ⟨2 * C, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hX2 (j : ℕ) : MemLp (X j) 2 μ := hX.memLp two_ne_zero j
  have hXi (j : ℕ) : Integrable (X j) μ := (hX2 j).integrable one_le_two
  obtain ⟨H, hH⟩ : ∃ H : ℕ → Ω → ℝ, H = fun j => {x | C ≤ ‖X j x‖₊}.indicator (X j) := ⟨_, rfl⟩
  have hHe (j : ℕ) : eLpNorm (H j) 2 μ ≤ ENNReal.ofReal ε := by
    rw [hH]
    exact hC j
  have hH2 (j : ℕ) : MemLp (H j) 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hHe j).trans_lt ENNReal.ofReal_lt_top)
  have hHi (j : ℕ) : Integrable (H j) μ := (hH2 j).integrable one_le_two
  have hB (j : ℕ) (ω : Ω) : ‖(X j - H j) ω‖ ≤ C := by
    have h0 : H j ω = {x | C ≤ ‖X j x‖₊}.indicator (X j) ω := by rw [hH]
    rw [Pi.sub_apply, h0]
    by_cases hω : ω ∈ {x | C ≤ ‖X j x‖₊}
    · rw [Set.indicator_of_mem hω, sub_self, norm_zero]
      exact C.2
    · rw [Set.indicator_of_notMem hω, sub_zero]
      have h1 : ¬C ≤ ‖X j ω‖₊ := hω
      exact_mod_cast (not_le.1 h1).le
  have hBc (j : ℕ) : ∀ᵐ ω ∂μ, ‖(μ[X j - H j | 𝒢 j]) ω‖ ≤ C :=
    ae_norm_condExp_le_of_bound (h𝒢 j) ((hXi j).sub (hHi j)).aestronglyMeasurable
      (ae_of_all _ (hB j))
  obtain ⟨y, hy⟩ : ∃ y : ℕ → Ω → ℝ, y = fun j => H j - μ[H j | 𝒢 j] := ⟨_, rfl⟩
  have hy2 (j : ℕ) : MemLp (y j) 2 μ := by
    rw [hy]
    exact (hH2 j).sub ((hH2 j).condExp one_le_two)
  have hysq (j : ℕ) : ∫⁻ ω, ENNReal.ofReal (y j ω ^ 2) ∂μ ≤ ENNReal.ofReal ((2 * ε) ^ 2) := by
    have h1 : eLpNorm (y j) 2 μ ≤ ENNReal.ofReal (2 * ε) := by
      rw [hy, two_mul, ENNReal.ofReal_add hε.le hε.le]
      exact (eLpNorm_sub_le one_le_two).trans (add_le_add (hHe j)
        ((eLpNorm_condExp_le_eLpNorm (H j) one_le_two).trans (hHe j)))
    rw [← Intervention.eLpNorm_two_sq (hy2 j).aestronglyMeasurable,
      ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left h1 2
  have hdec (j : ℕ) : ∀ᵐ ω ∂μ, |X j ω - (μ[X j | 𝒢 j]) ω| ≤
      2 * C + ε * √(n : ℝ) + y j ω ^ 2 / (4 * (ε * √(n : ℝ))) := by
    have h1 := condExp_add (m := 𝒢 j) ((hXi j).sub (hHi j)) (hHi j)
    rw [sub_add_cancel] at h1
    filter_upwards [h1, hBc j] with ω h1 h2
    have h3 : X j ω - (μ[X j | 𝒢 j]) ω =
        (X j - H j) ω - (μ[X j - H j | 𝒢 j]) ω + y j ω := by
      have h8 : y j ω = H j ω - (μ[H j | 𝒢 j]) ω := by
        rw [hy]
        rfl
      rw [h1, h8, Pi.add_apply, Pi.sub_apply]
      ring
    have h4 : |y j ω| ≤ ε * √(n : ℝ) + y j ω ^ 2 / (4 * (ε * √(n : ℝ))) := by
      have h5 : 0 < ε * √(n : ℝ) := mul_pos hε hs
      have h6 : ε * √(n : ℝ) + y j ω ^ 2 / (4 * (ε * √(n : ℝ))) - |y j ω| =
          (2 * (ε * √(n : ℝ)) - |y j ω|) ^ 2 / (4 * (ε * √(n : ℝ))) := by
        rw [← sq_abs (y j ω)]
        field_simp
        ring
      have h7 : 0 ≤ (2 * (ε * √(n : ℝ)) - |y j ω|) ^ 2 / (4 * (ε * √(n : ℝ))) := by positivity
      linarith
    have h5 := hB j ω
    rw [Real.norm_eq_abs] at h2 h5
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    have h6 := (abs_sub _ _).trans (add_le_add h5 h2)
    linarith
  have h1 : ∀ᵐ ω ∂μ, ⨆ j ∈ range n, ENNReal.ofReal |X j ω - (μ[X j | 𝒢 j]) ω| ≤
      ENNReal.ofReal (2 * C + ε * √(n : ℝ)) +
        ∑ j ∈ range n, ENNReal.ofReal ((4 * (ε * √(n : ℝ)))⁻¹) * ENNReal.ofReal (y j ω ^ 2) := by
    filter_upwards [ae_all_iff.2 hdec] with ω hω
    refine iSup₂_le fun j hj => (ENNReal.ofReal_le_ofReal (hω j)).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), div_eq_inv_mul,
      ENNReal.ofReal_mul (by positivity)]
    exact add_le_add le_rfl (single_le_sum (f := fun j => ENNReal.ofReal ((4 * (ε * √(n : ℝ)))⁻¹) *
      ENNReal.ofReal (y j ω ^ 2)) (fun j _ => zero_le) hj)
  have hym (j : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (y j ω ^ 2)) μ :=
    ((hy2 j).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum' _ fun j _ => (hym j).const_mul _]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 : ∑ j ∈ range n, ENNReal.ofReal ((4 * (ε * √(n : ℝ)))⁻¹) *
      ∫⁻ ω, ENNReal.ofReal (y j ω ^ 2) ∂μ ≤
        ∑ _j ∈ range n, ENNReal.ofReal ((4 * (ε * √(n : ℝ)))⁻¹ * (2 * ε) ^ 2) := by
    refine sum_le_sum fun j _ => ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (hysq j) _
  refine (add_le_add le_rfl h2).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have h3 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  field_simp
  linear_combination (-4 * ε) * h3



theorem tendsto_lintegral_iSup_error {X : ℕ → Ω → ℝ} (hX : UniformIntegrable X 2 μ)
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ n, 𝒢 n ≤ m₀) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ))⁻¹ *
      ∫⁻ ω, ⨆ j ∈ range n, ENNReal.ofReal |X j ω - (μ[X j | 𝒢 j]) ω| ∂μ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have h0 : min η 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have h1 : 0 < (min η 1).toReal := ENNReal.toReal_pos (lt_min hη one_pos).ne' h0
  obtain ⟨B, hB0, hB⟩ := exists_lintegral_iSup_error_le hX h𝒢 (ε := (min η 1).toReal / 4)
    (by positivity)
  have h2 : Tendsto (fun n : ℕ => B * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_sqrt_natCast.const_mul B
  filter_upwards [h2.eventually (ge_mem_nhds (half_pos h1)), eventually_ge_atTop 1] with n h3 hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  refine (mul_le_mul_right (hB n hn) _).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
  refine (ENNReal.ofReal_le_ofReal (?_ : _ ≤ (min η 1).toReal)).trans ?_
  · have h4 : (√(n : ℝ))⁻¹ * (B + 2 * ((min η 1).toReal / 4) * √(n : ℝ)) =
        B * (√(n : ℝ))⁻¹ + (min η 1).toReal / 2 := by
      field_simp
      ring
    rw [h4]
    linarith
  · rw [ENNReal.ofReal_toReal h0]
    exact min_le_left _ _

end CovarianceLoss.GaussianInterval
