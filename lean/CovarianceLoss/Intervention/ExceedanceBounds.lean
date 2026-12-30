import CovarianceLoss.Intervention.BlockOverlap
import CovarianceLoss.Intervention.ExceedanceOverlap













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped Topology ENNReal

universe u v

section Rule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {Ψ : E → H} {B : ℝ} (R : HarmonicRule E a) (P : Measure E)

 
theorem exceedances_meanError_eq_zero [IsProbabilityMeasure P] (hB : ∀ y, ‖Ψ y‖ ≤ B) {ε : ℝ}
    (hε : 2 * B ≤ ε) (ω : ℕ → E) :
    exceedances (fun n ω => ‖meanError R Ψ P n ω‖) ε ω = 0 := by
  rw [exceedances, tsum_eq_zero_iff]
  intro n
  refine Set.indicator_of_notMem (fun h => ?_) _
  exact absurd h (not_lt.2 ((norm_meanError_le R P hB n ω).trans hε))

theorem measurable_norm_meanError (hΨ : StronglyMeasurable Ψ) (n : ℕ) :
    Measurable fun ω => ‖meanError R Ψ P n ω‖ :=
  (stronglyMeasurable_meanError R P hΨ n).norm.measurable

theorem integrable_norm_meanError_pow [IsProbabilityMeasure P] (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) (n k : ℕ) :
    Integrable (fun ω => ‖meanError R Ψ P n ω‖ ^ k) (Measure.infinitePi fun _ : ℕ => P) := by
  refine Integrable.of_bound ((measurable_norm_meanError R P hΨ n).pow_const k).aestronglyMeasurable
    ((2 * B) ^ k) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_meanError_le R P hB n ω) k

end Rule







theorem exists_exceedance_bounds {a : ℝ} (ha : 0 < a) {m : ℕ → ℝ} (B L : ℝ)
    (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type u) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
      (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (R : HarmonicRule E a) (M : Mixture R) (Ψ : E → H) (P : Measure E) [IsProbabilityMeasure P],
      M.WithinBudget m → M.BoundedOperators Ψ L → StronglyMeasurable Ψ → (∀ y, ‖Ψ y‖ ≤ B) →
        (∀ ε : ℝ, 0 < ε → ∫⁻ ω, exceedances (fun n ω => ‖meanError R Ψ P n ω‖) ε ω
          ∂(Measure.infinitePi fun _ : ℕ => P) ≤ ENNReal.ofReal (C / ε ^ 2)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∑ n ∈ range N, (Measure.infinitePi fun _ : ℕ => P).real
          {ω | ε < ‖meanError R Ψ P n ω‖} ≤ C * min (N : ℝ) (1 / ε ^ 2)) ∧
        (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
          Tendsto (fun n => meanError R Ψ P n ω) atTop (𝓝 0)) ∧
        (∀ n : ℕ, ∫ ω, ∑ i ∈ range n, M.weight i (samplePrefix i ω) * ‖meanError R Ψ P i ω‖
          ∂(Measure.infinitePi fun _ : ℕ => P) ≤ 2 * √(C * m n)) ∧
        ∀ n : ℕ, lpNorm (fun ω => ∑ i ∈ range n,
          M.weight i (samplePrefix i ω) * ‖meanError R Ψ P i ω‖) 2
            (Measure.infinitePi fun _ : ℕ => P) ≤ C * (1 + √(m n)) := by
  obtain ⟨C, hC, h⟩ := exists_moment_bounds.{u, v} ha B L hm
  have hD : 0 ≤ 2 * √C := by positivity
  set K := max (max 1 (2 * √C)) (max (2 * |B|) (6 * C)) with hK
  have hK1 : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : 2 * √C ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK3 : 2 * |B| ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK4 : 6 * C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  refine ⟨K, hK0, fun E _ _ _ H _ _ _ R M Ψ P _ hbud S hΨ hB => ?_⟩
  obtain ⟨-, h4, hblock⟩ := h E H R M Ψ P hbud S hΨ hB
  have hm0 := hbud.nonneg
  have he := measurable_norm_meanError R P hΨ
  have hi (n : ℕ) := integrable_norm_meanError_pow R P hΨ hB n 4
  have hN (ε : ℝ) (hε : 0 < ε) : ∫⁻ ω, exceedances (fun n ω => ‖meanError R Ψ P n ω‖) ε ω
      ∂(Measure.infinitePi fun _ : ℕ => P) ≤ ENNReal.ofReal (K / ε ^ 2) :=
    (lintegral_exceedances_le he (fun n ω => norm_nonneg _) hi hC h4 hε).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hK2 (by positivity)))
  have hwm (i : ℕ) : Measurable fun ω : ℕ → E => M.weight i (samplePrefix i ω) :=
    (M.measurable_weight i).comp (measurable_samplePrefix i)
  have hbudget (n : ℕ) (ω : ℕ → E) : ∑ i ∈ range n, M.weight i (samplePrefix i ω) ≤ m n := by
    rw [← M.used_samplePrefix]
    exact hbud n _
  refine ⟨hN, fun ε hε N => ?_, ?_, fun n => ?_, fun n => ?_⟩
  · refine (sum_measureReal_exceedance_le (fun n ω => norm_nonneg _) hi hC h4 hε N).trans ?_
    rw [mul_min_of_nonneg _ _ hK0]
    refine min_le_min (le_mul_of_one_le_left (Nat.cast_nonneg N) hK1) ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hK2 (by positivity)
  · filter_upwards [ae_tendsto_zero_of_exceedances he (fun n ω => norm_nonneg _)
      fun ε hε => ((hN ε hε).trans_lt ENNReal.ofReal_lt_top).ne] with ω hω
    exact tendsto_zero_iff_norm_tendsto_zero.2 hω
  · exact integral_sum_weight_mul_le hK0 (fun i ω => M.weight_nonneg i _)
      (fun i ω => M.weight_le_one i _) hwm (fun i ω => norm_nonneg _) he (hm0 n) (hbudget n) hN
  · have hB' (y : E) : ‖Ψ y‖ ≤ |B| := (hB y).trans (le_abs_self B)
    have h0 : lpNorm (meanError R Ψ P 0) 2 (Measure.infinitePi fun _ : ℕ => P) ≤ 2 * |B| := by
      have h1 := lpNorm_mono_real (memLp_const (2 * |B|)) (norm_meanError_le R P hB' 0)
        (μ := Measure.infinitePi fun _ : ℕ => P) (p := 2)
      rwa [lpNorm_const two_ne_zero (IsProbabilityMeasure.ne_zero _), probReal_univ,
        Real.one_rpow, mul_one, Real.norm_of_nonneg (by positivity)] at h1
    refine (lpNorm_two_overlap_le (hm0 n) (fun k => memLp_meanError R P hΨ hB k 2) h0 hblock
      (fun i ω => M.weight_nonneg i _) (fun i ω => M.weight_le_one i _) (hbudget n)).trans ?_
    rw [mul_add, mul_one]
    exact add_le_add hK3 (mul_le_mul_of_nonneg_right hK4 (Real.sqrt_nonneg _))

end CovarianceLoss.Intervention
