import CovarianceLoss.SpectralCollapse.RealizedVariation
import CovarianceLoss.SpectralCollapse.StepAsymptotics












namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.SpectralCollapse CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {Y : ℕ → Ω → ℝ} {C : ℝ}

theorem summable_one_div_succ_sq : Summable fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
  refine ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).congr
    fun k => ?_
  push_cast
  rfl

 
theorem tendsto_mul_tsum_one_div_succ_sq :
    Tendsto (fun K : ℕ => (K : ℝ) * ∑' k : ℕ, (1 : ℝ) / (((K + k : ℕ) : ℝ) + 1) ^ 2) atTop
      (𝓝 1) := by
  refine (tendsto_mul_tsum_inv_sq (a := 0) le_rfl).congr fun K => ?_
  congr 1
  refine tsum_congr fun k => ?_
  push_cast
  ring

omit [IsProbabilityMeasure μ] in
theorem ae_abs_condExp_le (hb : ∀ k ω, |Y k ω| ≤ C) :
    ∀ᵐ ω ∂μ, ∀ k, |(μ[Y k | ℱ k]) ω| ≤ C :=
  ae_all_iff.2 fun k => ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all μ (hb k))

 
theorem ae_exists_limit_sum_div (hY : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y k))
    (hb : ∀ k ω, |Y k ω| ≤ C) :
    ∀ᵐ ω ∂μ, ∃ S : ℝ, Tendsto (fun K => ∑ k ∈ range K,
      (Y k ω - (μ[Y k | ℱ k]) ω) / ((k : ℝ) + 1)) atTop (𝓝 S) := by
  set S : ℕ → Ω → ℝ := fun K ω => ∑ k ∈ range K, (Y k ω - (μ[Y k | ℱ k]) ω) / ((k : ℝ) + 1)
    with hS
  have hstep (k : ℕ) (ω : Ω) : S (k + 1) ω - S k ω =
      (Y k ω - (μ[Y k | ℱ k]) ω) / ((k : ℝ) + 1) := by
    simp only [hS, sum_range_succ, add_sub_cancel_left]
  have hYi (k : ℕ) : Integrable (Y k) μ :=
    Integrable.of_bound ((hY k).mono (ℱ.le _)).aestronglyMeasurable C (ae_of_all _ (hb k))
  have hbm : BoundedMartingale μ ℱ S fun k => 2 * C / ((k : ℝ) + 1) := by
    refine ⟨ae_of_all _ fun ω => by simp [hS], fun K => ?_, fun k => ?_, fun k => ?_⟩
    · refine Finset.stronglyMeasurable_fun_sum _ fun k hk => ?_
      have h0 : StronglyMeasurable[ℱ (k + 1)] (μ[Y k | ℱ k]) :=
        stronglyMeasurable_condExp.mono (ℱ.mono k.le_succ)
      have h1 := (((hY k).sub h0).const_mul ((k : ℝ) + 1)⁻¹).mono
        (ℱ.mono (Nat.succ_le_of_lt (mem_range.1 hk)))
      have h2 : (fun ω => (Y k ω - (μ[Y k | ℱ k]) ω) / ((k : ℝ) + 1)) = fun ω =>
          ((k : ℝ) + 1)⁻¹ * (Y k - μ[Y k | ℱ k]) ω :=
        funext fun ω => by rw [Pi.sub_apply, div_eq_inv_mul]
      rw [h2]
      exact h1
    · filter_upwards [ae_abs_condExp_le (μ := μ) (ℱ := ℱ) hb] with ω hω
      have hk : (0 : ℝ) < k + 1 := by positivity
      rw [hstep, Real.norm_eq_abs, abs_div, abs_of_pos hk]
      refine div_le_div_of_nonneg_right ?_ hk.le
      exact (abs_sub _ _).trans (by linarith [hb k ω, hω k])
    · have h1 : (fun ω => S (k + 1) ω - S k ω) =
          ((k : ℝ) + 1)⁻¹ • (Y k - μ[Y k | ℱ k]) := by
        funext ω
        rw [hstep, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
      rw [h1]
      refine (condExp_smul _ _ _).trans ?_
      have h2 := condExp_sub (hYi k) (integrable_condExp (m := ℱ k) (f := Y k)) (ℱ k)
      have h3 := condExp_condExp_of_le (μ := μ) (f := Y k) (le_refl (ℱ k)) (ℱ.le k)
      filter_upwards [h2, h3] with ω h4 h5
      rw [Pi.smul_apply, h4, Pi.sub_apply, h5, sub_self, smul_zero, Pi.zero_apply]
  have hM : Martingale S ℱ μ :=
    martingale_of_condExp_sub_eq_zero_nat hbm.adapted
      (fun K => (hbm.memLp K 2).integrable one_le_two) hbm.centred
  have hsum : Summable fun k : ℕ => (2 * C / ((k : ℝ) + 1)) ^ 2 := by
    refine (summable_one_div_succ_sq.mul_left ((2 * C) ^ 2)).congr fun k => ?_
    rw [div_pow, mul_one_div]
  obtain ⟨T, -, -, hT, -⟩ := exists_limit_of_integral_norm_sq_le hM (fun K => hbm.memLp K 2)
    (C := ∑' k : ℕ, (2 * C / ((k : ℝ) + 1)) ^ 2) fun K =>
      (hbm.second_moment_le K).trans (hsum.sum_le_tsum _ fun _ _ => sq_nonneg _)
  filter_upwards [hT] with ω hω
  exact ⟨T ω, hω⟩



theorem ae_tendsto_mul_tsum_div_sq (hY : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y k))
    (hb : ∀ k ω, |Y k ω| ≤ C) {V : Ω → ℝ}
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun k => (μ[Y k | ℱ k]) ω) atTop (𝓝 (V ω))) :
    ∀ᵐ ω ∂μ, (Summable fun k : ℕ => Y k ω / ((k : ℝ) + 1) ^ 2) ∧
      Tendsto (fun K : ℕ => (K : ℝ) * ∑' k : ℕ, Y (K + k) ω / (((K + k : ℕ) : ℝ) + 1) ^ 2)
        atTop (𝓝 (V ω)) := by
  filter_upwards [hV, ae_exists_limit_sum_div (μ := μ) hY hb,
    ae_abs_condExp_le (μ := μ) (ℱ := ℱ) hb] with ω h1 ⟨S, h2⟩ h3
  set e : ℕ → ℝ := fun k => (μ[Y k | ℱ k]) ω with he
  set c : ℕ → ℝ := fun k => (Y k ω - e k) / ((k : ℝ) + 1) ^ 2 with hc
  have hcs : Summable c := by
    refine Summable.of_norm_bounded (summable_one_div_succ_sq.mul_left (2 * C)) fun k => ?_
    have hk : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    rw [hc, Real.norm_eq_abs, abs_div, abs_of_pos hk, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hk.le
    exact (abs_sub _ _).trans (by linarith [hb k ω, h3 k])
  have h4 : Tendsto (fun K => ∑ k ∈ range K, ((k : ℝ) + 1) * c k) atTop (𝓝 S) := by
    refine h2.congr fun K => sum_congr rfl fun k _ => ?_
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [hc, he]
    field_simp
  have h5 := tendsto_mul_tsum_tail hcs h4
  obtain ⟨hs, h6⟩ := tendsto_mul_tsum_weighted (fun k => by positivity) summable_one_div_succ_sq
    tendsto_mul_tsum_one_div_succ_sq h1
  have hsplit (k : ℕ) : Y k ω / ((k : ℝ) + 1) ^ 2 = c k + 1 / ((k : ℝ) + 1) ^ 2 * e k := by
    rw [hc]
    ring
  refine ⟨(hcs.add hs).congr fun k => (hsplit k).symm, ?_⟩
  have h7 := h5.add h6
  rw [zero_add, one_mul] at h7
  refine h7.congr fun K => ?_
  rw [← mul_add, ← Summable.tsum_add]
  · congr 1
    exact tsum_congr fun k => (hsplit (K + k)).symm
  · exact ((summable_nat_add_iff K).2 hcs).congr fun k => by rw [add_comm k K]
  · exact ((summable_nat_add_iff K).2 hs).congr fun k => by rw [add_comm k K]

end CovarianceLoss.FixedKernel
