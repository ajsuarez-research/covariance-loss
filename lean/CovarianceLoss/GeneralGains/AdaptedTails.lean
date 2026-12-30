import CovarianceLoss.DirectPosterior.SquareMartingale
import CovarianceLoss.FixedKernel.SquareTails
import Probability.Summability















namespace CovarianceLoss.GeneralGains

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.HilbertCoupling CovarianceLoss.SpectralCollapse
open scoped ENNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {Y : ℕ → Ω → ℝ} {V : Ω → ℝ}

 
theorem ae_exists_limit_compensated (hY : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y k))
    (h2 : ∀ k, MemLp (Y k) 2 μ)
    (hs : Summable fun k : ℕ => (∫ ω, Y k ω ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2) :
    ∀ᵐ ω ∂μ, ∃ S : ℝ, Tendsto (fun K => ∑ k ∈ range K,
      ((k : ℝ) + 1)⁻¹ • (Y k ω - (μ[Y k | ℱ k]) ω)) atTop (𝓝 S) := by
  set S : ℕ → Ω → ℝ := fun K ω => ∑ k ∈ range K, ((k : ℝ) + 1)⁻¹ • (Y k ω - (μ[Y k | ℱ k]) ω)
    with hS
  have hstep (k : ℕ) : (fun ω => S (k + 1) ω - S k ω) =
      ((k : ℝ) + 1)⁻¹ • (Y k - μ[Y k | ℱ k]) := by
    funext ω
    simp only [hS, sum_range_succ, add_sub_cancel_left, Pi.smul_apply, Pi.sub_apply]
  have hc (k : ℕ) : MemLp (μ[Y k | ℱ k]) 2 μ := (h2 k).condExp one_le_two
  have hS2 (K : ℕ) : MemLp (S K) 2 μ :=
    memLp_finsetSum _ fun k _ => ((h2 k).sub (hc k)).const_smul ((k : ℝ) + 1)⁻¹
  have hM : Martingale S ℱ μ := by
    refine martingale_of_condExp_sub_eq_zero_nat (fun K => ?_)
      (fun K => (hS2 K).integrable one_le_two) fun k => ?_
    · refine Finset.stronglyMeasurable_fun_sum _ fun k hk => ?_
      have hk' := mem_range.1 hk
      exact (((hY k).mono (ℱ.mono hk')).sub (stronglyMeasurable_condExp.mono
        (ℱ.mono hk'.le))).const_smul ((k : ℝ) + 1)⁻¹
    · have h3 : S (k + 1) - S k = ((k : ℝ) + 1)⁻¹ • (Y k - μ[Y k | ℱ k]) := hstep k
      rw [h3]
      refine (condExp_smul _ _ _).trans ?_
      have h4 := condExp_sub ((h2 k).integrable one_le_two)
        (integrable_condExp (m := ℱ k) (f := Y k)) (ℱ k)
      have h5 := condExp_condExp_of_le (μ := μ) (f := Y k) (le_refl (ℱ k)) (ℱ.le k)
      filter_upwards [h4, h5] with ω h6 h7
      rw [Pi.smul_apply, h6, Pi.sub_apply, h7, sub_self, smul_zero, Pi.zero_apply]
  have hinc (k : ℕ) : ∫ ω, ‖S (k + 1) ω - S k ω‖ ^ 2 ∂μ ≤
      (∫ ω, Y k ω ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2 := by
    have h3 := squared_error (W := fun _ => (0 : ℝ)) (ℱ.le k) (h2 k) EventuallyEq.rfl
      (memLp_const 0) stronglyMeasurable_const.aestronglyMeasurable
    simp only [sub_zero] at h3
    have h4 : 0 ≤ ∫ ω, ‖(μ[Y k | ℱ k]) ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have h5 (ω : Ω) : ‖S (k + 1) ω - S k ω‖ ^ 2 =
        (((k : ℝ) + 1) ^ 2)⁻¹ * ‖Y k ω - (μ[Y k | ℱ k]) ω‖ ^ 2 := by
      rw [congrFun (hstep k) ω, Pi.smul_apply, Pi.sub_apply, norm_smul, mul_pow,
        Real.norm_of_nonneg (by positivity), inv_pow]
    simp only [h5]
    rw [integral_const_mul, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h6 : ∫ ω, ‖Y k ω‖ ^ 2 ∂μ = ∫ ω, Y k ω ^ 2 ∂μ := by simp only [Real.norm_eq_abs, sq_abs]
    linarith
  have hbd (K : ℕ) : ∫ ω, ‖S K ω‖ ^ 2 ∂μ ≤
      ∑ k ∈ range K, (∫ ω, Y k ω ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2 := by
    induction K with
    | zero => simp [hS]
    | succ K ih =>
      have h3 := DirectPosterior.integral_norm_sq_sub hM hS2 K.le_succ
      rw [sum_range_succ]
      linarith [hinc K]
  obtain ⟨T, -, -, -, hT, -⟩ := DirectPosterior.exists_limit_of_bounded_sq hM hS2 fun K =>
    (hbd K).trans (hs.sum_le_tsum _ fun k _ =>
      div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
  exact hT.mono fun ω hω => ⟨T ω, hω⟩

 
theorem ae_tendsto_tail_and_average_succ (hY : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y k))
    (h2 : ∀ k, MemLp (Y k) 2 μ)
    (hs : Summable fun k : ℕ => (∫ ω, Y k ω ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun k => (μ[Y k | ℱ k]) ω) atTop (𝓝 (V ω))) :
    ∀ᵐ ω ∂μ, (Summable fun k : ℕ => Y k ω / ((k : ℝ) + 1) ^ 2) ∧
      Tendsto (fun K : ℕ => (K : ℝ) * ∑' k : ℕ, Y (K + k) ω / (((K + k : ℕ) : ℝ) + 1) ^ 2)
        atTop (𝓝 (V ω)) ∧
      Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * ∑ k ∈ range K, Y k ω) atTop (𝓝 (V ω)) := by
  have hsq : ∀ᵐ ω ∂μ, Summable fun k : ℕ => Y k ω ^ 2 / ((k : ℝ) + 1) ^ 2 := by
    refine Agreement.Probability.ae_summable_of_nonneg
      (fun k => (((hY k).mono (ℱ.le _)).measurable.pow_const 2).div_const _)
      (fun k ω => div_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun k => (h2 k).integrable_sq.div_const _) (hs.congr fun k => ?_)
    rw [integral_div]
  filter_upwards [hV, ae_exists_limit_compensated hY h2 hs, hsq] with ω h1 ⟨S, h3⟩ h4
  set e : ℕ → ℝ := fun k => (μ[Y k | ℱ k]) ω with he
  set c : ℕ → ℝ := fun k => (Y k ω - e k) / ((k : ℝ) + 1) ^ 2 with hc
  have hp := FixedKernel.summable_one_div_succ_sq
  obtain ⟨he1, he2⟩ := tendsto_mul_tsum_weighted (fun k => by positivity) hp
    FixedKernel.tendsto_mul_tsum_one_div_succ_sq h1
  have hYs : Summable fun k : ℕ => Y k ω / ((k : ℝ) + 1) ^ 2 := by
    refine Summable.of_norm_bounded (hp.add h4) fun k => ?_
    have hk : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hk, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hk.le
    nlinarith [sq_nonneg (|Y k ω| - 1), sq_abs (Y k ω), abs_nonneg (Y k ω)]
  have hcs : Summable c := by
    refine (hYs.sub he1).congr fun k => ?_
    rw [hc]
    ring
  have h5 : Tendsto (fun K => ∑ k ∈ range K, ((k : ℝ) + 1) * c k) atTop (𝓝 S) := by
    refine h3.congr fun K => sum_congr rfl fun k _ => ?_
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [hc, he, smul_eq_mul]
    field_simp
  refine ⟨hYs, ?_, ?_⟩
  · have h6 := (tendsto_mul_tsum_tail hcs h5).add he2
    rw [zero_add, one_mul] at h6
    refine h6.congr fun K => ?_
    have hshift {x : ℕ → ℝ} (hx : Summable x) : Summable fun k => x (K + k) :=
      ((summable_nat_add_iff K).2 hx).congr fun k => by rw [add_comm]
    rw [← mul_add, ← (hshift hcs).tsum_add (hshift he1)]
    congr 1
    refine tsum_congr fun k => ?_
    rw [hc]
    ring
  · have h6 := (DirectPosterior.kronecker h3).add h1.cesaro
    rw [zero_add] at h6
    refine h6.congr fun K => ?_
    rw [smul_eq_mul, ← mul_add, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun k _ => by simp only [he, sub_add_cancel]




theorem ae_tendsto_tail_and_average (hY : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Y (n + 1)))
    (h2 : ∀ n, MemLp (Y (n + 1)) 2 μ)
    (hs : Summable fun n : ℕ => (∫ ω, Y n ω ^ 2 ∂μ) / (n : ℝ) ^ 2)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[Y (n + 1) | ℱ n]) ω) atTop (𝓝 (V ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ) * ∑' k, Y (n + k) ω / ((n + k : ℕ) : ℝ) ^ 2) atTop
        (𝓝 (V ω)) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Icc 1 n, Y k ω) atTop (𝓝 (V ω)) := by
  have hs' : Summable fun k : ℕ => (∫ ω, Y (k + 1) ω ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2 :=
    ((summable_nat_add_iff 1).2 hs).congr fun k => by push_cast; rfl
  filter_upwards [ae_tendsto_tail_and_average_succ (Y := fun k => Y (k + 1)) hY h2 hs' hV]
    with ω ⟨h1, h3, h4⟩
  constructor
  · rw [← tendsto_add_atTop_iff_nat 1]
    have h5 : Tendsto (fun K : ℕ => ∑' k : ℕ, Y (K + k + 1) ω / (((K + k : ℕ) : ℝ) + 1) ^ 2) atTop
        (𝓝 0) := by
      refine (tendsto_sum_nat_add fun k : ℕ => Y (k + 1) ω / ((k : ℝ) + 1) ^ 2).congr fun K => ?_
      exact tsum_congr fun k => by rw [add_comm k K]
    have h6 := h3.add h5
    rw [add_zero] at h6
    refine h6.congr fun K => ?_
    have h7 : ∑' k, Y (K + 1 + k) ω / ((K + 1 + k : ℕ) : ℝ) ^ 2 =
        ∑' k : ℕ, Y (K + k + 1) ω / (((K + k : ℕ) : ℝ) + 1) ^ 2 := tsum_congr fun k => by
      rw [Nat.add_right_comm, Nat.cast_succ]
    rw [h7, Nat.cast_succ, add_mul, one_mul]
  · refine h4.congr fun n => ?_
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => Y k ω) 0 n 1]
    rfl

end CovarianceLoss.GeneralGains
