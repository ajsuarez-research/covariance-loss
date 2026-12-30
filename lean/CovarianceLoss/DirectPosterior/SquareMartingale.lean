import CovarianceLoss.GaussianInterval.HarmonicPath
import CovarianceLoss.MeanSquareLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics











namespace CovarianceLoss.DirectPosterior

open MeasureTheory ProbabilityTheory Filter Topology Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

 
theorem kronecker {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {z : ℕ → G} {s : G}
    (h : Tendsto (fun n => ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ • z i) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, z i) atTop (𝓝 0) := by
  set T : ℕ → G := fun n => ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ • z i with hT
  have h1 (n : ℕ) : ∑ i ∈ range n, z i = (n : ℝ) • T n - ∑ i ∈ range n, T i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : T (n + 1) = T n + ((n : ℝ) + 1)⁻¹ • z n := sum_range_succ _ _
      have h3 : ((n : ℝ) + 1) • (((n : ℝ) + 1)⁻¹ • z n) = z n :=
        smul_inv_smul₀ (by positivity) _
      rw [sum_range_succ, ih, sum_range_succ (f := T), h2, Nat.cast_succ, smul_add, h3, add_smul,
        one_smul]
      abel
  have h4 := h.sub h.cesaro_smul
  rw [sub_self] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [h1, smul_sub, inv_smul_smul₀ hn']

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℕ m₀}
  {M : ℕ → Ω → H}

 
theorem integral_norm_sq_sub (hM : Martingale M ℱ μ) (h2 : ∀ k, MemLp (M k) 2 μ) {i j : ℕ}
    (hij : i ≤ j) :
    ∫ ω, ‖M j ω - M i ω‖ ^ 2 ∂μ = ∫ ω, ‖M j ω‖ ^ 2 ∂μ - ∫ ω, ‖M i ω‖ ^ 2 ∂μ := by
  have h1 : ∫ ω, ⟪M i ω, M j ω - M i ω⟫ ∂μ = 0 :=
    residual_orthogonal (ℱ.le i) (h2 j) (hM.condExp_ae_eq hij).symm (h2 i)
      (hM.stronglyAdapted i).aestronglyMeasurable
  have h4 (ω : Ω) : ‖M j ω - M i ω‖ ^ 2 =
      ‖M j ω‖ ^ 2 - ‖M i ω‖ ^ 2 - 2 * ⟪M i ω, M j ω - M i ω⟫ := by
    rw [inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  have h5 : Integrable (fun ω => ‖M j ω‖ ^ 2) μ := (h2 j).integrable_norm_pow two_ne_zero
  have h6 : Integrable (fun ω => ‖M i ω‖ ^ 2) μ := (h2 i).integrable_norm_pow two_ne_zero
  have h7 : Integrable (fun ω => 2 * ⟪M i ω, M j ω - M i ω⟫) μ :=
    (integrable_inner_of_memLp (h2 i) ((h2 j).sub (h2 i))).const_mul 2
  have h8 : Integrable (fun ω => ‖M j ω‖ ^ 2 - ‖M i ω‖ ^ 2) μ := h5.sub h6
  simp only [h4]
  rw [integral_sub h8 h7, integral_sub h5 h6, integral_const_mul, h1, mul_zero, sub_zero]



theorem exists_limit_of_bounded_sq [TopologicalSpace.SeparableSpace H] (hM : Martingale M ℱ μ)
    (h2 : ∀ k, MemLp (M k) 2 μ) {C : ℝ} (hC : ∀ k, ∫ ω, ‖M k ω‖ ^ 2 ∂μ ≤ C) :
    ∃ Θ : Ω → H, StronglyMeasurable[⨆ k, ℱ k] Θ ∧ MemLp Θ 2 μ ∧ (∀ k, M k =ᵐ[μ] μ[Θ | ℱ k]) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k => M k ω) atTop (𝓝 (Θ ω))) ∧
      Tendsto (fun k => ∫ ω, ‖M k ω - Θ ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  set A : ℕ → ℝ := fun k => ∫ ω, ‖M k ω‖ ^ 2 ∂μ with hA
  have hmono : Monotone A := fun i j hij => by
    have h3 := integral_norm_sq_sub hM h2 hij
    have h4 : 0 ≤ ∫ ω, ‖M j ω - M i ω‖ ^ 2 ∂μ := integral_nonneg fun _ => by positivity
    linarith
  have hlim : Tendsto A atTop (𝓝 (⨆ k, A k)) :=
    tendsto_atTop_ciSup hmono ⟨C, by rintro _ ⟨k, rfl⟩; exact hC k⟩
  set u : ℕ → Lp H 2 μ := fun k => (h2 k).toLp (M k) with hu
  have hdist {i j : ℕ} (hij : i ≤ j) : dist (u j) (u i) ^ 2 = A j - A i := by
    rw [dist_eq_norm, hu, ← MemLp.toLp_sub, Lp.norm_toLp, ← integral_sq_eq ((h2 j).sub (h2 i))]
    exact integral_norm_sq_sub hM h2 hij
  have hcau : CauchySeq u := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds
      (sub_lt_self (⨆ k, A k) (by positivity : 0 < ε ^ 2)))).exists
    refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    rw [hdist hn]
    have h5 : A n ≤ ⨆ k, A k := le_ciSup ⟨C, by rintro _ ⟨k, rfl⟩; exact hC k⟩ n
    linarith
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hcau
  have hT2 : MemLp (T : Ω → H) 2 μ := Lp.memLp T
  have hL : Tendsto (fun j => eLpNorm (M j - (T : Ω → H)) 2 μ) atTop (𝓝 0) := by
    have h6 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u T).1 hT
    refine h6.congr fun j => eLpNorm_congr_ae ?_
    filter_upwards [(h2 j).coeFn_toLp] with ω hω
    rw [Pi.sub_apply, Pi.sub_apply, hu, hω]
  have hcl (k : ℕ) : M k =ᵐ[μ] μ[(T : Ω → H) | ℱ k] := by
    have h7 (j : ℕ) (hj : k ≤ j) : eLpNorm (M k - μ[(T : Ω → H) | ℱ k]) 2 μ ≤
        eLpNorm (M j - (T : Ω → H)) 2 μ := by
      have h8 := condExp_sub ((h2 j).integrable one_le_two) (hT2.integrable one_le_two) (ℱ k)
      refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
        (eLpNorm_condExp_le_eLpNorm (m := ℱ k) (M j - (T : Ω → H)) one_le_two)
      filter_upwards [h8, hM.condExp_ae_eq hj] with ω h9 h10
      rw [h9, Pi.sub_apply, Pi.sub_apply, h10]
    have h11 : eLpNorm (M k - μ[(T : Ω → H) | ℱ k]) 2 μ = 0 :=
      le_antisymm (ge_of_tendsto hL (eventually_atTop.2 ⟨k, h7⟩)) zero_le
    have h12 := (eLpNorm_eq_zero_iff two_ne_zero).1 h11
    filter_upwards [h12] with ω hω
    exact sub_eq_zero.1 hω
  have htop : ⨆ k, ℱ k ≤ m₀ := iSup_le ℱ.le
  refine ⟨μ[(T : Ω → H) | ⨆ k, ℱ k], stronglyMeasurable_condExp, hT2.condExp one_le_two,
    fun k => (hcl k).trans (condExp_condExp_of_le (le_iSup (fun j => ℱ j) k) htop).symm, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hcl, tendsto_ae_condExp (μ := μ) ℱ (T : Ω → H)] with ω h13 h14
    exact h14.congr fun k => (h13 k).symm
  · have h15 := tendsto_Lp_condExp ℱ one_le_two ENNReal.ofNat_ne_top hT2
    have h16 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h15).pow 2
    simp only [Function.comp_def, ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h16
    refine h16.congr fun k => ?_
    have h17 : M k - μ[(T : Ω → H) | ⨆ j, ℱ j] =ᵐ[μ]
        μ[(T : Ω → H) | ℱ k] - μ[(T : Ω → H) | ⨆ j, ℱ j] := (hcl k).sub EventuallyEq.rfl
    rw [← eLpNorm_congr_ae h17, ← integral_sq_eq ((h2 k).sub (hT2.condExp one_le_two))]
    rfl



theorem ae_average_of_series [TopologicalSpace.SeparableSpace H] {S : ℕ → Ω → H} {B : ℝ}
    (h : BoundedMartingale μ ℱ S fun _ => B) :
    (∀ᵐ ω ∂μ, ∃ s : H, Tendsto (fun n => ∑ i ∈ range n,
      ((i : ℝ) + 1)⁻¹ • (S (i + 1) ω - S i ω)) atTop (𝓝 s)) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • S n ω) atTop (𝓝 0) := by
  set W : ℕ → Ω → H := fun n ω => ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ • (S (i + 1) ω - S i ω) with hW
  have hstep (n : ℕ) (ω : Ω) : W (n + 1) ω - W n ω = ((n : ℝ) + 1)⁻¹ • (S (n + 1) ω - S n ω) := by
    simp only [hW, sum_range_succ, add_sub_cancel_left]
  have hW' : BoundedMartingale μ ℱ W fun n => ((n : ℝ) + 1)⁻¹ * B := by
    constructor
    · exact ae_of_all _ fun ω => by simp [hW]
    · intro n
      refine Finset.stronglyMeasurable_fun_sum _ fun i hi => StronglyMeasurable.const_smul ?_ _
      have hi' := mem_range.1 hi
      exact ((h.adapted (i + 1)).mono (ℱ.mono hi')).sub ((h.adapted i).mono (ℱ.mono hi'.le))
    · intro n
      filter_upwards [h.bound n] with ω hω
      rw [hstep, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hω (by positivity)
    · intro n
      simp only [hstep]
      refine (condExp_smul ((n : ℝ) + 1)⁻¹ (fun ω => S (n + 1) ω - S n ω) (ℱ n)).trans ?_
      filter_upwards [h.centred n] with ω hω
      rw [Pi.smul_apply, hω, Pi.zero_apply, smul_zero]
  have hs : Summable fun n : ℕ => (((n : ℝ) + 1)⁻¹ * B) ^ 2 := by
    have h1 := ((summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))).mul_right (B ^ 2)
    refine h1.congr fun n => ?_
    push_cast
    rw [mul_pow, inv_pow, one_div]
  obtain ⟨Θ, _, _, _, hΘ, _⟩ := exists_limit_of_bounded_sq hW'.martingale (fun k => hW'.memLp k 2)
    fun k => (hW'.second_moment_le k).trans (hs.sum_le_tsum _ fun _ _ => by positivity)
  refine ⟨hΘ.mono fun ω hω => ⟨Θ ω, hω⟩, ?_⟩
  filter_upwards [hΘ, h.start] with ω hω h0
  refine (kronecker hω).congr fun n => ?_
  rw [sum_range_sub (fun i => S i ω), h0, sub_zero]

end CovarianceLoss.DirectPosterior
