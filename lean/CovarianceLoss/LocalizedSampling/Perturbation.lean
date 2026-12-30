import CovarianceLoss.LocalizedSampling.ProductExpansion
import CovarianceLoss.LocalizedSampling.SecondMoment
import CovarianceLoss.LocalizedSampling.WeightedAverage


















namespace CovarianceLoss.LocalizedSampling

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace

namespace Scheme

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {H : Type*}
  [NormedAddCommGroup H]

section Terms

variable [NormedSpace ℝ H] {a : ℝ} (S : Scheme μ ℱ H a) (A : H →L[ℝ] H) (N n : ℕ)

 
noncomputable def martingaleSum (ω : Ω) : H :=
  ∑ k ∈ Ico N n, stepProd A a (k + 1) n ((a + k + 1)⁻¹ • S.noise k ω)

 
noncomputable def perturbation (ω : Ω) : H :=
  ∑ k ∈ Ico N n, stepProd A a (k + 1) n ((a + k + 1)⁻¹ • (A - S.drift k ω) (S.state k ω))

variable {N n} in
 
theorem state_eq (hNn : N ≤ n) (ω : Ω) :
    S.state n ω = stepProd A a N n (S.state N ω) + S.martingaleSum A N n ω +
      S.perturbation A N n ω := by
  have h := eq_stepProd_add_sum A a (θ := fun k => S.state k ω)
    (w := fun k => (a + k + 1)⁻¹ • S.noise k ω + (a + k + 1)⁻¹ • (A - S.drift k ω) (S.state k ω))
    hNn fun i _ _ => by
      have e1 : (1 - (a + i + 1)⁻¹ • S.drift i ω) (S.state i ω) =
          S.state i ω - (a + i + 1)⁻¹ • S.drift i ω (S.state i ω) := rfl
      have e2 : (1 - (a + i + 1)⁻¹ • A) (S.state i ω) =
          S.state i ω - (a + i + 1)⁻¹ • A (S.state i ω) := rfl
      have e3 : (A - S.drift i ω) (S.state i ω) = A (S.state i ω) - S.drift i ω (S.state i ω) := rfl
      rw [S.step, e1, e2, e3, smul_sub]
      abel
  beta_reduce at h
  rw [h, martingaleSum, perturbation, add_assoc, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun k _ => map_add _ _ _

theorem stronglyMeasurable_gap (k : ℕ) :
    StronglyMeasurable[ℱ k] fun ω => (A - S.drift k ω) (S.state k ω) := by
  have h3 : StronglyMeasurable[ℱ k] fun ω => A - S.drift k ω :=
    stronglyMeasurable_const.sub (S.adapted_drift k)
  have h4 : Continuous fun p : (H →L[ℝ] H) × H => p.1 p.2 := isBoundedBilinearMap_apply.continuous
  exact h4.comp_stronglyMeasurable (h3.prodMk (S.stronglyMeasurable_state k))

 
noncomputable def driftGap (k : ℕ) : ℝ := √(∫ ω, ‖A - S.drift k ω‖ ^ 2 ∂μ)

theorem norm_sub_drift_le (k : ℕ) (ω : Ω) : ‖A - S.drift k ω‖ ≤ ‖A‖ + S.driftBound :=
  (norm_sub_le _ _).trans (add_le_add le_rfl (S.norm_drift_le k ω))

variable {A} in
 
theorem tendsto_driftGap [IsProbabilityMeasure μ]
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop (𝓝 A)) :
    Tendsto (S.driftGap A) atTop (𝓝 0) := by
  have h : Tendsto (fun k => ∫ ω, ‖A - S.drift k ω‖ ^ 2 ∂μ) atTop (𝓝 (∫ _ω, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (‖A‖ + S.driftBound) ^ 2)
      (fun k => ?_) (integrable_const _) (fun k => .of_forall fun ω => ?_) ?_
    · exact ((stronglyMeasurable_const.sub ((S.adapted_drift k).mono (ℱ.le k))).norm.pow
        2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (S.norm_sub_drift_le A k ω) 2
    · filter_upwards [hlim] with ω hω
      have h1 := ((tendsto_const_nhds (x := A)).sub hω).norm.pow 2
      rwa [sub_self, norm_zero, zero_pow two_ne_zero] at h1
  rw [integral_zero] at h
  have h2 := h.sqrt
  rwa [Real.sqrt_zero] at h2

end Terms

section Moments

variable [InnerProductSpace ℝ H] [IsProbabilityMeasure μ] {a : ℝ} (S : Scheme μ ℱ H a)
  (A : H →L[ℝ] H) {N : ℕ}

theorem memLp_gap (k : ℕ) (p : ENNReal) :
    MemLp (fun ω => (A - S.drift k ω) (S.state k ω)) p μ := by
  refine MemLp.of_bound ((S.stronglyMeasurable_gap A k).mono (ℱ.le k)).aestronglyMeasurable
    ((‖A‖ + S.driftBound) * S.stateBound k) (.of_forall fun ω => ?_)
  exact ((A - S.drift k ω).le_opNorm _).trans (mul_le_mul (S.norm_sub_drift_le A k ω)
    (S.norm_state_le k ω) (norm_nonneg _) ((norm_nonneg _).trans (S.norm_sub_drift_le A k ω)))

 
theorem integral_norm_gap_le (k : ℕ) :
    ∫ ω, ‖(A - S.drift k ω) (S.state k ω)‖ ∂μ ≤
      S.driftGap A k * √(∫ ω, ‖S.state k ω‖ ^ 2 ∂μ) := by
  have hD : StronglyMeasurable fun ω => A - S.drift k ω :=
    stronglyMeasurable_const.sub ((S.adapted_drift k).mono (ℱ.le k))
  have h1 : MemLp (fun ω => ‖A - S.drift k ω‖) 2 μ :=
    MemLp.of_bound hD.norm.aestronglyMeasurable (‖A‖ + S.driftBound) (.of_forall fun ω => by
      rw [norm_norm]
      exact S.norm_sub_drift_le A k ω)
  have h2 : MemLp (fun ω => ‖S.state k ω‖) 2 μ := (S.memLp_state k 2).norm
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (by simpa using h1) (by simpa using h2)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, norm_norm] at h
  refine le_trans ?_ h
  refine integral_mono ((S.memLp_gap A k 1).integrable le_rfl).norm (h1.integrable_mul h2)
    fun ω => ?_
  exact (A - S.drift k ω).le_opNorm _

theorem integrable_perturbation (n : ℕ) : Integrable (S.perturbation A N n) μ := by
  unfold perturbation
  refine integrable_finsetSum _ fun k _ => ?_
  exact ContinuousLinearMap.integrable_comp _
    (((S.memLp_gap A k 1).integrable le_rfl).smul (a + k + 1)⁻¹)

 
theorem integral_norm_perturbation_le (ha : 0 ≤ a) {ρ M : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹)
    (hM : ∀ k : ℕ, 1 ≤ k → ∫ ω, ‖S.state k ω‖ ^ 2 ∂μ ≤ M / k) (n : ℕ) :
    ∫ ω, ‖S.perturbation A N n ω‖ ∂μ ≤
      (a + 2) ^ ρ * √M *
        ((n : ℝ) ^ (-ρ) * ∑ k ∈ Ico N n, (k : ℝ) ^ (ρ - 3 / 2) * S.driftGap A k) := by
  have h1 : ‖(1 : H →L[ℝ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hi (k : ℕ) : Integrable (fun ω => (A - S.drift k ω) (S.state k ω)) μ :=
    (S.memLp_gap A k 1).integrable le_rfl
  have hterm (k : ℕ) (hk : k ∈ Ico N n) (ω : Ω) :
      ‖stepProd A a (k + 1) n ((a + k + 1)⁻¹ • (A - S.drift k ω) (S.state k ω))‖ ≤
        ((a + 2) ^ ρ * (n : ℝ) ^ (-ρ) * (k : ℝ) ^ (ρ - 1)) *
          ‖(A - S.drift k ω) (S.state k ω)‖ := by
    obtain ⟨hk1, hk2⟩ := mem_Ico.1 hk
    have hs : 0 < a + k + 1 := by positivity
    calc ‖stepProd A a (k + 1) n ((a + k + 1)⁻¹ • (A - S.drift k ω) (S.state k ω))‖
        ≤ ‖stepProd A a (k + 1) n‖ * ((a + k + 1)⁻¹ * ‖(A - S.drift k ω) (S.state k ω)‖) := by
          refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
      _ = ((a + k + 1)⁻¹ * ‖stepProd A a (k + 1) n‖) * ‖(A - S.drift k ω) (S.state k ω)‖ := by ring
      _ ≤ ((a + 2) ^ ρ * ((n : ℝ) ^ (-ρ) * (k : ℝ) ^ (ρ - 1))) *
            ‖(A - S.drift k ω) (S.state k ω)‖ :=
          mul_le_mul_of_nonneg_right (inv_mul_norm_stepProd_le h1 ha hρ hρ1 hN hc hk1 hk2)
            (norm_nonneg _)
      _ = _ := by ring
  have hbound (k : ℕ) (hk : k ∈ Ico N n) :
      ∫ ω, ‖(A - S.drift k ω) (S.state k ω)‖ ∂μ ≤
        √M * ((k : ℝ) ^ (-(1 / 2) : ℝ) * S.driftGap A k) := by
    have hk1 : 1 ≤ k := hN.trans (mem_Ico.1 hk).1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    refine (S.integral_norm_gap_le A k).trans ?_
    have h5 : √(∫ ω, ‖S.state k ω‖ ^ 2 ∂μ) ≤ √M * (k : ℝ) ^ (-(1 / 2) : ℝ) := by
      refine (Real.sqrt_le_sqrt (hM k hk1)).trans (le_of_eq ?_)
      rw [Real.sqrt_div' _ hk0.le, Real.rpow_neg hk0.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    calc S.driftGap A k * √(∫ ω, ‖S.state k ω‖ ^ 2 ∂μ)
        ≤ S.driftGap A k * (√M * (k : ℝ) ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)
      _ = _ := by ring
  calc ∫ ω, ‖S.perturbation A N n ω‖ ∂μ
      ≤ ∫ ω, ∑ k ∈ Ico N n, ((a + 2) ^ ρ * (n : ℝ) ^ (-ρ) * (k : ℝ) ^ (ρ - 1)) *
          ‖(A - S.drift k ω) (S.state k ω)‖ ∂μ := by
        refine integral_mono (S.integrable_perturbation A n).norm
          (integrable_finsetSum _ fun k _ => (hi k).norm.const_mul _) fun ω => ?_
        exact (norm_sum_le _ _).trans (sum_le_sum fun k hk => hterm k hk ω)
    _ = ∑ k ∈ Ico N n, ((a + 2) ^ ρ * (n : ℝ) ^ (-ρ) * (k : ℝ) ^ (ρ - 1)) *
          ∫ ω, ‖(A - S.drift k ω) (S.state k ω)‖ ∂μ := by
        rw [integral_finsetSum _ fun k _ => (hi k).norm.const_mul _]
        exact sum_congr rfl fun k _ => integral_const_mul _ _
    _ ≤ ∑ k ∈ Ico N n, ((a + 2) ^ ρ * (n : ℝ) ^ (-ρ) * (k : ℝ) ^ (ρ - 1)) *
          (√M * ((k : ℝ) ^ (-(1 / 2) : ℝ) * S.driftGap A k)) :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hbound k hk) (by positivity)
    _ = _ := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hN.trans (mem_Ico.1 hk).1
        have h6 : (k : ℝ) ^ (ρ - 3 / 2) = (k : ℝ) ^ (ρ - 1) * (k : ℝ) ^ (-(1 / 2) : ℝ) := by
          rw [← Real.rpow_add hk0]
          congr 1
          ring
        rw [h6]
        ring

 
theorem tendsto_integral_remainder [CompleteSpace H] (ha : 0 ≤ a) {ρ : ℝ} (hρ : 1 / 2 < ρ)
    (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹)
    (hS : ∀ k ≥ N, ∀ ω, ‖1 - (a + k + 1)⁻¹ • S.drift k ω‖ ≤ 1 - ρ * (a + k + 1)⁻¹)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => ∫ ω, ‖√n • S.state n ω - √n • S.martingaleSum A N n ω‖ ∂μ) atTop
      (𝓝 0) := by
  have hρ0 : 0 ≤ ρ := by linarith
  obtain ⟨M, hM0, hM⟩ := S.exists_second_moment_le ha hρ hS
  have h1 : ‖(1 : H →L[ℝ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have ht := tendsto_weighted_average (s := ρ - 1 / 2) (by linarith) (by linarith) hN
    (S.tendsto_driftGap hlim)
  have ht0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(ρ - 1 / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hup : Tendsto (fun n : ℕ =>
      ((a + 2) ^ ρ * (N : ℝ) ^ ρ * S.stateBound N) * (n : ℝ) ^ (-(ρ - 1 / 2)) +
        ((a + 2) ^ ρ * √M) * ((n : ℝ) ^ (-(ρ - 1 / 2)) *
          ∑ k ∈ Ico N n, (k : ℝ) ^ (ρ - 1 / 2 - 1) * S.driftGap A k)) atTop (𝓝 0) := by
    have h := (ht0.const_mul ((a + 2) ^ ρ * (N : ℝ) ^ ρ * S.stateBound N)).add
      (ht.const_mul ((a + 2) ^ ρ * √M))
    rwa [mul_zero, mul_zero, add_zero] at h
  refine squeeze_zero' (.of_forall fun n => integral_nonneg fun ω => norm_nonneg _) ?_ hup
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn1 : 1 ≤ n := hN.trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqrt : √(n : ℝ) * (n : ℝ) ^ (-ρ) = (n : ℝ) ^ (-(ρ - 1 / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
    congr 1
    ring
  have hinit (ω : Ω) : ‖stepProd A a N n (S.state N ω)‖ ≤
      (a + 2) ^ ρ * (N : ℝ) ^ ρ * S.stateBound N * (n : ℝ) ^ (-ρ) := by
    have hB : 0 ≤ S.stateBound N := (norm_nonneg _).trans (S.norm_state_le N ω)
    calc ‖stepProd A a N n (S.state N ω)‖ ≤ ‖stepProd A a N n‖ * ‖S.state N ω‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((a + 2) ^ ρ * ((N : ℝ) / n) ^ ρ) * S.stateBound N :=
          mul_le_mul (norm_stepProd_le h1 ha hρ0 hc hN le_rfl hn) (S.norm_state_le N ω)
            (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [Real.div_rpow N.cast_nonneg hn0.le, Real.rpow_neg hn0.le]
          ring
  have hpt (ω : Ω) : ‖√n • S.state n ω - √n • S.martingaleSum A N n ω‖ ≤
      √n * ((a + 2) ^ ρ * (N : ℝ) ^ ρ * S.stateBound N * (n : ℝ) ^ (-ρ)) +
        √n * ‖S.perturbation A N n ω‖ := by
    have e : √n • S.state n ω - √n • S.martingaleSum A N n ω =
        √n • stepProd A a N n (S.state N ω) + √n • S.perturbation A N n ω := by
      rw [S.state_eq A hn ω, smul_add, smul_add]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hinit ω) (Real.sqrt_nonneg _)
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hip : Integrable (fun ω => √n * ‖S.perturbation A N n ω‖) μ :=
    (S.integrable_perturbation A n).norm.const_mul _
  calc ∫ ω, ‖√n • S.state n ω - √n • S.martingaleSum A N n ω‖ ∂μ
      ≤ ∫ ω, (√n * ((a + 2) ^ ρ * (N : ℝ) ^ ρ * S.stateBound N * (n : ℝ) ^ (-ρ)) +
          √n * ‖S.perturbation A N n ω‖) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun ω => norm_nonneg _)
          ((integrable_const _).add hip) (.of_forall hpt)
    _ = √n * ((a + 2) ^ ρ * (N : ℝ) ^ ρ * S.stateBound N * (n : ℝ) ^ (-ρ)) +
          √n * ∫ ω, ‖S.perturbation A N n ω‖ ∂μ := by
        rw [integral_add (integrable_const _) hip, integral_const, probReal_univ, one_smul,
          integral_const_mul]
    _ ≤ √n * ((a + 2) ^ ρ * (N : ℝ) ^ ρ * S.stateBound N * (n : ℝ) ^ (-ρ)) +
          √n * ((a + 2) ^ ρ * √M *
            ((n : ℝ) ^ (-ρ) * ∑ k ∈ Ico N n, (k : ℝ) ^ (ρ - 3 / 2) * S.driftGap A k)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (S.integral_norm_perturbation_le A ha hρ0 hρ1 hN hc hM n) (Real.sqrt_nonneg _))
    _ = _ := by
        have e2 : ρ - 1 / 2 - 1 = ρ - 3 / 2 := by ring
        rw [← hsqrt, e2]
        ring

end Moments

end Scheme

end CovarianceLoss.LocalizedSampling
