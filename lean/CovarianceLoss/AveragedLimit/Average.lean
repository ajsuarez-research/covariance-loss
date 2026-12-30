import CovarianceLoss.AveragedLimit.LinearRecursion
import CovarianceLoss.GaussianInterval.PrefixMartingale


















namespace CovarianceLoss.AveragedLimit

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.FabianLimit
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
noncomputable def average (x : ℕ → Ω → H) (n : ℕ) (ω : Ω) : H :=
  (n : ℝ)⁻¹ • ∑ k ∈ range n, x k ω

theorem sqrt_smul_average (x : ℕ → Ω → H) (n : ℕ) (ω : Ω) :
    √(n : ℝ) • average x n ω = (√(n : ℝ))⁻¹ • ∑ k ∈ range n, x k ω := by
  rw [average, smul_smul]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 := Real.sqrt_pos.2 h1
    rw [eq_comm, inv_eq_iff_eq_inv, mul_inv, inv_inv, eq_comm, inv_mul_eq_div, div_eq_iff h2.ne']
    exact (Real.mul_self_sqrt h1.le).symm

namespace LinearRecursion

variable {𝒢 : Filtration ℕ m₀} {γ : ℕ → ℝ} {A B : H →L[ℝ] H} {x ξ : ℕ → Ω → H} {c s : ℝ}

 
theorem map_sum_sub_sum_noise (h : LinearRecursion μ 𝒢 γ A x ξ c s) (n : ℕ) (ω : Ω) :
    A (∑ k ∈ range n, x k ω) - ∑ k ∈ range n, ξ k ω =
      weightedSum (fun k => (γ (k + 1))⁻¹ - (γ k)⁻¹) x n ω +
        ((γ 0)⁻¹ • x 0 ω - (γ n)⁻¹ • x n ω) := by
  induction n with
  | zero => simp [weightedSum]
  | succ n ih =>
    have h1 := (h.step_pos n).ne'
    have h2 : A (x n ω) - ξ n ω = (γ n)⁻¹ • (x n ω - x (n + 1) ω) := by
      rw [h.step, sub_sub_cancel, smul_smul, inv_mul_cancel₀ h1, one_smul]
    rw [sum_range_succ, sum_range_succ, map_add, weightedSum_succ, sub_smul]
    calc A (∑ k ∈ range n, x k ω) + A (x n ω) - (∑ k ∈ range n, ξ k ω + ξ n ω)
        = (A (∑ k ∈ range n, x k ω) - ∑ k ∈ range n, ξ k ω) + (A (x n ω) - ξ n ω) := by abel
      _ = _ := by
        rw [ih, h2, smul_sub]
        abel

variable [IsProbabilityMeasure μ] [CompleteSpace H]



theorem tendsto_integral_average_sub (h : LinearRecursion μ 𝒢 γ A x ξ c s) :
    Tendsto (fun n : ℕ => ∫ ω, ‖(√(n : ℝ))⁻¹ •
      (A (∑ k ∈ range n, x k ω) - ∑ k ∈ range n, ξ k ω)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_moment_bound
  set ε : ℕ → ℝ := fun k => (γ (k + 1))⁻¹ - (γ k)⁻¹ with hε
  have h1 := (h.tendsto_integral_weightedSum_sq h.tendsto_inv_sub).const_mul 3
  have h2 := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const
    (3 * ((γ 0)⁻¹ ^ 2 * ∫ ω, ‖x 0 ω‖ ^ 2 ∂μ))
  have h3 := (tendsto_inv_div h.tendsto_inv_sub).const_mul (3 * C)
  have h4 := (h1.add h2).add h3
  rw [mul_zero, zero_mul, mul_zero, add_zero, add_zero] at h4
  refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_) h4
  have hR := h.memLp_weightedSum ε n
  have i1 : Integrable (fun ω => ‖weightedSum ε x n ω‖ ^ 2) μ := hR.norm.integrable_sq
  have i2 : Integrable (fun ω => ‖x 0 ω‖ ^ 2) μ := (h.memLp 0).norm.integrable_sq
  have i3 : Integrable (fun ω => ‖x n ω‖ ^ 2) μ := (h.memLp n).norm.integrable_sq
  have hn : (√(n : ℝ))⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have e (ω : Ω) : ‖(√(n : ℝ))⁻¹ • (A (∑ k ∈ range n, x k ω) - ∑ k ∈ range n, ξ k ω)‖ ^ 2 ≤
      (n : ℝ)⁻¹ * (3 * ‖weightedSum ε x n ω‖ ^ 2 + 3 * ((γ 0)⁻¹ ^ 2 * ‖x 0 ω‖ ^ 2) +
        3 * ((γ n)⁻¹ ^ 2 * ‖x n ω‖ ^ 2)) := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), hn, h.map_sum_sub_sum_noise]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h5 : ‖weightedSum ε x n ω + ((γ 0)⁻¹ • x 0 ω - (γ n)⁻¹ • x n ω)‖ ≤
        ‖weightedSum ε x n ω‖ + ((γ 0)⁻¹ * ‖x 0 ω‖ + (γ n)⁻¹ * ‖x n ω‖) := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans (le_of_eq ?_)))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (h.step_pos 0).le),
        Real.norm_of_nonneg (inv_nonneg.2 (h.step_pos n).le)]
    refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_
    nlinarith [sq_nonneg (‖weightedSum ε x n ω‖ - (γ 0)⁻¹ * ‖x 0 ω‖),
      sq_nonneg (‖weightedSum ε x n ω‖ - (γ n)⁻¹ * ‖x n ω‖),
      sq_nonneg ((γ 0)⁻¹ * ‖x 0 ω‖ - (γ n)⁻¹ * ‖x n ω‖)]
  have i4 : Integrable (fun ω => ‖(√(n : ℝ))⁻¹ •
      (A (∑ k ∈ range n, x k ω) - ∑ k ∈ range n, ξ k ω)‖ ^ 2) μ := by
    have h6 : MemLp (fun ω => (√(n : ℝ))⁻¹ •
        (A (∑ k ∈ range n, x k ω) - ∑ k ∈ range n, ξ k ω)) 2 μ :=
      ((A.comp_memLp' (memLp_finsetSum _ fun k _ => h.memLp k)).sub
        (memLp_finsetSum _ fun k _ => h.memLp_noise k)).const_smul _
    exact h6.norm.integrable_sq
  have j2 : Integrable (fun ω => 3 * ((γ 0)⁻¹ ^ 2 * ‖x 0 ω‖ ^ 2)) μ := (i2.const_mul _).const_mul _
  have j3 : Integrable (fun ω => 3 * ((γ n)⁻¹ ^ 2 * ‖x n ω‖ ^ 2)) μ := (i3.const_mul _).const_mul _
  have j4 : Integrable (fun ω => 3 * ‖weightedSum ε x n ω‖ ^ 2 +
      3 * ((γ 0)⁻¹ ^ 2 * ‖x 0 ω‖ ^ 2)) μ := (i1.const_mul 3).add j2
  have j5 : Integrable (fun ω => 3 * ‖weightedSum ε x n ω‖ ^ 2 +
      3 * ((γ 0)⁻¹ ^ 2 * ‖x 0 ω‖ ^ 2) + 3 * ((γ n)⁻¹ ^ 2 * ‖x n ω‖ ^ 2)) μ := j4.add j3
  refine (integral_mono i4 (j5.const_mul _) e).trans ?_
  rw [integral_const_mul, integral_add j4 j3, integral_add (i1.const_mul 3) j2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  have h7 : (γ n)⁻¹ ^ 2 * ∫ ω, ‖x n ω‖ ^ 2 ∂μ ≤ C * (γ n)⁻¹ := by
    have h8 := (h.step_pos n).ne'
    calc (γ n)⁻¹ ^ 2 * ∫ ω, ‖x n ω‖ ^ 2 ∂μ ≤ (γ n)⁻¹ ^ 2 * (C * γ n) :=
          mul_le_mul_of_nonneg_left (hC n) (sq_nonneg _)
      _ = C * (γ n)⁻¹ := by field_simp
  have h9 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  simp only [Function.comp_apply]
  nlinarith [mul_le_mul_of_nonneg_left h7 h9]

 
theorem tendsto_integral_sqrt_smul_average_sub (h : LinearRecursion μ 𝒢 γ A x ξ c s)
    (hB : B * A = 1) :
    Tendsto (fun n : ℕ => ∫ ω, ‖√(n : ℝ) • average x n ω -
      (√(n : ℝ))⁻¹ • ∑ k ∈ range n, B (ξ k ω)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have h1 := h.tendsto_integral_average_sub.const_mul (‖B‖ ^ 2)
  rw [mul_zero] at h1
  refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_) h1
  have h6 : MemLp (fun ω => (√(n : ℝ))⁻¹ •
      (A (∑ k ∈ range n, x k ω) - ∑ k ∈ range n, ξ k ω)) 2 μ :=
    ((A.comp_memLp' (memLp_finsetSum _ fun k _ => h.memLp k)).sub
      (memLp_finsetSum _ fun k _ => h.memLp_noise k)).const_smul _
  have e (ω : Ω) : √(n : ℝ) • average x n ω - (√(n : ℝ))⁻¹ • ∑ k ∈ range n, B (ξ k ω) =
      B ((√(n : ℝ))⁻¹ • (A (∑ k ∈ range n, x k ω) - ∑ k ∈ range n, ξ k ω)) := by
    have h2 : B (A (∑ k ∈ range n, x k ω)) = ∑ k ∈ range n, x k ω := by
      have h3 := DFunLike.congr_fun hB (∑ k ∈ range n, x k ω)
      exact h3
    rw [sqrt_smul_average, map_smul, map_sub, h2, map_sum, smul_sub]
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _)
    (h6.norm.integrable_sq.const_mul _) (.of_forall fun ω => ?_)
  simp only
  rw [e, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2



theorem tendstoInDistribution_average [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (h : LinearRecursion μ 𝒢 γ A x ξ c s) (hB : B * A = 1)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → H}
    (hZ : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ k ∈ range n, ξ k ω) atTop Z
      (fun _ => μ) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • average x n ω) atTop
      (fun ω' => B (Z ω')) (fun _ => μ) P' := by
  have hx (n : ℕ) : MemLp (fun ω => √(n : ℝ) • average x n ω) 2 μ :=
    ((memLp_finsetSum _ fun k _ => h.memLp k).const_smul _).const_smul _
  have hξ (n : ℕ) : MemLp (fun ω => (√(n : ℝ))⁻¹ • ∑ k ∈ range n, B (ξ k ω)) 2 μ :=
    (memLp_finsetSum _ fun k _ => B.comp_memLp' (h.memLp_noise k)).const_smul _
  have h1 : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ k ∈ range n, B (ξ k ω)) atTop
      (fun ω' => B (Z ω')) (fun _ => μ) P' := by
    refine (hZ.continuous_comp B.continuous).congr (fun n => .of_forall fun ω => ?_)
      (.of_forall fun ω' => rfl)
    simp only [Function.comp_apply, map_smul, map_sum]
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1
    (GaussianInterval.tendstoInMeasure_of_tendsto_integral_sq (fun n => (hx n).sub (hξ n))
      (h.tendsto_integral_sqrt_smul_average_sub hB)) fun n =>
      (hx n).aestronglyMeasurable.aemeasurable

end LinearRecursion

end CovarianceLoss.AveragedLimit
