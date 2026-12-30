import CovarianceLoss.ExternalLimit.LocalizedRow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
















namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset GaussianInterval
open scoped Topology ENNReal RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

 
theorem tendsto_setIntegral_cexp_inner_of_bounded_on [IsProbabilityMeasure μ] {ξ : ℕ → Ω → H}
    {Q : ℕ → Ω → H →L[ℝ] H} {Γ : H →L[ℝ] H} {B : ℕ → Set Ω} {E : Set Ω} {b : ℝ}
    {c : ℕ → ℕ → H} {β : ℕ → ℝ} {w : ℝ}
    (hξ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k)) (hξ2 : ∀ k, MemLp (ξ k) 2 μ)
    (hξ0 : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0) (hB : ∀ k, MeasurableSet[ℱ k] (B k))
    (hb : ∀ k, ∀ᵐ ω ∂μ, ω ∈ B k → ‖ξ k ω‖ ≤ b)
    (hQ : ∀ k u, μ[fun ω => ⟪u, ξ k ω⟫ ^ 2 | ℱ k] =ᵐ[μ] fun ω => ⟪u, Q k ω u⟫)
    (hE : MeasurableSet[⨆ k, ℱ k] E) (hEB : ∀ᵐ ω ∂μ, ω ∈ E → ∀ᶠ k in atTop, ω ∈ B k)
    (hEQ : ∀ᵐ ω ∂μ, ω ∈ E → Tendsto (fun k => Q k ω) atTop (𝓝 Γ)) (hβ0 : ∀ n, 0 ≤ β n)
    (hcβ : ∀ n, ∀ k < n, ‖c n k‖ ≤ β n) (hβ : Tendsto β atTop (𝓝 0)) (hw : 0 ≤ w)
    (hcw : ∀ G : ℕ → H →L[ℝ] H, Tendsto G atTop (𝓝 Γ) →
      Tendsto (fun n => ∑ k ∈ range n, ⟪c n k, G k (c n k)⟫) atTop (𝓝 w)) (t : ℝ) :
    Tendsto (fun n => ∫ ω in E,
      Complex.exp ((t * ∑ k ∈ range n, ⟪c n k, ξ k ω⟫ : ℝ) * Complex.I) ∂μ) atTop
        (𝓝 ((μ.real E : ℂ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ))) := by
  have hEm : MeasurableSet E := (iSup_le ℱ.le : ⨆ k, ℱ k ≤ m₀) E hE
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℕ → Ω → ℝ,
      x = fun n k => (B k).indicator fun ω => ⟪c n k, ξ k ω⟫ := ⟨_, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ → ℕ → Ω → ℝ,
      v = fun n k => (B k).indicator fun ω => ⟪c n k, Q k ω (c n k)⟫ := ⟨_, rfl⟩
  have hxfun (n k : ℕ) : x n k = (B k).indicator fun ω => ⟪c n k, ξ k ω⟫ := by rw [hxdef]
  have hvfun (n k : ℕ) : v n k = (B k).indicator fun ω => ⟪c n k, Q k ω (c n k)⟫ := by
    rw [hvdef]
  have hY (n k : ℕ) : StronglyMeasurable[ℱ (k + 1)] fun ω => ⟪c n k, ξ k ω⟫ :=
    stronglyMeasurable_const.inner (hξ k)
  have hYi (n k : ℕ) : MemLp (fun ω => ⟪c n k, ξ k ω⟫) 2 μ := (hξ2 k).const_inner (c n k)
  have hx (n k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (x n k) := by
    rw [hxfun]
    exact (hY n k).indicator (ℱ.mono k.le_succ _ (hB k))
  have hxb (n k : ℕ) (hk : k < n) : ∀ᵐ ω ∂μ, |x n k ω| ≤ β n * |b| := by
    filter_upwards [hb k] with ω hω
    rw [hxfun]
    by_cases hmem : ω ∈ B k
    · rw [Set.indicator_of_mem hmem]
      calc |⟪c n k, ξ k ω⟫| ≤ ‖c n k‖ * ‖ξ k ω‖ := abs_real_inner_le_norm _ _
        _ ≤ β n * |b| :=
          mul_le_mul (hcβ n k hk) ((hω hmem).trans (le_abs_self b)) (norm_nonneg _) (hβ0 n)
    · rw [Set.indicator_of_notMem hmem, abs_zero]
      exact mul_nonneg (hβ0 n) (abs_nonneg b)
  have hxc (n k : ℕ) : μ[x n k | ℱ k] =ᵐ[μ] 0 := by
    rw [hxfun]
    have h1 : μ[fun ω => ⟪c n k, ξ k ω⟫ | ℱ k] =ᵐ[μ] fun ω => ⟪c n k, μ[ξ k | ℱ k] ω⟫ :=
      condExp_stronglyMeasurable_bilin_of_bound (innerSL ℝ) (ℱ.le k)
        (stronglyMeasurable_const (b := c n k)) ((hξ2 k).integrable one_le_two) ‖c n k‖
        (.of_forall fun _ => le_rfl)
    refine (condExp_indicator ((hYi n k).integrable one_le_two) (hB k)).trans ?_
    filter_upwards [h1, hξ0 k] with ω h2 h3
    by_cases hmem : ω ∈ B k
    · rw [Set.indicator_of_mem hmem, h2, h3]
      simp only [Pi.zero_apply, inner_zero_right]
    · rw [Set.indicator_of_notMem hmem, Pi.zero_apply]
  have hxv (n k : ℕ) : μ[fun ω => x n k ω ^ 2 | ℱ k] =ᵐ[μ] v n k := by
    have e : (fun ω => x n k ω ^ 2) = (B k).indicator fun ω => ⟪c n k, ξ k ω⟫ ^ 2 := by
      funext ω
      rw [hxfun]
      by_cases hmem : ω ∈ B k
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
        exact zero_pow two_ne_zero
    rw [e, hvfun]
    refine (condExp_indicator (hYi n k).integrable_sq (hB k)).trans ?_
    filter_upwards [hQ k (c n k)] with ω hω
    by_cases hmem : ω ∈ B k
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hω]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  have hlim : ∀ᵐ ω ∂μ, ω ∈ E → Tendsto (fun n => ∑ k ∈ range n, v n k ω) atTop (𝓝 w) := by
    filter_upwards [hEB, hEQ] with ω h1 h2 hωE
    have h3 : Tendsto (fun k => (B k).indicator (Q k) ω) atTop (𝓝 Γ) := by
      refine (h2 hωE).congr' ?_
      filter_upwards [h1 hωE] with k hk
      rw [Set.indicator_of_mem hk]
    refine (hcw _ h3).congr fun n => sum_congr rfl fun k _ => ?_
    rw [hvfun]
    by_cases hmem : ω ∈ B k
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
      simp
  have hβ' : Tendsto (fun n => β n * |b|) atTop (𝓝 0) := by
    have h := hβ.mul_const |b|
    rwa [zero_mul] at h
  have hA := tendsto_setIntegral_cexp_of_bounded_rows (μ := μ) (ℱ := ℱ) (x := x) (v := v)
    (β := fun n => β n * |b|) (fun n k _ => hx n k)
    (fun n => mul_nonneg (hβ0 n) (abs_nonneg b)) hxb (fun n k _ => hxc n k)
    (fun n k _ => hxv n k) hβ' hE hw hlim t
  have hYm (n : ℕ) : StronglyMeasurable fun ω => ∑ k ∈ range n, ⟪c n k, ξ k ω⟫ :=
    Finset.stronglyMeasurable_fun_sum _ fun k _ => (hY n k).mono (ℱ.le _)
  have hXm (n : ℕ) : StronglyMeasurable fun ω => ∑ k ∈ range n, x n k ω :=
    Finset.stronglyMeasurable_fun_sum _ fun k _ => (hx n k).mono (ℱ.le _)
  have hcexp {f : Ω → ℝ} (hf : StronglyMeasurable f) :
      StronglyMeasurable fun ω => Complex.exp ((t * f ω : ℝ) * Complex.I) :=
    (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp ((t * s : ℝ) * Complex.I)).comp_stronglyMeasurable hf
  have hnorm (s : ℝ) : ‖Complex.exp ((t * s : ℝ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have hdiff : ∀ᵐ ω ∂μ.restrict E,
      Tendsto (fun n => Complex.exp ((t * ∑ k ∈ range n, ⟪c n k, ξ k ω⟫ : ℝ) * Complex.I) -
        Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I)) atTop (𝓝 0) := by
    rw [ae_restrict_iff' hEm]
    filter_upwards [hEB] with ω h1 hωE
    obtain ⟨K, hK⟩ := eventually_atTop.1 (h1 hωE)
    have h2 : Tendsto (fun n => β n * ∑ k ∈ range K, ‖ξ k ω‖) atTop (𝓝 0) := by
      have h := hβ.mul_const (∑ k ∈ range K, ‖ξ k ω‖)
      rwa [zero_mul] at h
    have h3 : ∀ᶠ n in atTop,
        |∑ k ∈ range n, x n k ω - ∑ k ∈ range n, ⟪c n k, ξ k ω⟫| ≤
          β n * ∑ k ∈ range K, ‖ξ k ω‖ := by
      filter_upwards [eventually_ge_atTop K] with n hn
      rw [← sum_sub_distrib]
      have h4 : ∑ k ∈ range n, (x n k ω - ⟪c n k, ξ k ω⟫) =
          ∑ k ∈ range K, (x n k ω - ⟪c n k, ξ k ω⟫) := by
        refine (sum_subset (range_mono hn) fun k _ hk => ?_).symm
        rw [hxfun, Set.indicator_of_mem (hK k (not_lt.1 fun h => hk (mem_range.2 h))),
          sub_self]
      rw [h4, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      have hkn : k < n := (mem_range.1 hk).trans_le hn
      rw [hxfun]
      by_cases hmem : ω ∈ B k
      · rw [Set.indicator_of_mem hmem, sub_self, abs_zero]
        exact mul_nonneg (hβ0 n) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hmem, zero_sub, abs_neg]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hcβ n k hkn) (norm_nonneg _))
    have h5 : Tendsto (fun n =>
        |t| * |∑ k ∈ range n, x n k ω - ∑ k ∈ range n, ⟪c n k, ξ k ω⟫|) atTop (𝓝 0) := by
      have h6 := (squeeze_zero' (.of_forall fun n => abs_nonneg _) h3 h2).const_mul |t|
      rwa [mul_zero] at h6
    exact squeeze_zero_norm (fun n => norm_cexp_sub_cexp_le t _ _) h5
  have hD : Tendsto (fun n => ∫ ω in E,
      (Complex.exp ((t * ∑ k ∈ range n, ⟪c n k, ξ k ω⟫ : ℝ) * Complex.I) -
        Complex.exp ((t * ∑ k ∈ range n, x n k ω : ℝ) * Complex.I)) ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ.restrict E) (fun _ => (2 : ℝ))
      (fun n => ((hcexp (hYm n)).sub (hcexp (hXm n))).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun ω => by
        refine (norm_sub_le _ _).trans ?_
        rw [hnorm, hnorm]
        norm_num) hdiff
    rwa [integral_zero] at h
  have hsum := hD.add hA
  rw [zero_add] at hsum
  refine hsum.congr fun n => ?_
  rw [integral_sub
    (.of_bound (hcexp (hYm n)).aestronglyMeasurable 1 (.of_forall fun ω => (hnorm _).le))
    (.of_bound (hcexp (hXm n)).aestronglyMeasurable 1 (.of_forall fun ω => (hnorm _).le)),
    sub_add_cancel]

end CovarianceLoss.ExternalLimit
