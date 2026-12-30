import CovarianceLoss.ExternalLimit.LindebergRow
import Mathlib.MeasureTheory.Function.L2Space























namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset GaussianInterval
open scoped Topology ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in


theorem integrableOn_rpow_norm_of_lintegral_le {ξ : Ω → H} {B : Set Ω} {p : ℝ} {M : ℝ≥0}
    (hξ : AEStronglyMeasurable ξ μ) (hp : 0 ≤ p) (hM : ∫⁻ ω in B, ‖ξ ω‖ₑ ^ p ∂μ ≤ M) :
    IntegrableOn (fun ω => ‖ξ ω‖ ^ p) B μ ∧ ∫ ω in B, ‖ξ ω‖ ^ p ∂μ ≤ M := by
  have h0 (ω : Ω) : 0 ≤ ‖ξ ω‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
  have h1 (ω : Ω) : ‖‖ξ ω‖ ^ p‖ₑ = ‖ξ ω‖ₑ ^ p := by
    rw [Real.eNorm_rpow_of_nonneg (norm_nonneg _) hp, eNorm_norm]
  have hm : AEStronglyMeasurable (fun ω => ‖ξ ω‖ ^ p) (μ.restrict B) :=
    ((Real.continuous_rpow_const hp).comp_aestronglyMeasurable hξ.norm).restrict
  have hfin : ∫⁻ ω in B, ‖‖ξ ω‖ ^ p‖ₑ ∂μ ≤ M := by
    simp only [h1]
    exact hM
  refine ⟨⟨hm, hasFiniteIntegral_iff_eNorm.2 (hfin.trans_lt ENNReal.coe_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hm]
  refine ENNReal.toReal_le_coe_of_le_coe (le_trans (le_of_eq ?_) hfin)
  refine lintegral_congr fun ω => ?_
  rw [Real.eNorm_of_nonneg (h0 ω)]

variable [IsProbabilityMeasure μ]

 
theorem tendsto_setIntegral_cexp_inner_of_moment_on_of_tendstoInMeasure {ξ : ℕ → Ω → H}
    {Q : ℕ → Ω → H →L[ℝ] H} {B : ℕ → Set Ω} {E : Set Ω} {τ : ℝ} {M : ℝ≥0} {c : ℕ → ℕ → H}
    {β : ℕ → ℝ} {C w : ℝ}
    (hξ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k)) (hξ2 : ∀ k, MemLp (ξ k) 2 μ)
    (hξ0 : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0) (hB : ∀ k, MeasurableSet[ℱ k] (B k)) (hτ : 0 < τ)
    (hM : ∀ k, ∫⁻ ω in B k, ‖ξ k ω‖ₑ ^ (2 + τ) ∂μ ≤ M)
    (hQ : ∀ k u, μ[fun ω => ⟪u, ξ k ω⟫ ^ 2 | ℱ k] =ᵐ[μ] fun ω => ⟪u, Q k ω u⟫)
    (hE : MeasurableSet[⨆ k, ℱ k] E) (hEB : ∀ᵐ ω ∂μ, ω ∈ E → ∀ᶠ k in atTop, ω ∈ B k)
    (hβ0 : ∀ n, 0 ≤ β n) (hcβ : ∀ n, ∀ k < n, ‖c n k‖ ≤ β n) (hβ : Tendsto β atTop (𝓝 0))
    (hcC : ∀ n, ∑ k ∈ range n, ‖c n k‖ ^ 2 ≤ C) (hw : 0 ≤ w)
    (hlim : TendstoInMeasure (μ.restrict E)
      (fun n ω => ∑ k ∈ range n, ⟪c n k, Q k ω (c n k)⟫) atTop fun _ => w) (t : ℝ) :
    Tendsto (fun n => ∫ ω in E,
      Complex.exp ((t * ∑ k ∈ range n, ⟪c n k, ξ k ω⟫ : ℝ) * Complex.I) ∂μ) atTop
        (𝓝 ((μ.real E : ℂ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ))) := by
  have hEm : MeasurableSet E := (iSup_le ℱ.le : ⨆ k, ℱ k ≤ m₀) E hE
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 + τ := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    linarith
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℕ → Ω → ℝ,
      x = fun n k => (B k).indicator fun ω => ⟪c n k, ξ k ω⟫ := ⟨_, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ → ℕ → Ω → ℝ,
      v = fun n k => (B k).indicator fun ω => ⟪c n k, Q k ω (c n k)⟫ := ⟨_, rfl⟩
  have hxfun (n k : ℕ) : x n k = (B k).indicator fun ω => ⟪c n k, ξ k ω⟫ := by rw [hxdef]
  have hvfun (n k : ℕ) : v n k = (B k).indicator fun ω => ⟪c n k, Q k ω (c n k)⟫ := by
    rw [hvdef]
  have hBm (k : ℕ) : MeasurableSet (B k) := ℱ.le k _ (hB k)
  have hY (n k : ℕ) : StronglyMeasurable[ℱ (k + 1)] fun ω => ⟪c n k, ξ k ω⟫ :=
    stronglyMeasurable_const.inner (hξ k)
  have hYi (n k : ℕ) : MemLp (fun ω => ⟪c n k, ξ k ω⟫) 2 μ := (hξ2 k).const_inner (c n k)
  have hx (n k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (x n k) := by
    rw [hxfun]
    exact (hY n k).indicator (ℱ.mono k.le_succ _ (hB k))
  have hx2 (n k : ℕ) : MemLp (x n k) 2 μ := by
    rw [hxfun]
    exact (hYi n k).indicator (hBm k).nullMeasurableSet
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
  have hmom (k : ℕ) := integrableOn_rpow_norm_of_lintegral_le (μ := μ) (p := p)
    ((hξ k).mono (ℱ.le _)).aestronglyMeasurable hp0 (by
      rw [hp]
      exact hM k)
  have hterm (ε : ℝ) (hε : 0 < ε) (n k : ℕ) :
      ∫ ω in {ω | ε < |x n k ω|}, x n k ω ^ 2 ∂μ ≤ ε ^ (-τ) * (‖c n k‖ ^ p * M) := by
    have hSm : MeasurableSet {ω | ε < |x n k ω|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hx n k).mono (ℱ.le _)).measurable)
    have hgi : Integrable ((B k).indicator fun ω => ‖ξ k ω‖ ^ p) μ :=
      (integrable_indicator_iff (hBm k)).2 (hmom k).1
    have hpt (ω : Ω) : ({ω | ε < |x n k ω|}).indicator (fun ω => x n k ω ^ 2) ω ≤
        ε ^ (-τ) * (‖c n k‖ ^ p * (B k).indicator (fun ω => ‖ξ k ω‖ ^ p) ω) := by
      by_cases hS : ω ∈ {ω | ε < |x n k ω|}
      · rw [Set.indicator_of_mem hS]
        have hS' : ε < |x n k ω| := hS
        have hmem : ω ∈ B k := by
          by_contra hmem
          rw [hxfun, Set.indicator_of_notMem hmem, abs_zero] at hS'
          exact absurd hS' (not_lt.2 hε.le)
        have hxω : x n k ω = ⟪c n k, ξ k ω⟫ := by rw [hxfun, Set.indicator_of_mem hmem]
        have h1 : |x n k ω| ≤ ‖c n k‖ * ‖ξ k ω‖ := by
          rw [hxω]
          exact abs_real_inner_le_norm _ _
        have h2 : |x n k ω| ^ p ≤ ‖c n k‖ ^ p * ‖ξ k ω‖ ^ p := by
          rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          exact Real.rpow_le_rpow (abs_nonneg _) h1 hp0
        have h3 : x n k ω ^ 2 * ε ^ τ ≤ |x n k ω| ^ p := by
          rw [hp, Real.rpow_add_of_nonneg (abs_nonneg _) zero_le_two hτ.le, Real.rpow_two,
            sq_abs]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hS'.le hτ.le) (sq_nonneg _)
        rw [Set.indicator_of_mem hmem]
        calc x n k ω ^ 2 = ε ^ (-τ) * (x n k ω ^ 2 * ε ^ τ) := by
              rw [Real.rpow_neg hε.le, mul_comm (x n k ω ^ 2), ← mul_assoc,
                inv_mul_cancel₀ (Real.rpow_pos_of_pos hε τ).ne', one_mul]
          _ ≤ ε ^ (-τ) * (‖c n k‖ ^ p * ‖ξ k ω‖ ^ p) :=
              mul_le_mul_of_nonneg_left (h3.trans h2) (Real.rpow_nonneg hε.le _)
      · rw [Set.indicator_of_notMem hS]
        exact mul_nonneg (Real.rpow_nonneg hε.le _) (mul_nonneg
          (Real.rpow_nonneg (norm_nonneg _) _)
          (Set.indicator_nonneg (fun ω _ => Real.rpow_nonneg (norm_nonneg _) _) ω))
    calc ∫ ω in {ω | ε < |x n k ω|}, x n k ω ^ 2 ∂μ
        = ∫ ω, ({ω | ε < |x n k ω|}).indicator (fun ω => x n k ω ^ 2) ω ∂μ :=
          (integral_indicator hSm).symm
      _ ≤ ∫ ω, ε ^ (-τ) * (‖c n k‖ ^ p * (B k).indicator (fun ω => ‖ξ k ω‖ ^ p) ω) ∂μ :=
          integral_mono_of_nonneg
            (.of_forall fun ω => Set.indicator_nonneg (fun ω _ => sq_nonneg _) ω)
            ((hgi.const_mul _).const_mul _) (.of_forall hpt)
      _ = ε ^ (-τ) * (‖c n k‖ ^ p * ∫ ω in B k, ‖ξ k ω‖ ^ p ∂μ) := by
          rw [integral_const_mul, integral_const_mul, integral_indicator (hBm k)]
      _ ≤ ε ^ (-τ) * (‖c n k‖ ^ p * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmom k).2
            (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg hε.le _)
  have hcp (n k : ℕ) (hk : k < n) : ‖c n k‖ ^ p ≤ ‖c n k‖ ^ 2 * β n ^ τ := by
    rw [hp, Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_two hτ.le, Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hcβ n k hk) hτ.le)
      (sq_nonneg _)
  have hL (ε : ℝ) (hε : 0 < ε) : Tendsto
      (fun n => ∑ k ∈ range n, ∫ ω in {ω | ε < |x n k ω|}, x n k ω ^ 2 ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ε ^ (-τ) * (M * (C * β n ^ τ))) atTop (𝓝 0) := by
      have h := (((hβ.rpow_const_nhds_zero hτ).const_mul C).const_mul (M : ℝ)).const_mul
        (ε ^ (-τ))
      rwa [mul_zero, mul_zero, mul_zero] at h
    refine squeeze_zero
      (fun n => sum_nonneg fun k _ => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_) h1
    calc ∑ k ∈ range n, ∫ ω in {ω | ε < |x n k ω|}, x n k ω ^ 2 ∂μ
        ≤ ∑ k ∈ range n, ε ^ (-τ) * (‖c n k‖ ^ p * M) := sum_le_sum fun k _ => hterm ε hε n k
      _ ≤ ∑ k ∈ range n, ε ^ (-τ) * ((‖c n k‖ ^ 2 * β n ^ τ) * M) := sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcp n k (mem_range.1 hk))
            M.coe_nonneg) (Real.rpow_nonneg hε.le _)
      _ = ε ^ (-τ) * (M * ((∑ k ∈ range n, ‖c n k‖ ^ 2) * β n ^ τ)) := by
          rw [← mul_sum, ← sum_mul, ← sum_mul]
          ring
      _ ≤ ε ^ (-τ) * (M * (C * β n ^ τ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hcC n) (Real.rpow_nonneg (hβ0 n) _)) M.coe_nonneg)
            (Real.rpow_nonneg hε.le _)
  have hqm (n k : ℕ) : AEStronglyMeasurable (fun ω => ⟪c n k, Q k ω (c n k)⟫) μ :=
    (stronglyMeasurable_condExp.mono (ℱ.le k)).aestronglyMeasurable.congr (hQ k (c n k))
  have hvm (n k : ℕ) : AEStronglyMeasurable (v n k) μ := by
    rw [hvfun]
    exact (hqm n k).indicator (hBm k)
  have hdiff0 : ∀ᵐ ω ∂μ.restrict E, Tendsto (fun n =>
      ∑ k ∈ range n, v n k ω - ∑ k ∈ range n, ⟪c n k, Q k ω (c n k)⟫) atTop (𝓝 0) := by
    rw [ae_restrict_iff' hEm]
    filter_upwards [hEB] with ω h1 hωE
    obtain ⟨K, hK⟩ := eventually_atTop.1 (h1 hωE)
    have h2 : Tendsto (fun n => β n ^ 2 * ∑ k ∈ range K, ‖Q k ω‖) atTop (𝓝 0) := by
      have h := (hβ.pow 2).mul_const (∑ k ∈ range K, ‖Q k ω‖)
      rwa [zero_pow two_ne_zero, zero_mul] at h
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop K] with n hn
    rw [← sum_sub_distrib]
    have h4 : ∑ k ∈ range n, (v n k ω - ⟪c n k, Q k ω (c n k)⟫) =
        ∑ k ∈ range K, (v n k ω - ⟪c n k, Q k ω (c n k)⟫) := by
      refine (sum_subset (range_mono hn) fun k _ hk => ?_).symm
      rw [hvfun, Set.indicator_of_mem (hK k (not_lt.1 fun h => hk (mem_range.2 h))), sub_self]
    rw [h4, mul_sum, Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    have hkn : k < n := (mem_range.1 hk).trans_le hn
    rw [hvfun]
    by_cases hmem : ω ∈ B k
    · rw [Set.indicator_of_mem hmem, sub_self, abs_zero]
      exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hmem, zero_sub, abs_neg]
      calc |⟪c n k, Q k ω (c n k)⟫| ≤ ‖c n k‖ * ‖Q k ω (c n k)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖c n k‖ * (‖Q k ω‖ * ‖c n k‖) :=
            mul_le_mul_of_nonneg_left ((Q k ω).le_opNorm _) (norm_nonneg _)
        _ = ‖c n k‖ ^ 2 * ‖Q k ω‖ := by ring
        _ ≤ β n ^ 2 * ‖Q k ω‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hcβ n k hkn) 2)
              (norm_nonneg _)
  have hlim' : TendstoInMeasure (μ.restrict E) (fun n ω => ∑ k ∈ range n, v n k ω) atTop
      fun _ => w := by
    have h0 : TendstoInMeasure (μ.restrict E) (fun n ω =>
        ∑ k ∈ range n, v n k ω - ∑ k ∈ range n, ⟪c n k, Q k ω (c n k)⟫) atTop 0 :=
      tendstoInMeasure_of_tendsto_ae (fun n =>
        ((Finset.aestronglyMeasurable_fun_sum _ fun k _ => hvm n k).sub
          (Finset.aestronglyMeasurable_fun_sum _ fun k _ => hqm n k)).restrict) hdiff0
    exact (tendstoInMeasure_add_zero hlim h0).congr_left fun n =>
      .of_forall fun ω => add_sub_cancel _ _
  have hA := tendsto_setIntegral_cexp_of_lindeberg_rows (μ := μ) (ℱ := ℱ) (x := x) (v := v)
    (fun n k _ => hx n k) (fun n k _ => hx2 n k) (fun n k _ => hxc n k)
    (fun n k _ => hxv n k) hL hE hw hlim' t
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







theorem tendsto_setIntegral_cexp_inner_of_moment_on {ξ : ℕ → Ω → H}
    {Q : ℕ → Ω → H →L[ℝ] H} {Γ : H →L[ℝ] H} {B : ℕ → Set Ω} {E : Set Ω} {τ : ℝ} {M : ℝ≥0}
    {c : ℕ → ℕ → H} {β : ℕ → ℝ} {C w : ℝ}
    (hξ : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k)) (hξ2 : ∀ k, MemLp (ξ k) 2 μ)
    (hξ0 : ∀ k, μ[ξ k | ℱ k] =ᵐ[μ] 0) (hB : ∀ k, MeasurableSet[ℱ k] (B k)) (hτ : 0 < τ)
    (hM : ∀ k, ∫⁻ ω in B k, ‖ξ k ω‖ₑ ^ (2 + τ) ∂μ ≤ M)
    (hQ : ∀ k u, μ[fun ω => ⟪u, ξ k ω⟫ ^ 2 | ℱ k] =ᵐ[μ] fun ω => ⟪u, Q k ω u⟫)
    (hE : MeasurableSet[⨆ k, ℱ k] E) (hEB : ∀ᵐ ω ∂μ, ω ∈ E → ∀ᶠ k in atTop, ω ∈ B k)
    (hEQ : ∀ᵐ ω ∂μ, ω ∈ E → Tendsto (fun k => Q k ω) atTop (𝓝 Γ)) (hβ0 : ∀ n, 0 ≤ β n)
    (hcβ : ∀ n, ∀ k < n, ‖c n k‖ ≤ β n) (hβ : Tendsto β atTop (𝓝 0))
    (hcC : ∀ n, ∑ k ∈ range n, ‖c n k‖ ^ 2 ≤ C) (hw : 0 ≤ w)
    (hcw : ∀ G : ℕ → H →L[ℝ] H, Tendsto G atTop (𝓝 Γ) →
      Tendsto (fun n => ∑ k ∈ range n, ⟪c n k, G k (c n k)⟫) atTop (𝓝 w)) (t : ℝ) :
    Tendsto (fun n => ∫ ω in E,
      Complex.exp ((t * ∑ k ∈ range n, ⟪c n k, ξ k ω⟫ : ℝ) * Complex.I) ∂μ) atTop
        (𝓝 ((μ.real E : ℂ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ))) := by
  have hEm : MeasurableSet E := (iSup_le ℱ.le : ⨆ k, ℱ k ≤ m₀) E hE
  refine tendsto_setIntegral_cexp_inner_of_moment_on_of_tendstoInMeasure hξ hξ2 hξ0 hB hτ hM hQ
    hE hEB hβ0 hcβ hβ hcC hw (tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_) t
  · exact (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (stronglyMeasurable_condExp.mono (ℱ.le k)).aestronglyMeasurable.congr
        (hQ k (c n k))).restrict
  · rw [ae_restrict_iff' hEm]
    filter_upwards [hEQ] with ω h1 hωE
    exact hcw _ (h1 hωE)

end CovarianceLoss.ExternalLimit
