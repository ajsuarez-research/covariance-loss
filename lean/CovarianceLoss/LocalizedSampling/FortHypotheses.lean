import CovarianceLoss.LocalizedSampling.Coordinates
import CovarianceLoss.LocalizedSampling.MatrixLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ConditionalProbability



















namespace CovarianceLoss.LocalizedSampling

open Finset Filter MeasureTheory ProbabilityTheory SpectralCollapse ExternalLimit
open scoped Topology RealInnerProductSpace

section Steps

variable {a : ℝ}

 
theorem tendsto_log_step_ratio (ha : 0 ≤ a) :
    Tendsto (fun k : ℕ => Real.log ((a + k)⁻¹ / (a + (k + 1 : ℕ))⁻¹) / ((a + (k + 1 : ℕ))⁻¹ / 1))
      atTop (𝓝 1) := by
  have hx : Tendsto (fun k : ℕ => a + (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h1 := (Real.tendsto_mul_log_one_add_div_atTop 1).comp hx
  have h2 : Tendsto (fun k : ℕ => Real.log (1 + 1 / (a + (k : ℝ)))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun k : ℕ => 1 + 1 / (a + (k : ℝ))) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds.div_atTop hx).const_add 1
    rw [add_zero] at h3
    have h4 := (Real.continuousAt_log one_ne_zero).tendsto.comp h3
    rwa [Real.log_one] at h4
  have h5 := h1.add h2
  rw [add_zero] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk0 : (0 : ℝ) < a + k := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    linarith
  have hk1 : (0 : ℝ) < a + (k + 1 : ℕ) := by
    push_cast
    linarith
  have e : (a + (k : ℝ))⁻¹ / (a + (k + 1 : ℕ))⁻¹ = 1 + 1 / (a + k) := by
    push_cast
    field_simp
    ring
  simp only [Function.comp_apply]
  rw [e, div_one, div_inv_eq_mul]
  push_cast
  ring

theorem not_summable_step (ha : 0 ≤ a) : ¬Summable fun k : ℕ => (a + (k + 1 : ℕ))⁻¹ := by
  intro h
  have h1 : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (h.mul_left (a + 1))
    have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hk (by linarith)]
    nlinarith
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 h1)

theorem summable_step_sq (ha : 0 ≤ a) : Summable fun k : ℕ => (a + (k + 1 : ℕ))⁻¹ ^ 2 := by
  have h1 : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).2
      (Real.summable_nat_pow_inv.2 one_lt_two)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h1
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hk.le (by linarith) 2)

end Steps

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

section Remainder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {a : ℝ} (S : Scheme μ ℱ H a)





theorem Scheme.sqrt_mul_integral_gap_le (ha : 0 ≤ a) {T T' : H →L[ℝ] H} (hT'T : T' * T = 1)
    (A : H →L[ℝ] H) {ρ ε : ℝ} (hρ : 1 / 2 < ρ) {N : ℕ}
    (hc : ∀ k ≥ N, ∀ ω, ‖1 - (a + k + 1)⁻¹ •
      ((S.conj T T' hT'T).stopped (T * A * T') ε N).drift k ω‖ ≤ 1 - ρ * (a + k + 1)⁻¹) :
    ∃ c, ∀ k : ℕ, 1 ≤ k →
      √(a + k + 1) * ∫ ω in {ω | (S.conj T T' hT'T).exitTime (T * A * T') ε N ω = ⊤},
          ‖(A - S.drift k ω) (S.state k ω)‖ ∂μ ≤
        c * ((S.conj T T' hT'T).stopped (T * A * T') ε N).driftGap (T * A * T') k := by
  set S' := (S.conj T T' hT'T).stopped (T * A * T') ε N with hS'
  set E := {ω | (S.conj T T' hT'T).exitTime (T * A * T') ε N ω = ⊤} with hE
  have hEm : MeasurableSet E := by
    have h := ((S.conj T T' hT'T).measurableSet_exitTime_ne_top (T * A * T') ε N).compl
    have e : E = {ω | (S.conj T T' hT'T).exitTime (T * A * T') ε N ω ≠ ⊤}ᶜ := by
      ext ω
      simp [hE]
    rwa [e]
  obtain ⟨M, hM0, hM⟩ := S'.exists_second_moment_le ha hρ hc
  refine ⟨‖T'‖ * (√(a + 2) * √M), fun k hk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpt (ω : Ω) (hω : ω ∈ E) : ‖(A - S.drift k ω) (S.state k ω)‖ ≤
      ‖T'‖ * ‖(T * A * T' - S'.drift k ω) (S'.state k ω)‖ := by
    have h1 : S'.state k ω = T (S.state k ω) :=
      (S.conj T T' hT'T).stopped_state_eq_of_top (T * A * T') ε N hω k
    have h2 : S'.drift k ω = T * S.drift k ω * T' := by
      change (S.conj T T' hT'T).stoppedDrift (T * A * T') ε N k ω = _
      unfold Scheme.stoppedDrift
      rw [ite_eq_left]
      · rfl
      · rw [show (S.conj T T' hT'T).exitTime (T * A * T') ε N ω = ⊤ from hω]
        exact WithTop.coe_lt_top k
    have h3 : T' ((T * A * T' - S'.drift k ω) (S'.state k ω)) =
        (A - S.drift k ω) (S.state k ω) := by
      have h4 : T * A * T' - T * S.drift k ω * T' = T * (A - S.drift k ω) * T' := by
        rw [mul_sub, sub_mul]
      rw [h1, h2, h4]
      change T' (T ((A - S.drift k ω) (T' (T (S.state k ω))))) = _
      rw [apply_apply_of_mul_eq_one hT'T, apply_apply_of_mul_eq_one hT'T]
    rw [← h3]
    exact T'.le_opNorm _
  have hi : Integrable (fun ω => ‖(T * A * T' - S'.drift k ω) (S'.state k ω)‖) μ :=
    ((S'.memLp_gap (T * A * T') k 1).integrable le_rfl).norm
  have hi0 : Integrable (fun ω => ‖(A - S.drift k ω) (S.state k ω)‖) μ :=
    ((S.memLp_gap A k 1).integrable le_rfl).norm
  have h5 : ∫ ω in E, ‖(A - S.drift k ω) (S.state k ω)‖ ∂μ ≤
      ‖T'‖ * (S'.driftGap (T * A * T') k * √(M / k)) := by
    calc ∫ ω in E, ‖(A - S.drift k ω) (S.state k ω)‖ ∂μ
        ≤ ∫ ω in E, ‖T'‖ * ‖(T * A * T' - S'.drift k ω) (S'.state k ω)‖ ∂μ :=
          setIntegral_mono_on hi0.integrableOn (hi.const_mul _).integrableOn hEm hpt
      _ ≤ ∫ ω, ‖T'‖ * ‖(T * A * T' - S'.drift k ω) (S'.state k ω)‖ ∂μ :=
          setIntegral_le_integral (hi.const_mul _)
            (.of_forall fun ω => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖T'‖ * ∫ ω, ‖(T * A * T' - S'.drift k ω) (S'.state k ω)‖ ∂μ := integral_const_mul _ _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ((S'.integral_norm_gap_le (T * A * T') k).trans ?_)
            (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hM k hk)) (Real.sqrt_nonneg _)
  have h6 : √(a + k + 1) * √(M / k) ≤ √(a + 2) * √M := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_div_assoc', div_le_iff₀ hk0]
    have h7 : a + k + 1 ≤ (a + 2) * k := by nlinarith
    calc (a + k + 1) * M ≤ (a + 2) * k * M := mul_le_mul_of_nonneg_right h7 hM0
      _ = _ := by ring
  have hD : 0 ≤ S'.driftGap (T * A * T') k := Real.sqrt_nonneg _
  calc √(a + k + 1) * ∫ ω in E, ‖(A - S.drift k ω) (S.state k ω)‖ ∂μ
      ≤ √(a + k + 1) * (‖T'‖ * (S'.driftGap (T * A * T') k * √(M / k))) :=
        mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)
    _ = ‖T'‖ * S'.driftGap (T * A * T') k * (√(a + k + 1) * √(M / k)) := by ring
    _ ≤ ‖T'‖ * S'.driftGap (T * A * T') k * (√(a + 2) * √M) :=
        mul_le_mul_of_nonneg_left h6 (mul_nonneg (norm_nonneg _) hD)
    _ = _ := by ring

end Remainder

open Matrix
open scoped Pointwise

variable {m : Type*} [Fintype m] [DecidableEq m]






structure FortHypotheses (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (γ : ℕ → ℝ)
    (θ e r₁ r₂ : ℕ → Ω → EuclideanSpace ℝ m) (h : EuclideanSpace ℝ m → EuclideanSpace ℝ m)
    (ϑ : EuclideanSpace ℝ m) (J U : Matrix m m ℝ)
    (Q D₁ D₂ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)
    (B : ℕ → ℕ → Set Ω) (B' : ℕ → Set Ω) (L γs : ℝ) : Prop where
  recursion : ∀ n ω, θ (n + 1) ω = θ n ω + γ (n + 1) • h (θ n ω) + γ (n + 1) • e (n + 1) ω +
    γ (n + 1) • (r₁ (n + 1) ω + r₂ (n + 1) ω)
   
  root : h ϑ = 0
   
  measurable_field : Measurable h
  smooth : ContDiffAt ℝ 2 h ϑ
   
  gradient : HasFDerivAt h (toEuclideanCLM (n := m) (𝕜 := ℝ) J) ϑ
  hurwitz : 0 < L ∧ IsGreatest (Complex.re '' spectrum ℂ (J.map Complex.ofRealHom)) (-L)
   
  adapted_increment : ∀ n, StronglyMeasurable[ℱ (n + 1)] (e (n + 1))
  increment : ∀ n, μ[e (n + 1) | ℱ n] =ᵐ[μ] 0
   
  measurable_events : ∀ i k, MeasurableSet[ℱ k] (B i k)
  moment : ∃ τ : ℝ, 0 < τ ∧ ∀ i, ∃ M, ∀ k, ∫ ω in B i k, ‖e (k + 1) ω‖ ^ (2 + τ) ∂μ ≤ M
  tendsto_events : ∀ i ω, Tendsto (fun q => θ q ω) atTop (𝓝 ϑ) →
    ∀ᶠ k in atTop, (ω ∈ B i k ↔ ω ∈ B' i)
  tendsto_prob : Tendsto (fun i =>
    (ProbabilityTheory.cond μ {ω | Tendsto (fun q => θ q ω) atTop (𝓝 ϑ)}) (B' i)) atTop (𝓝 1)
   
  covariance : ∀ k w, μ[fun ω => ⟪w, e (k + 1) ω⟫ ^ 2 | ℱ k] =ᵐ[μ] fun ω => ⟪w, Q k ω w⟫
  covariance_split : ∀ k ω, Q k ω = toEuclideanCLM (n := m) (𝕜 := ℝ) U + D₁ k ω + D₂ k ω
  posDef : U.PosDef
  tendsto_D₁ : ∀ᵐ ω ∂μ, Tendsto (fun q => θ q ω) atTop (𝓝 ϑ) →
    Tendsto (fun k => D₁ k ω) atTop (𝓝 0)
  tendsto_D₂ : ∀ i, Tendsto (fun n => γ n * ∫ ω in B' i, ‖∑ k ∈ Icc 1 n, D₂ k ω‖ ∂μ) atTop (𝓝 0)
   
  adapted_remainder : ∀ n, StronglyMeasurable[ℱ (n + 1)] fun ω => r₁ (n + 1) ω + r₂ (n + 1) ω
  remainder₁ : ∀ i, ∃ (b : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ m),
    (∀ᵐ ω ∂μ, ∃ M, ∀ n, |b n ω| ≤ M) ∧ (∀ n, Integrable (z n) μ) ∧
      Tendsto (fun n => ∫ ω, ‖z n ω‖ ∂μ) atTop (𝓝 0) ∧
        ∀ n, ∀ ω ∈ B' i, (√(γ (n + 1)))⁻¹ • r₁ (n + 1) ω = b n ω • z n ω
  remainder₂ : ∀ i, ∃ (b : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ m),
    (∀ᵐ ω ∂μ, ∃ M, ∀ n, |b n ω| ≤ M) ∧ (∀ n, Integrable (z n) μ) ∧
      Tendsto (fun n => ∫ ω, ‖z n ω‖ ∂μ) atTop (𝓝 0) ∧
        ∀ n, ∀ ω ∈ B' i, √(γ n) • ∑ k ∈ Icc 1 n, r₂ k ω = b n ω • z n ω
   
  steps_pos : ∀ k, 0 < γ (k + 1)
  steps_diverge : ¬Summable fun k => γ (k + 1)
  steps_square : Summable fun k => γ (k + 1) ^ 2
  steps_ratio : Tendsto (fun k => Real.log (γ k / γ (k + 1)) / (γ (k + 1) / γs)) atTop (𝓝 1)
  gain : 1 / (2 * L) < γs




theorem fort_covariance (A Γ V : Matrix m m ℝ) :
    V * (1 + (2 * 1 : ℝ) • (-A)ᵀ) + (1 + (2 * 1 : ℝ) • -A) * V = -((2 * 1 : ℝ) • Γ) ↔
      CovarianceOrder.lyapunovShift A * V + V * (CovarianceOrder.lyapunovShift A)ᵀ = Γ := by
  have e : V * (1 + (2 * 1 : ℝ) • (-A)ᵀ) + (1 + (2 * 1 : ℝ) • -A) * V =
      -((2 * 1 : ℝ) • (CovarianceOrder.lyapunovShift A * V +
        V * (CovarianceOrder.lyapunovShift A)ᵀ)) := by
    rw [CovarianceOrder.lyapunovShift, transpose_sub, transpose_smul, transpose_one, transpose_neg]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul]
    module
  rw [e, neg_inj]
  exact (smul_right_injective (Matrix m m ℝ) (by norm_num : (2 * 1 : ℝ) ≠ 0)).eq_iff

 
theorem exists_isGreatest_neg_spectrum [Nonempty m] {A : Matrix m m ℝ}
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) :
    ∃ L : ℝ, (2 : ℝ)⁻¹ < L ∧
      IsGreatest (Complex.re '' spectrum ℂ ((-A).map Complex.ofRealHom)) (-L) := by
  have hne : (spectrum ℂ (A.map Complex.ofRealHom)).Nonempty :=
    spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (A.map Complex.ofRealHom)
  obtain ⟨z₀, hz₀, hmin⟩ := (Matrix.finite_spectrum (A.map Complex.ofRealHom)).exists_minimalFor
    Complex.re _ hne
  have hmin' (z : ℂ) (hz : z ∈ spectrum ℂ (A.map Complex.ofRealHom)) : z₀.re ≤ z.re := by
    rcases le_total z₀.re z.re with h | h
    · exact h
    · exact hmin hz h
  have e : (-A).map Complex.ofRealHom = -(A.map Complex.ofRealHom) := by
    ext i j
    simp
  have hsp : spectrum ℂ ((-A).map Complex.ofRealHom) =
      -spectrum ℂ (A.map Complex.ofRealHom) := by
    rw [e, spectrum.neg_eq]
  refine ⟨z₀.re, hs z₀ hz₀, ⟨-z₀, ?_, Complex.neg_re z₀⟩, ?_⟩
  · rw [hsp, Set.neg_mem_neg]
    exact hz₀
  · rintro _ ⟨z, hz, rfl⟩
    rw [hsp, Set.mem_neg] at hz
    have h := hmin' _ hz
    rw [Complex.neg_re] at h
    linarith

namespace Scheme

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {a : ℝ}
  {S : Scheme μ ℱ (EuclideanSpace ℝ m) a} {A Γ : Matrix m m ℝ}





theorem exists_fortHypotheses [Nonempty m]
    (C : S.NoiseCovariance (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)) (ha : 0 ≤ a)
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop
      (𝓝 (toEuclideanCLM (n := m) (𝕜 := ℝ) A))) (hΓ : Γ.PosDef)
    (hθ : ∀ᵐ ω ∂μ, Tendsto (fun k => S.state k ω) atTop (𝓝 0)) :
    ∃ (B : ℕ → ℕ → Set Ω) (B' : ℕ → Set Ω) (L : ℝ),
      FortHypotheses μ ℱ (fun k => (a + k)⁻¹) S.state (fun k => S.noise (k - 1))
        (fun k ω => (toEuclideanCLM (n := m) (𝕜 := ℝ) A - S.drift (k - 1) ω) (S.state (k - 1) ω))
        (fun _ _ => 0) (toEuclideanCLM (n := m) (𝕜 := ℝ) (-A)) 0 (-A) Γ C.cov
        (fun k ω => C.cov k ω - toEuclideanCLM (n := m) (𝕜 := ℝ) Γ) (fun _ _ => 0) B B' L 1 := by
  obtain ⟨L, hL, hgr⟩ := exists_isGreatest_neg_spectrum hs
  obtain ⟨ρ', hρ', hAρ⟩ := exists_half_lt_re hs
  obtain ⟨ρ, hρ, hρρ'⟩ := exists_between hρ'
  obtain ⟨G, hG, hco⟩ := exists_lyapunov_norm hAρ
  obtain ⟨T, T', hTT', hT'T, -, hin⟩ := exists_sqrt_coordinates hG
  set A₀ := toEuclideanCLM (n := m) (𝕜 := ℝ) A with hA₀
  set ε := (ρ' - ρ) / 2 with hε
  have hε0 : 0 < ε := by linarith
  obtain ⟨k₀, -, hcon⟩ := exists_step_contraction (coercive_coordinates hco hTT' hin) (ε := ε)
    (ρ := ρ) (a := a) (by linarith) ha
  set S₁ := S.conj T T' hT'T with hS₁
  have hlim₁ : ∀ᵐ ω ∂μ, Tendsto (fun k => S₁.drift k ω) atTop (𝓝 (T * A₀ * T')) :=
    hlim.mono fun ω hω => (tendsto_const_nhds.mul hω).mul tendsto_const_nhds
  have hB'm (i : ℕ) : MeasurableSet {ω | S₁.exitTime (T * A₀ * T') ε (i + k₀) ω = ⊤} := by
    have h := (S₁.measurableSet_exitTime_ne_top (T * A₀ * T') ε (i + k₀)).compl
    have e : {ω | S₁.exitTime (T * A₀ * T') ε (i + k₀) ω = ⊤} =
        {ω | S₁.exitTime (T * A₀ * T') ε (i + k₀) ω ≠ ⊤}ᶜ := by
      ext ω
      simp
    rwa [e]
  refine ⟨fun i k => {ω | (k : WithTop ℕ) < S₁.exitTime (T * A₀ * T') ε (i + k₀) ω},
    fun i => {ω | S₁.exitTime (T * A₀ * T') ε (i + k₀) ω = ⊤}, L, ?_⟩
  exact
    { recursion := fun n ω => by
        have e1 : (1 - (a + n + 1)⁻¹ • S.drift n ω) (S.state n ω) =
            S.state n ω - (a + n + 1)⁻¹ • S.drift n ω (S.state n ω) := rfl
        have e2 : (A₀ - S.drift n ω) (S.state n ω) =
            A₀ (S.state n ω) - S.drift n ω (S.state n ω) := rfl
        have e3 : toEuclideanCLM (n := m) (𝕜 := ℝ) (-A) (S.state n ω) = -A₀ (S.state n ω) := by
          rw [map_neg]
          rfl
        have e4 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by
          push_cast
          ring
        rw [S.step, e1, e4, e3, Nat.add_sub_cancel, e2, add_zero, smul_sub, smul_neg]
        abel
      root := map_zero _
      measurable_field := ContinuousLinearMap.measurable _
      smooth := (ContinuousLinearMap.contDiff _).contDiffAt
      gradient := ContinuousLinearMap.hasFDerivAt _
      hurwitz := ⟨by linarith [show (0 : ℝ) < 2⁻¹ by norm_num], hgr⟩
      adapted_increment := fun n => S.adapted_noise n
      increment := fun n => S.centred n
      measurable_events := fun i k => S₁.measurableSet_lt_exitTime (T * A₀ * T') ε (i + k₀) k
      moment := by
        refine ⟨1, one_pos, fun i => ⟨S.noiseBound ^ (2 + 1 : ℝ), fun k => ?_⟩⟩
        obtain ⟨ω₀⟩ : Nonempty Ω := μ.nonempty_of_neZero
        have hB : 0 ≤ S.noiseBound := (norm_nonneg _).trans (S.norm_noise_le 0 ω₀)
        have h := norm_setIntegral_le_of_norm_le_const (μ := μ)
          (s := {ω | (k : WithTop ℕ) < S₁.exitTime (T * A₀ * T') ε (i + k₀) ω})
          (f := fun ω => ‖S.noise k ω‖ ^ (2 + 1 : ℝ)) (C := S.noiseBound ^ (2 + 1 : ℝ))
          (measure_lt_top _ _) fun ω _ => by
            rw [Real.norm_of_nonneg (by positivity)]
            exact Real.rpow_le_rpow (norm_nonneg _) (S.norm_noise_le k ω) (by norm_num)
        exact ((Real.le_norm_self _).trans h).trans
          (mul_le_of_le_one_right (by positivity) measureReal_le_one)
      tendsto_events := fun i ω _ => by
        rcases eq_or_ne (S₁.exitTime (T * A₀ * T') ε (i + k₀) ω) ⊤ with h | h
        · refine .of_forall fun k => ⟨fun _ => h, fun _ => ?_⟩
          change (k : WithTop ℕ) < _
          rw [h]
          exact WithTop.coe_lt_top k
        · obtain ⟨l, hl⟩ := WithTop.ne_top_iff_exists.1 h
          filter_upwards [eventually_ge_atTop l] with k hk
          refine ⟨fun h1 => ?_, fun h1 => absurd h1 h⟩
          have h2 : (k : WithTop ℕ) < S₁.exitTime (T * A₀ * T') ε (i + k₀) ω := h1
          rw [← hl] at h2
          exact absurd (WithTop.coe_lt_coe.1 h2) (not_lt.2 hk)
      tendsto_prob := by
        have h1 :
            ProbabilityTheory.cond μ {ω | Tendsto (fun q => S.state q ω) atTop (𝓝 0)} = μ := by
          have h2 : μ.restrict {ω | Tendsto (fun q => S.state q ω) atTop (𝓝 0)} = μ :=
            Measure.restrict_eq_self_of_ae_mem hθ
          have h3 : μ {ω | Tendsto (fun q => S.state q ω) atTop (𝓝 0)} = 1 := by
            rw [← Measure.restrict_apply_univ, h2, measure_univ]
          rw [ProbabilityTheory.cond, h3, h2, inv_one, one_smul]
        rw [h1]
        have h4 := (S₁.tendsto_measureReal_exitTime hε0 hlim₁).comp (tendsto_add_atTop_nat k₀)
        have h5 : Tendsto (fun i : ℕ =>
            μ.real {ω | S₁.exitTime (T * A₀ * T') ε (i + k₀) ω = ⊤}) atTop (𝓝 1) := by
          have h6 := h4.const_sub 1
          rw [sub_zero] at h6
          refine h6.congr fun i => ?_
          have h7 := probReal_compl_eq_one_sub (μ := μ)
            (S₁.measurableSet_exitTime_ne_top (T * A₀ * T') ε (i + k₀))
          rw [Function.comp_apply, ← h7]
          congr 1
          ext ω
          simp
        have h8 := (ENNReal.continuous_ofReal.tendsto 1).comp h5
        rw [ENNReal.ofReal_one] at h8
        refine h8.congr fun i => ?_
        exact ofReal_measureReal
      covariance := fun k w => C.moment k w
      covariance_split := fun k ω => by
        rw [add_zero, add_sub_cancel]
      posDef := hΓ
      tendsto_D₁ := by
        filter_upwards [C.tendsto_cov] with ω hω _
        have h := hω.sub_const (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ)
        rwa [sub_self] at h
      tendsto_D₂ := fun i => by
        simp only [sum_const_zero, norm_zero, integral_zero, mul_zero]
        exact tendsto_const_nhds
      adapted_remainder := fun n => by
        simp only [add_zero, Nat.add_sub_cancel]
        exact (S.stronglyMeasurable_gap A₀ n).mono (ℱ.mono n.le_succ)
      remainder₁ := fun i => by
        obtain ⟨c, hcb⟩ := S.sqrt_mul_integral_gap_le ha hT'T A₀ (ε := ε) hρ (N := i + k₀)
          fun k hk ω => (hcon k ((Nat.le_add_left _ _).trans hk)).2 _
            (S₁.norm_stoppedDrift_sub_le (T * A₀ * T') hε0.le hk ω)
        refine ⟨fun _ _ => 1, fun n => {ω | S₁.exitTime (T * A₀ * T') ε (i + k₀) ω = ⊤}.indicator
          fun ω => (√(a + ((n + 1 : ℕ) : ℝ))⁻¹)⁻¹ • (A₀ - S.drift n ω) (S.state n ω),
          .of_forall fun ω => ⟨1, fun n => by rw [abs_one]⟩, fun n => ?_, ?_, fun n ω hω => ?_⟩
        · have h : Integrable (fun ω => (√(a + ((n + 1 : ℕ) : ℝ))⁻¹)⁻¹ •
              (A₀ - S.drift n ω) (S.state n ω)) μ :=
            ((S.memLp_gap A₀ n 1).integrable le_rfl).smul (√(a + ((n + 1 : ℕ) : ℝ))⁻¹)⁻¹
          exact h.indicator (hB'm i)
        · have hgap := ((S₁.stopped (T * A₀ * T') ε (i + k₀)).tendsto_driftGap
            (hlim₁.mono fun ω hω => S₁.tendsto_stoppedDrift ε (i + k₀) hω)).const_mul c
          rw [mul_zero] at hgap
          refine squeeze_zero' (.of_forall fun n => integral_nonneg fun ω => norm_nonneg _) ?_ hgap
          filter_upwards [eventually_ge_atTop 1] with n hn
          refine le_trans (le_of_eq ?_) (hcb n hn)
          have e4 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by
            push_cast
            ring
          simp only [norm_indicator_eq_indicator_norm]
          rw [integral_indicator (hB'm i), ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun ω => ?_)
          simp only
          rw [e4, norm_smul, Real.sqrt_inv, inv_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        · refine Eq.trans ?_ (one_smul ℝ _).symm
          exact (Set.indicator_of_mem hω fun ω => (√(a + ((n + 1 : ℕ) : ℝ))⁻¹)⁻¹ •
            (A₀ - S.drift n ω) (S.state n ω)).symm
      remainder₂ := fun i => by
        refine ⟨fun _ _ => 1, fun _ _ => 0, .of_forall fun ω => ⟨1, fun n => by rw [abs_one]⟩,
          fun n => integrable_zero _ _ _, ?_, fun n ω _ => ?_⟩
        · simp only [norm_zero, integral_zero]
          exact tendsto_const_nhds
        · rw [sum_const_zero, smul_zero, smul_zero]
      steps_pos := fun k => by positivity
      steps_diverge := not_summable_step ha
      steps_square := summable_step_sq ha
      steps_ratio := tendsto_log_step_ratio ha
      gain := by
        rw [div_lt_one (by linarith [show (0 : ℝ) < 2⁻¹ by norm_num])]
        linarith [show (2 : ℝ)⁻¹ * 2 = 1 by norm_num] }

end Scheme

end CovarianceLoss.LocalizedSampling
