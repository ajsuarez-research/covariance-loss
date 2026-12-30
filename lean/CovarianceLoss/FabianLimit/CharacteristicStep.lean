import CovarianceLoss.FabianLimit.Recursion
import CovarianceLoss.GaussianInterval.LindebergRows
import CovarianceLoss.GaussianInterval.MartingaleCLT
import CovarianceLoss.GaussianInterval.MomentConvergence



















namespace CovarianceLoss.FabianLimit

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped Topology RealInnerProductSpace

 
theorem norm_cexp_remainder_le_min (x : ℝ) :
    ‖Complex.exp (x * Complex.I) - 1 - x * Complex.I + (x : ℂ) ^ 2 / 2‖ ≤
      4 * (x ^ 2 * min 1 |x|) := by
  rcases le_total 1 |x| with h | h
  · rw [min_eq_left h, mul_one]
    exact norm_cexp_sub_quadratic_le_sq x
  · rw [min_eq_right h, ← sq_abs x, ← pow_succ]
    exact norm_cexp_sub_quadratic_le x



theorem abs_exp_step_le {q s r γ : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s) (hr : 0 ≤ r) (hγ : 0 ≤ γ)
    (hγs : γ / 2 * s ≤ 1) :
    |Real.exp (-(q / 2)) - (1 - γ / 2 * s) * Real.exp (-((q - γ * s + γ ^ 2 * r) / 2))| ≤
      γ ^ 2 * (s ^ 2 / 4 + r / 2) := by
  set x : ℝ := γ / 2 * s with hx
  set δ : ℝ := γ ^ 2 * r / 2 with hδ
  have hx0 : 0 ≤ x := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  have h1 : Real.exp (-((q - γ * s + γ ^ 2 * r) / 2)) =
      Real.exp (-(q / 2)) * (Real.exp x * Real.exp (-δ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hx, hδ]
    ring
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg x) (Real.exp_pos x).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have h3 : 1 - x ^ 2 ≤ (1 - x) * Real.exp x := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (show 0 ≤ 1 - x by linarith)
    nlinarith
  have h4 : 1 - δ ≤ Real.exp (-δ) := Real.one_sub_le_exp_neg δ
  have h5 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h6 : 0 ≤ (1 - x) * Real.exp x := mul_nonneg (by linarith) (Real.exp_pos x).le
  have h7 : (1 - x) * Real.exp x * Real.exp (-δ) ≤ 1 := by
    have := mul_le_mul h2 h5 (Real.exp_pos _).le zero_le_one
    rwa [one_mul] at this
  have h8 : 1 - (x ^ 2 + δ) ≤ (1 - x) * Real.exp x * Real.exp (-δ) := by
    have h9 := mul_le_mul_of_nonneg_left h4 h6
    nlinarith [mul_le_mul_of_nonneg_right h2 hδ0]
  have h9 : Real.exp (-(q / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h10 : Real.exp (-(q / 2)) - (1 - x) * Real.exp (-((q - γ * s + γ ^ 2 * r) / 2)) =
      Real.exp (-(q / 2)) * (1 - (1 - x) * Real.exp x * Real.exp (-δ)) := by
    rw [h1]
    ring
  rw [h10, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (by linarith)]
  calc Real.exp (-(q / 2)) * (1 - (1 - x) * Real.exp x * Real.exp (-δ))
      ≤ 1 * (x ^ 2 + δ) := mul_le_mul h9 (by linarith) (by linarith) zero_le_one
    _ = γ ^ 2 * (s ^ 2 / 4 + r / 2) := by
      rw [hx, hδ]
      ring

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

theorem integrable_sq_mul_min {y : Ω → ℝ} (hy : MemLp y 2 μ) (δ : ℝ) :
    Integrable (fun ω => y ω ^ 2 * min 1 |δ * y ω|) μ := by
  have hc : Continuous fun x : ℝ => x ^ 2 * min 1 |δ * x| := by fun_prop
  refine hy.integrable_sq.mono' (hc.comp_aestronglyMeasurable hy.aestronglyMeasurable)
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (le_min zero_le_one (abs_nonneg _)))]
  exact mul_le_of_le_one_right (sq_nonneg _) (min_le_left _ _)

 
theorem integrable_norm_sq_mul_min {E : Type*} [NormedAddCommGroup E] {ξ : Ω → E}
    (hξ : MemLp ξ 2 μ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ω => ‖ξ ω‖ ^ 2 * min 1 (r * ‖ξ ω‖)) μ := by
  have hc : Continuous fun x : E => ‖x‖ ^ 2 * min 1 (r * ‖x‖) := by fun_prop
  refine hξ.norm.integrable_sq.mono' (hc.comp_aestronglyMeasurable hξ.aestronglyMeasurable)
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (le_min zero_le_one (by positivity)))]
  exact mul_le_of_le_one_right (sq_nonneg _) (min_le_left _ _)




theorem negligibleForcing_truncated {E : Type*} [NormedAddCommGroup E] {γ : ℕ → ℝ}
    {ξ : ℕ → Ω → E} {K : ℝ}
    (hγ : ∀ n, 0 ≤ γ n) (hξ : ∀ n, MemLp (ξ n) 2 μ) (hK : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ K)
    (hL : ∀ r > 0, NegligibleForcing γ fun n =>
      ∫ ω in {ω | r ≤ γ n * ‖ξ n ω‖ ^ 2}, ‖ξ n ω‖ ^ 2 ∂μ) {R : ℝ} (hR : 0 ≤ R) :
    NegligibleForcing γ fun n => ∫ ω, ‖ξ n ω‖ ^ 2 * min 1 (√(γ n) * R * ‖ξ n ω‖) ∂μ := by
  have hK0 : 0 ≤ K := (integral_nonneg fun ω => sq_nonneg _).trans (hK 0)
  refine NegligibleForcing.of_forall_le (fun n => integral_nonneg fun ω =>
    mul_nonneg (sq_nonneg _) (le_min zero_le_one (by positivity))) fun ε hε => ?_
  set q : ℝ := ε / (R * K + 1) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨_, hL (q ^ 2) (by positivity), fun n => ?_⟩
  have hi : Integrable (fun ω => ‖ξ n ω‖ ^ 2) μ := (hξ n).norm.integrable_sq
  have hms : NullMeasurableSet {ω | q ^ 2 ≤ γ n * ‖ξ n ω‖ ^ 2} μ :=
    nullMeasurableSet_le aemeasurable_const
      (((hξ n).aestronglyMeasurable.norm.aemeasurable.pow_const 2).const_mul (γ n))
  have hle (ω : Ω) : ‖ξ n ω‖ ^ 2 * min 1 (√(γ n) * R * ‖ξ n ω‖) ≤ q * R * ‖ξ n ω‖ ^ 2 +
      {ω | q ^ 2 ≤ γ n * ‖ξ n ω‖ ^ 2}.indicator (fun ω => ‖ξ n ω‖ ^ 2) ω := by
    by_cases h : ω ∈ {ω | q ^ 2 ≤ γ n * ‖ξ n ω‖ ^ 2}
    · rw [Set.indicator_of_mem h]
      have h1 := mul_le_of_le_one_right (sq_nonneg ‖ξ n ω‖)
        (min_le_left 1 (√(γ n) * R * ‖ξ n ω‖))
      have h2 : 0 ≤ q * R * ‖ξ n ω‖ ^ 2 := by positivity
      linarith
    · rw [Set.indicator_of_notMem h, add_zero, mul_comm]
      refine mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) (sq_nonneg _)
      have h1 : √(γ n) * ‖ξ n ω‖ ≤ q := by
        refine le_of_lt (lt_of_pow_lt_pow_left₀ 2 hq0.le ?_)
        rw [mul_pow, Real.sq_sqrt (hγ n)]
        exact not_le.1 h
      calc √(γ n) * R * ‖ξ n ω‖ = √(γ n) * ‖ξ n ω‖ * R := by ring
        _ ≤ q * R := mul_le_mul_of_nonneg_right h1 hR
  have hi1 := integrable_norm_sq_mul_min (hξ n) (mul_nonneg (Real.sqrt_nonneg (γ n)) hR)
  have hi2 : Integrable ({ω | q ^ 2 ≤ γ n * ‖ξ n ω‖ ^ 2}.indicator fun ω => ‖ξ n ω‖ ^ 2) μ :=
    hi.indicator₀ hms
  calc ∫ ω, ‖ξ n ω‖ ^ 2 * min 1 (√(γ n) * R * ‖ξ n ω‖) ∂μ
      ≤ ∫ ω, (q * R * ‖ξ n ω‖ ^ 2 +
          {ω | q ^ 2 ≤ γ n * ‖ξ n ω‖ ^ 2}.indicator (fun ω => ‖ξ n ω‖ ^ 2) ω) ∂μ :=
        integral_mono hi1 ((hi.const_mul _).add hi2) hle
    _ = q * R * ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ +
          ∫ ω in {ω | q ^ 2 ≤ γ n * ‖ξ n ω‖ ^ 2}, ‖ξ n ω‖ ^ 2 ∂μ := by
        rw [integral_add (hi.const_mul _) hi2, integral_const_mul, integral_indicator₀ hms]
    _ ≤ _ := by
      refine add_le_add_left ?_ _
      have h1 := mul_le_mul_of_nonneg_left (hK n) (mul_nonneg hq0.le hR)
      refine h1.trans ?_
      have h2 : q * (R * K + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith

variable [IsProbabilityMeasure μ]

theorem integrable_cexp_mul_I {a : Ω → ℝ} (ha : AEStronglyMeasurable a μ) :
    Integrable (fun ω => Complex.exp ((a ω : ℂ) * Complex.I)) μ := by
  have hc : Continuous fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I) := by fun_prop
  exact Integrable.of_bound (hc.comp_aestronglyMeasurable ha) 1
    (.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le)

omit [IsProbabilityMeasure μ] in
 
theorem integral_sub_eq_of_decomposition {E G p₁ p₂ p₃ ρ : Ω → ℂ} {c : ℂ}
    (h : ∀ ω, ρ ω = E ω - c * G ω - p₁ ω + p₂ ω + p₃ ω) (hE : Integrable E μ)
    (hG : Integrable G μ) (h1 : Integrable p₁ μ) (h2 : Integrable p₂ μ) (h3 : Integrable p₃ μ)
    (z1 : ∫ ω, p₁ ω ∂μ = 0) (z2 : ∫ ω, p₂ ω ∂μ = 0) :
    ∫ ω, E ω ∂μ - c * ∫ ω, G ω ∂μ = ∫ ω, ρ ω ∂μ - ∫ ω, p₃ ω ∂μ := by
  have i1 : Integrable (fun ω => E ω - c * G ω) μ := hE.sub (hG.const_mul c)
  have i2 : Integrable (fun ω => E ω - c * G ω - p₁ ω) μ := i1.sub h1
  have i3 : Integrable (fun ω => E ω - c * G ω - p₁ ω + p₂ ω) μ := i2.add h2
  rw [integral_congr_ae (.of_forall h), integral_add i3 h3, integral_add i2 h2, integral_sub i1 h1,
    integral_sub hE (hG.const_mul c), integral_const_mul, z1, z2]
  ring





theorem norm_integral_cexp_step_le {m : MeasurableSpace Ω} (hm : m ≤ m₀) {a y : Ω → ℝ}
    (ha : StronglyMeasurable[m] a) (hy : MemLp y 2 μ) (h0 : μ[y | m] =ᵐ[μ] 0) (δ s : ℝ) :
    ‖∫ ω, Complex.exp (((a ω + δ * y ω : ℝ) : ℂ) * Complex.I) ∂μ -
        ((1 - δ ^ 2 / 2 * s : ℝ) : ℂ) * ∫ ω, Complex.exp ((a ω : ℂ) * Complex.I) ∂μ‖ ≤
      δ ^ 2 / 2 * ∫ ω, |(μ[fun ω => y ω ^ 2 | m]) ω - s| ∂μ +
        4 * δ ^ 2 * ∫ ω, y ω ^ 2 * min 1 |δ * y ω| ∂μ := by
  set G : Ω → ℂ := fun ω => Complex.exp ((a ω : ℂ) * Complex.I) with hGdef
  have hc : Continuous fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I) := by fun_prop
  have hGm : StronglyMeasurable[m] G := hc.comp_stronglyMeasurable ha
  have hG1 (ω : Ω) : ‖G ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have ha' : AEStronglyMeasurable[m₀] a μ := (ha.mono hm).aestronglyMeasurable
  have hGi : Integrable G μ := integrable_cexp_mul_I ha'
  set v : Ω → ℝ := μ[fun ω => y ω ^ 2 | m] with hv
  have hy2 : Integrable (fun ω => y ω ^ 2) μ := hy.integrable_sq
  have hvi : Integrable v μ := integrable_condExp
  have h4 : μ[fun ω => y ω ^ 2 - v ω | m] =ᵐ[μ] 0 := by
    have h5 : μ[v | m] = v := condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp hvi
    filter_upwards [condExp_sub hy2 hvi m] with ω h6
    refine h6.trans ?_
    rw [Pi.sub_apply, h5, sub_self, Pi.zero_apply]
  set E : Ω → ℂ := fun ω => Complex.exp (((a ω + δ * y ω : ℝ) : ℂ) * Complex.I)
  set c : ℂ := ((1 - δ ^ 2 / 2 * s : ℝ) : ℂ) with hcdef
  set C : ℂ := ((δ ^ 2 / 2 : ℝ) : ℂ) with hCdef
  have hC1 (ω : Ω) : ‖C * G ω‖ = δ ^ 2 / 2 := by
    rw [norm_mul, hG1, mul_one, hCdef, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨hi1, hz1⟩ := integral_smul_eq_zero_of_condExp hm (η := y)
    (hGm.const_mul ((δ : ℂ) * Complex.I)) (C := |δ|)
    (.of_forall fun ω => by simp [hG1]) (hy.integrable one_le_two) h0
  obtain ⟨hi2, hz2⟩ := integral_smul_eq_zero_of_condExp hm (η := fun ω => y ω ^ 2 - v ω)
    (hGm.const_mul C) (.of_forall fun ω => (hC1 ω).le) (hy2.sub hvi) h4
  have hE : Integrable E μ :=
    integrable_cexp_mul_I (ha'.add (hy.aestronglyMeasurable.const_mul δ))
  have hd : Integrable (fun ω => (v ω - s) • (C * G ω)) μ :=
    (hvi.sub (integrable_const s)).smul_bdd _ ((hGm.mono hm).const_mul _).aestronglyMeasurable
      (.of_forall fun ω => (hC1 ω).le)
  set ρ : Ω → ℂ := fun ω => G ω * (Complex.exp (((δ * y ω : ℝ) : ℂ) * Complex.I) - 1 -
    ((δ * y ω : ℝ) : ℂ) * Complex.I + ((δ * y ω : ℝ) : ℂ) ^ 2 / 2) with hρ
  have he (ω : Ω) : E ω = G ω * Complex.exp (((δ * y ω : ℝ) : ℂ) * Complex.I) := by
    change Complex.exp (((a ω + δ * y ω : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a ω : ℂ) * Complex.I) * Complex.exp (((δ * y ω : ℝ) : ℂ) * Complex.I)
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  have hρe (ω : Ω) : ρ ω = E ω - c * G ω - y ω • ((δ : ℂ) * Complex.I * G ω) +
      (y ω ^ 2 - v ω) • (C * G ω) + (v ω - s) • (C * G ω) := by
    rw [he ω, hρ, hcdef, hCdef]
    simp only [Complex.real_smul]
    push_cast
    ring
  have hint : ∫ ω, E ω ∂μ - c * ∫ ω, G ω ∂μ =
      ∫ ω, ρ ω ∂μ - ∫ ω, (v ω - s) • (C * G ω) ∂μ :=
    integral_sub_eq_of_decomposition hρe hE hGi hi1 hi2 hd hz1 hz2
  have hb1 : ‖∫ ω, ρ ω ∂μ‖ ≤ 4 * δ ^ 2 * ∫ ω, y ω ^ 2 * min 1 |δ * y ω| ∂μ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_sq_mul_min hy δ).const_mul _)
      (.of_forall fun ω => ?_)
    rw [hρ, norm_mul, hG1, one_mul]
    refine (norm_cexp_remainder_le_min _).trans_eq ?_
    ring
  have hb2 : ‖∫ ω, (v ω - s) • (C * G ω) ∂μ‖ ≤ δ ^ 2 / 2 * ∫ ω, |v ω - s| ∂μ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hvi.sub (integrable_const s)).abs.const_mul _)
      (.of_forall fun ω => ?_)
    rw [norm_smul, hC1, Real.norm_eq_abs, mul_comm]
  rw [hint]
  exact (norm_sub_le _ _).trans (by linarith)

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [IsProbabilityMeasure μ] in
 
theorem condExp_inner_eq_zero {m : MeasurableSpace Ω} {ξ : Ω → H} (hξ : Integrable ξ μ)
    (h0 : μ[ξ | m] =ᵐ[μ] 0) (u : H) : μ[fun ω => ⟪u, ξ ω⟫ | m] =ᵐ[μ] 0 := by
  filter_upwards [(innerSL ℝ u).comp_condExp_comm hξ (m := m), h0] with ω h1 h2
  have h3 : (μ[fun ω => ⟪u, ξ ω⟫ | m]) ω = innerSL ℝ u ((μ[ξ | m]) ω) := h1.symm
  rw [h3, h2]
  simp




theorem norm_integral_cexp_inner_step_le {m : MeasurableSpace Ω} (hm : m ≤ m₀) {Z ξ : Ω → H}
    {D : Ω → H →L[ℝ] H} {B : H →L[ℝ] H} (hZ : StronglyMeasurable[m] Z)
    (hD : StronglyMeasurable[m] D) (hξ : MemLp ξ 2 μ) (h0 : μ[ξ | m] =ᵐ[μ] 0)
    (hi : Integrable (fun ω => ‖D ω - B‖ * ‖Z ω‖) μ) {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (hγs : γ / 2 * s ≤ 1) (u : H) :
    ‖∫ ω, Complex.exp ((⟪u, Z ω - γ • D ω (Z ω) + √γ • ξ ω⟫ : ℂ) * Complex.I) ∂μ -
        ((1 - γ / 2 * s : ℝ) : ℂ) *
          ∫ ω, Complex.exp ((⟪u - γ • ContinuousLinearMap.adjoint B u, Z ω⟫ : ℂ) *
            Complex.I) ∂μ‖ ≤
      γ * ‖u‖ * ∫ ω, ‖D ω - B‖ * ‖Z ω‖ ∂μ +
        (γ / 2 * ∫ ω, |(μ[fun ω => ⟪u, ξ ω⟫ ^ 2 | m]) ω - s| ∂μ +
          4 * γ * ∫ ω, ⟪u, ξ ω⟫ ^ 2 * min 1 |√γ * ⟪u, ξ ω⟫| ∂μ) := by
  set a : Ω → ℝ := fun ω => ⟪u, Z ω - γ • D ω (Z ω)⟫ with hadef
  set b : Ω → ℝ := fun ω => ⟪u - γ • ContinuousLinearMap.adjoint B u, Z ω⟫ with hbdef
  have hDZ : StronglyMeasurable[m] fun ω => D ω (Z ω) := by
    have hc : Continuous fun p : (H →L[ℝ] H) × H => p.1 p.2 :=
      isBoundedBilinearMap_apply.continuous
    exact hc.comp_stronglyMeasurable (hD.prodMk hZ)
  have ha : StronglyMeasurable[m] a :=
    (innerSL ℝ u).continuous.comp_stronglyMeasurable (hZ.sub (hDZ.const_smul γ))
  have hb : StronglyMeasurable[m] b :=
    (innerSL ℝ (u - γ • ContinuousLinearMap.adjoint B u)).continuous.comp_stronglyMeasurable hZ
  have hy : MemLp (fun ω => ⟪u, ξ ω⟫) 2 μ := hξ.const_inner u
  have h1 := norm_integral_cexp_step_le hm ha hy
    (condExp_inner_eq_zero (hξ.integrable one_le_two) h0 u) (√γ) s
  rw [Real.sq_sqrt hγ] at h1
  have h2 : ‖∫ ω, Complex.exp ((a ω : ℂ) * Complex.I) ∂μ -
      ∫ ω, Complex.exp ((b ω : ℂ) * Complex.I) ∂μ‖ ≤ γ * ‖u‖ * ∫ ω, ‖D ω - B‖ * ‖Z ω‖ ∂μ := by
    rw [← integral_sub (integrable_cexp_mul_I (ha.mono hm).aestronglyMeasurable)
      (integrable_cexp_mul_I (hb.mono hm).aestronglyMeasurable), ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun ω => ?_)
    refine (norm_cexp_sub_cexp_le _ _).trans ?_
    have e0 : (D ω - B) (Z ω) = D ω (Z ω) - B (Z ω) := by simp
    have e : a ω - b ω = -(γ * ⟪u, (D ω - B) (Z ω)⟫) := by
      simp only [hadef, hbdef, e0, inner_sub_right, inner_sub_left, real_inner_smul_left,
        real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left]
      ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg hγ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) hγ
    exact mul_le_mul_of_nonneg_left ((D ω - B).le_opNorm _) (norm_nonneg _)
  have h3 : ‖((1 - γ / 2 * s : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [mul_nonneg hγ hs]
  have h4 : ∀ ω, (⟪u, Z ω - γ • D ω (Z ω) + √γ • ξ ω⟫ : ℝ) = a ω + √γ * ⟪u, ξ ω⟫ := fun ω => by
    rw [inner_add_right, real_inner_smul_right]
  simp_rw [h4]
  calc _ = ‖(∫ ω, Complex.exp (((a ω + √γ * ⟪u, ξ ω⟫ : ℝ) : ℂ) * Complex.I) ∂μ -
        ((1 - γ / 2 * s : ℝ) : ℂ) * ∫ ω, Complex.exp ((a ω : ℂ) * Complex.I) ∂μ) +
        ((1 - γ / 2 * s : ℝ) : ℂ) * (∫ ω, Complex.exp ((a ω : ℂ) * Complex.I) ∂μ -
          ∫ ω, Complex.exp ((b ω : ℂ) * Complex.I) ∂μ)‖ := by
        congr 1
        ring
    _ ≤ _ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, add_comm]
      refine add_le_add ?_ h1
      calc _ ≤ 1 * ‖∫ ω, Complex.exp ((a ω : ℂ) * Complex.I) ∂μ -
            ∫ ω, Complex.exp ((b ω : ℂ) * Complex.I) ∂μ‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ ≤ _ := by rwa [one_mul]

omit [IsProbabilityMeasure μ] [CompleteSpace H] in
 
theorem integral_inner_sq_mul_min_le {ξ : Ω → H} (hξ : MemLp ξ 2 μ) {r R : ℝ} (hr : 0 ≤ r)
    {u : H} (hu : ‖u‖ ≤ R) :
    ∫ ω, ⟪u, ξ ω⟫ ^ 2 * min 1 |r * ⟪u, ξ ω⟫| ∂μ ≤
      ‖u‖ ^ 2 * ∫ ω, ‖ξ ω‖ ^ 2 * min 1 (r * R * ‖ξ ω‖) ∂μ := by
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  rw [← integral_const_mul]
  refine integral_mono (integrable_sq_mul_min (hξ.const_inner u) r)
    ((integrable_norm_sq_mul_min hξ (mul_nonneg hr hR)).const_mul _) fun ω => ?_
  have h1 : |⟪u, ξ ω⟫| ≤ ‖u‖ * ‖ξ ω‖ := abs_real_inner_le_norm _ _
  have h2 : ⟪u, ξ ω⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖ξ ω‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : |r * ⟪u, ξ ω⟫| ≤ r * R * ‖ξ ω‖ := by
    rw [abs_mul, abs_of_nonneg hr, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) hr
  calc ⟪u, ξ ω⟫ ^ 2 * min 1 |r * ⟪u, ξ ω⟫|
      ≤ (‖u‖ ^ 2 * ‖ξ ω‖ ^ 2) * min 1 (r * R * ‖ξ ω‖) :=
        mul_le_mul h2 (min_le_min_left _ h3) (le_min zero_le_one (abs_nonneg _)) (by positivity)
    _ = ‖u‖ ^ 2 * (‖ξ ω‖ ^ 2 * min 1 (r * R * ‖ξ ω‖)) := by ring

end Hilbert

end CovarianceLoss.FabianLimit
