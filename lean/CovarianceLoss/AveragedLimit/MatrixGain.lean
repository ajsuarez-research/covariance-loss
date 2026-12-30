import CovarianceLoss.AveragedLimit.SecondMoments
import CovarianceLoss.ExternalLimit.Conjugation
import CovarianceLoss.FabianLimit.CharacteristicStep


















namespace CovarianceLoss.AveragedLimit

open MeasureTheory ProbabilityTheory Filter Finset Matrix CovarianceLoss.CovarianceOrder
open CovarianceLoss.ExternalLimit
open CovarianceLoss.GaussianInterval (integrable_inner_of_memLp)
open scoped Topology RealInnerProductSpace

section Sequences



theorem eq_zero_of_tendsto_mul_sub {a : ℕ → ℝ} {v l : ℝ} (ha : Tendsto a atTop (𝓝 v))
    (h : Tendsto (fun n : ℕ => (n : ℝ) * (a (n + 1) - a n)) atTop (𝓝 l)) : l = 0 := by
  have e (n : ℕ) : ∑ i ∈ range n, (i : ℝ) * (a (i + 1) - a i) =
      n * a n - ∑ i ∈ range n, a (i + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ]
      push_cast
      ring
  have h2 : Tendsto (fun n : ℕ => a n - (n : ℝ)⁻¹ * ∑ i ∈ range n, a (i + 1)) atTop
      (𝓝 (v - v)) := ha.sub ((ha.comp (tendsto_add_atTop_nat 1)).cesaro)
  rw [sub_self] at h2
  refine tendsto_nhds_unique (h.cesaro.congr' ?_) h2
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [e]
  field_simp

end Sequences

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {B G V S T T' : H →L[ℝ] H} {P C : ℕ → H →L[ℝ] H} {ρ : ℝ}




theorem tendsto_smul_of_coercive (hρ : 1 / 2 < ρ) (hB : ∀ x, ρ * ‖x‖ ^ 2 ≤ ⟪x, B x⟫)
    (hV : B * V + V * star B - V = S) (hC : Tendsto C atTop (𝓝 S))
    (hP : ∀ n : ℕ, P (n + 1) =
      (1 - ((n : ℝ) + 1)⁻¹ • B) * P n * star (1 - ((n : ℝ) + 1)⁻¹ • B) +
        (((n : ℝ) + 1)⁻¹) ^ 2 • C n) :
    Tendsto (fun n : ℕ => (n : ℝ) • P n) atTop (𝓝 V) := by
  set C' : ℕ → H →L[ℝ] H := fun n => if n = 0 then P 1 else C n with hC'
  have hsum (n : ℕ) : P (n + 1) = covSum B C' 0 (n + 1) := by
    induction n with
    | zero =>
      rw [covSum_succ B C' le_rfl, covSum_of_le B C' le_rfl]
      simp [hC']
    | succ n ih =>
      rw [covSum_succ B C' (Nat.zero_le _), ← ih, hP]
      simp [hC']
  have hlim : Tendsto C' atTop (𝓝 S) := by
    refine hC.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [hC', hn]
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  set r : ℝ := (ρ + 1 / 2) / 2 with hr
  have hr1 : 1 / 2 < r := by linarith
  have h1 : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ * ‖B‖ ^ 2 ≤ 2 * (ρ - r) := by
    have h2 := h0.mul_const (‖B‖ ^ 2)
    rw [zero_mul] at h2
    exact h2.eventually_le_const (by linarith)
  have h2 : ∀ᶠ n : ℕ in atTop, r * ((n : ℝ) + 1)⁻¹ ≤ 1 := by
    have h3 := h0.const_mul r
    rw [mul_zero] at h3
    exact h3.eventually_le_const one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  have h3 := tendsto_scaled_covSum (N := 0) (n₁ := max N (startTime r)) hr1 hV (le_max_right _ _)
    (Nat.zero_le _) (fun n hn => ExternalLimit.norm_one_sub_smul_le hB le_rfl (by positivity)
      (hN n ((le_max_left _ _).trans hn)).1 (hN n ((le_max_left _ _).trans hn)).2) hlim
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add, hsum k]



theorem tendsto_smul_of_conj (hρ : 1 / 2 < ρ) (hTT' : T * T' = 1)
    (hG : ∀ x, ρ * ‖x‖ ^ 2 ≤ ⟪x, (T' * G * T) x⟫) (hV : G * V + V * star G - V = S)
    (hC : Tendsto C atTop (𝓝 S))
    (hP : ∀ n : ℕ, P (n + 1) =
      (1 - ((n : ℝ) + 1)⁻¹ • G) * P n * star (1 - ((n : ℝ) + 1)⁻¹ • G) +
        (((n : ℝ) + 1)⁻¹) ^ 2 • C n) :
    Tendsto (fun n : ℕ => (n : ℝ) • P n) atTop (𝓝 V) := by
  have hs1 : star T' * star T = 1 := by rw [← star_mul, hTT', star_one]
  have hc1 (Y : H →L[ℝ] H) : T * (T' * Y) = Y := by rw [← mul_assoc, hTT', one_mul]
  have hc2 (Y : H →L[ℝ] H) : star T' * (star T * Y) = Y := by rw [← mul_assoc, hs1, one_mul]
  have h1 := tendsto_smul_of_coercive (B := T' * G * T) (V := T' * V * star T')
    (S := T' * S * star T') (P := fun n => T' * P n * star T')
    (C := fun n => T' * C n * star T') hρ hG ?_
    ((tendsto_const_nhds.mul hC).mul tendsto_const_nhds) fun n => ?_
  · have h2 := (tendsto_const_nhds (x := T)).mul (h1.mul (tendsto_const_nhds (x := star T)))
    have e (Y : H →L[ℝ] H) : T * (T' * Y * star T' * star T) = Y := by
      simp only [mul_assoc, hs1, mul_one, hc1]
    rw [e] at h2
    refine h2.congr fun n => ?_
    rw [smul_mul_assoc, mul_smul_comm, e]
  · rw [← hV]
    simp only [star_mul, mul_assoc, hc1, hc2, mul_add, add_mul, mul_sub, sub_mul]
  · simp only [hP n, star_sub, star_one, star_smul, star_trivial, star_mul, sub_mul, mul_sub,
      one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, hc1, hc2, mul_add, add_mul]

omit [CompleteSpace H] in
theorem stronglyMeasurable_map_add {Ω : Type*} {m₁ : MeasurableSpace Ω} (K L : H →L[ℝ] H) (r : ℝ)
    {f g : Ω → H} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable fun ω => K (f ω) + r • L (g ω) :=
  (K.continuous.comp_stronglyMeasurable hf).add
    ((L.continuous.comp_stronglyMeasurable hg).const_smul r)

omit [CompleteSpace H] in
theorem memLp_map_add {Ω : Type*} {m₁ : MeasurableSpace Ω} {μ : Measure Ω} (K L : H →L[ℝ] H)
    (r : ℝ) {f g : Ω → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun ω => K (f ω) + r • L (g ω)) 2 μ :=
  (K.comp_memLp' hf).add ((L.comp_memLp' hg).const_smul r)

end Operators

section Recursion

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {m : Type*} [Fintype m]
  [DecidableEq m] {𝒢 : Filtration ℕ m₀} {A G Γ V : Matrix m m ℝ}
  {x ξ : ℕ → Ω → EuclideanSpace ℝ m}



structure MatrixGainRecursion (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (G A : Matrix m m ℝ)
    (x ξ : ℕ → Ω → EuclideanSpace ℝ m) : Prop where
  measurable_start : StronglyMeasurable[𝒢 0] (x 0)
  memLp_start : MemLp (x 0) 2 μ
  measurable_noise : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (ξ n)
  memLp_noise : ∀ n, MemLp (ξ n) 2 μ
  centred : ∀ n, μ[ξ n | 𝒢 n] =ᵐ[μ] 0
  step : ∀ n ω, x (n + 1) ω = x n ω + ((n : ℝ) + 1)⁻¹ • toEuclideanCLM (n := m) (𝕜 := ℝ) G
    (ξ n ω - toEuclideanCLM (n := m) (𝕜 := ℝ) A (x n ω))

theorem inner_toLp_toEuclideanCLM (u : m → ℝ) (C : Matrix m m ℝ) (y : EuclideanSpace ℝ m) :
    ⟪WithLp.toLp 2 u, toEuclideanCLM (n := m) (𝕜 := ℝ) C y⟫ = ⟪WithLp.toLp 2 (Cᵀ *ᵥ u), y⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    ← toEuclideanCLM_transpose]
  rfl

omit [DecidableEq m] in
 
theorem posSemidef_of_tendsto {M : ℕ → Matrix m m ℝ} {L : Matrix m m ℝ}
    (hM : ∀ n, (M n).PosSemidef) (h : Tendsto M atTop (𝓝 L)) : L.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
  · have h1 : Tendsto (fun n => (M n)ᴴ) atTop (𝓝 Lᴴ) :=
      (continuous_id.matrix_conjTranspose.tendsto L).comp h
    exact tendsto_nhds_unique (h1.congr fun n => (hM n).isHermitian) h
  · have h1 : Continuous fun X : Matrix m m ℝ => star u ⬝ᵥ X *ᵥ u := by fun_prop
    exact ge_of_tendsto' ((h1.tendsto L).comp h) fun n => (hM n).dotProduct_mulVec_nonneg u

namespace MatrixGainRecursion

theorem step' (h : MatrixGainRecursion μ 𝒢 G A x ξ) (n : ℕ) (ω : Ω) :
    x (n + 1) ω = toEuclideanCLM (n := m) (𝕜 := ℝ) (1 - ((n : ℝ) + 1)⁻¹ • (G * A)) (x n ω) +
      ((n : ℝ) + 1)⁻¹ • toEuclideanCLM (n := m) (𝕜 := ℝ) G (ξ n ω) := by
  have e : toEuclideanCLM (n := m) (𝕜 := ℝ) (1 - ((n : ℝ) + 1)⁻¹ • (G * A)) =
      1 - ((n : ℝ) + 1)⁻¹ • (toEuclideanCLM (n := m) (𝕜 := ℝ) G *
        toEuclideanCLM (n := m) (𝕜 := ℝ) A) := by
    rw [map_sub, map_one, map_smul, map_mul]
  rw [h.step, e, map_sub (toEuclideanCLM (n := m) (𝕜 := ℝ) G), smul_sub]
  change _ = x n ω - ((n : ℝ) + 1)⁻¹ • toEuclideanCLM (n := m) (𝕜 := ℝ) G
    (toEuclideanCLM (n := m) (𝕜 := ℝ) A (x n ω)) + _
  abel

theorem stronglyMeasurable (h : MatrixGainRecursion μ 𝒢 G A x ξ) (n : ℕ) :
    StronglyMeasurable[𝒢 n] (x n) := by
  induction n with
  | zero => exact h.measurable_start
  | succ n ih =>
    have e : x (n + 1) = _ := funext (h.step' n)
    rw [e]
    exact stronglyMeasurable_map_add _ _ _ (ih.mono (𝒢.mono n.le_succ)) (h.measurable_noise n)

theorem memLp (h : MatrixGainRecursion μ 𝒢 G A x ξ) (n : ℕ) : MemLp (x n) 2 μ := by
  induction n with
  | zero => exact h.memLp_start
  | succ n ih =>
    have e : x (n + 1) = _ := funext (h.step' n)
    rw [e]
    exact memLp_map_add _ _ _ ih (h.memLp_noise n)

variable [IsProbabilityMeasure μ]



theorem secondMoment_succ (h : MatrixGainRecursion μ 𝒢 G A x ξ) (n : ℕ) :
    secondMoment μ (x (n + 1)) =
      (1 - ((n : ℝ) + 1)⁻¹ • (G * A)) * secondMoment μ (x n) *
          (1 - ((n : ℝ) + 1)⁻¹ • (G * A))ᵀ +
        (((n : ℝ) + 1)⁻¹) ^ 2 • (G * secondMoment μ (ξ n) * Gᵀ) := by
  set r : ℝ := ((n : ℝ) + 1)⁻¹
  set C : Matrix m m ℝ := 1 - r • (G * A)
  refine eq_of_quadForm_eq (secondMoment_transpose _) ?_ fun u => ?_
  · simp only [transpose_add, transpose_smul, transpose_mul, transpose_transpose,
      secondMoment_transpose, Matrix.mul_assoc]
  · set a : EuclideanSpace ℝ m := WithLp.toLp 2 (Cᵀ *ᵥ u)
    set b : EuclideanSpace ℝ m := WithLp.toLp 2 (Gᵀ *ᵥ u)
    have ha : MemLp (fun ω => ⟪a, x n ω⟫) 2 μ := (h.memLp n).const_inner a
    have hb : MemLp (fun ω => ⟪b, ξ n ω⟫) 2 μ := (h.memLp_noise n).const_inner b
    have h0 : ∫ ω, ⟪⟪a, x n ω⟫, ⟪b, ξ n ω⟫⟫ ∂μ = 0 :=
      Intervention.integral_inner_eq_zero (𝒢.le n)
        (stronglyMeasurable_const.inner (h.stronglyMeasurable n)) (hb.integrable one_le_two)
        (integrable_inner_of_memLp ha hb) (FabianLimit.condExp_inner_eq_zero
          ((h.memLp_noise n).integrable one_le_two) (h.centred n) b)
    have h1 := integral_norm_add_smul_sq ha hb r
    rw [h0, mul_zero, add_zero] at h1
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at h1
    have e (ω : Ω) : ⟪WithLp.toLp 2 u, x (n + 1) ω⟫ = ⟪a, x n ω⟫ + r * ⟪b, ξ n ω⟫ := by
      rw [h.step', inner_add_right, real_inner_smul_right, inner_toLp_toEuclideanCLM,
        inner_toLp_toEuclideanCLM]
    rw [quadForm_add, quadForm_smul, quadForm_mul_mul_transpose, quadForm_mul_mul_transpose,
      ← quadForm_apply, ← quadForm_apply, quadForm_secondMoment (h.memLp _),
      quadForm_secondMoment (h.memLp _), quadForm_secondMoment (h.memLp_noise _)]
    simp_rw [e]
    exact h1

 
theorem mul_secondMoment_succ_sub (h : MatrixGainRecursion μ 𝒢 G A x ξ) (n : ℕ) :
    (n : ℝ) • (((n + 1 : ℕ) : ℝ) • secondMoment μ (x (n + 1)) - (n : ℝ) • secondMoment μ (x n)) =
      (n : ℝ) • secondMoment μ (x n) -
          (G * A * ((n : ℝ) • secondMoment μ (x n)) +
            (n : ℝ) • secondMoment μ (x n) * (G * A)ᵀ) +
        ((n : ℝ) + 1)⁻¹ • (G * A * ((n : ℝ) • secondMoment μ (x n)) * (G * A)ᵀ) +
          ((n : ℝ) * ((n : ℝ) + 1)⁻¹) • (G * secondMoment μ (ξ n) * Gᵀ) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [h.secondMoment_succ]
  generalize G * A = B
  generalize G * secondMoment μ (ξ n) * Gᵀ = S
  generalize secondMoment μ (x n) = Q
  simp only [transpose_sub, transpose_one, transpose_smul, sub_mul, mul_sub, Matrix.one_mul,
    Matrix.mul_one, smul_mul_assoc, mul_smul_comm]
  push_cast
  match_scalars
  all_goals field_simp
  ring




theorem lyapunov_of_tendsto (h : MatrixGainRecursion μ 𝒢 G A x ξ)
    (hΓ : Tendsto (fun n => secondMoment μ (ξ n)) atTop (𝓝 Γ))
    (hV : Tendsto (fun n : ℕ => (n : ℝ) • secondMoment μ (x n)) atTop (𝓝 V)) :
    lyapunovShift (G * A) * V + V * (lyapunovShift (G * A))ᵀ = G * Γ * Gᵀ := by
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    have h2 := h0.const_sub 1
    rw [sub_zero] at h2
    refine h2.congr fun n => ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h2 := ((hV.sub ((hV.const_mul (G * A)).add (hV.mul_const (G * A)ᵀ))).add
    (h0.smul ((hV.const_mul (G * A)).mul_const (G * A)ᵀ))).add
      (h1.smul ((hΓ.const_mul G).mul_const Gᵀ))
  simp_rw [← h.mul_secondMoment_succ_sub] at h2
  rw [zero_smul, add_zero, one_smul] at h2
  have h3 : V - (G * A * V + V * (G * A)ᵀ) + G * Γ * Gᵀ = 0 := by
    ext i j
    exact eq_zero_of_tendsto_mul_sub ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hV i)) j)
      ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h2 i)) j)
  rw [lyapunovShift_mul_add_mul_transpose]
  have h4 : G * Γ * Gᵀ = G * A * V + V * (G * A)ᵀ - V +
      (V - (G * A * V + V * (G * A)ᵀ) + G * Γ * Gᵀ) := by abel
  rw [h4, h3, add_zero]




theorem tendsto_secondMoment (h : MatrixGainRecursion μ 𝒢 G A x ξ)
    (hGA : ∀ z ∈ spectrum ℂ ((G * A).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hΓ : Tendsto (fun n => secondMoment μ (ξ n)) atTop (𝓝 Γ))
    (hV : lyapunovShift (G * A) * V + V * (lyapunovShift (G * A))ᵀ = G * Γ * Gᵀ) :
    Tendsto (fun n : ℕ => (n : ℝ) • secondMoment μ (x n)) atTop (𝓝 V) := by
  obtain ⟨ρ, T, T', hρ, hTT', -, hco⟩ := exists_coercive_coordinates hGA
  set E := toEuclideanCLM (n := m) (𝕜 := ℝ) with hE
  have hEc : Continuous E := E.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hEc' : Continuous E.symm := E.symm.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hEt (M : Matrix m m ℝ) : E Mᵀ = star (E M) := toEuclideanCLM_transpose M
  have h1 := tendsto_smul_of_conj (G := E (G * A)) (V := E V) (S := E (G * Γ * Gᵀ))
    (P := fun n => E (secondMoment μ (x n))) (C := fun n => E (G * secondMoment μ (ξ n) * Gᵀ))
    hρ hTT' hco ?_ ((hEc.tendsto _).comp ((hΓ.const_mul G).mul_const Gᵀ)) fun n => ?_
  · refine (((hEc'.tendsto _).comp h1).congr fun n => ?_).trans_eq ?_
    · simp only [Function.comp_apply]
      rw [map_smul, StarAlgEquiv.symm_apply_apply]
    · rw [StarAlgEquiv.symm_apply_apply]
  · rw [← hEt, ← map_mul, ← map_mul, ← map_add, ← map_sub, ← hV,
      lyapunovShift_mul_add_mul_transpose]
  · rw [h.secondMoment_succ, map_add, map_mul, map_mul, hEt, map_sub, map_one, map_smul, map_smul]




theorem gain_bound (h : MatrixGainRecursion μ 𝒢 G A x ξ)
    (hGA : ∀ z ∈ spectrum ℂ ((G * A).map Complex.ofRealHom), 0 < z.re)
    (hΓ : Tendsto (fun n => secondMoment μ (ξ n)) atTop (𝓝 Γ))
    (hV : Tendsto (fun n : ℕ => (n : ℝ) • secondMoment μ (x n)) atTop (𝓝 V)) :
    (V - A⁻¹ * Γ * A⁻¹ᵀ).PosSemidef := by
  refine AveragedLimit.gain_bound hGA ?_ ?_ (h.lyapunov_of_tendsto hΓ hV)
  · exact posSemidef_of_tendsto (fun n => secondMoment_posSemidef (h.memLp_noise n)) hΓ
  · exact posSemidef_of_tendsto (fun n =>
      (secondMoment_posSemidef (h.memLp n)).smul (Nat.cast_nonneg n)) hV

 
theorem tendsto_secondMoment_inv (h : MatrixGainRecursion μ 𝒢 A⁻¹ A x ξ) (hA : A.det ≠ 0)
    (hΓ : Tendsto (fun n => secondMoment μ (ξ n)) atTop (𝓝 Γ)) :
    Tendsto (fun n : ℕ => (n : ℝ) • secondMoment μ (x n)) atTop (𝓝 (A⁻¹ * Γ * A⁻¹ᵀ)) := by
  refine h.tendsto_secondMoment ?_ hΓ (gain_bound_attained hA Γ)
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)]
  intro z hz
  have h1 : (1 : Matrix m m ℝ).map Complex.ofRealHom = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  rw [h1] at hz
  rcases isEmpty_or_nonempty m with hm | hm
  · exact absurd hz (by simp [spectrum.of_subsingleton])
  · rw [spectrum.one_eq, Set.mem_singleton_iff] at hz
    rw [hz, Complex.one_re]
    norm_num

end MatrixGainRecursion

end Recursion

end CovarianceLoss.AveragedLimit
