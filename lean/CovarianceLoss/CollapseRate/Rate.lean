import CovarianceLoss.CollapseRate.Iteration
import CovarianceLoss.CollapseRate.StepBound
import CovarianceLoss.PersistentCoverage.SymmetricCoverage
import CovarianceLoss.SpectralCollapse.Collapse
import CovarianceLoss.SpectralCollapse.TangentSpectrum















namespace CovarianceLoss.CollapseRate

open MeasureTheory Filter Matrix CovarianceLoss.CovarianceOrder CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.ExternalLimit CovarianceLoss.LocalizedSampling
open scoped RealInnerProductSpace Topology

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {m : Type*} [Fintype m] [DecidableEq m] {a : ℝ} {U : Matrix E m ℝ}

 
theorem weight_le_one {W : Matrix m m ℝ} (hW : W.PosDef) {s N : ℝ} (hs : 0 ≤ s) (hN : 0 ≤ N)
    (θ : EuclideanSpace ℝ m) : weight W s N θ ≤ 1 := by
  obtain ⟨c, hc, h⟩ := exists_pos_le_inner hW
  have h1 : 0 ≤ ⟪θ, toEuclideanCLM (n := m) (𝕜 := ℝ) W θ⟫ := le_trans (by positivity) (h θ)
  refine Real.exp_le_one_iff.2 ?_
  have h2 : 0 ≤ s / 2 * (N * ⟪θ, toEuclideanCLM (n := m) (𝕜 := ℝ) W θ⟫) := by positivity
  linarith

theorem step_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : H →L[ℝ] H)
    (g : ℝ) (θ ζ : H) : (1 - g • T) θ + g • T ζ = θ + g • (T ζ - T θ) := by
  have h : (1 - g • T) θ = θ - g • T θ := rfl
  rw [h, smul_sub]
  abel

 
theorem tangentCoord_state_succ (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)
    (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E) (n : ℕ) (ω : ℕ → E) :
    tangentCoord U ((S.state ha q₀ (n + 1) (samplePrefix (n + 1) ω) : EuclideanSpace ℝ E) - p) =
      nextState U S p (S.state ha q₀ n (samplePrefix n ω)) (a + n + 1) (ω n) := by
  rw [tangent_recursion S ha q₀ p hU hP n ω, ← toEuclideanCLM_tangentGain_noise S p hP]
  exact step_eq _ _ _ _

 
theorem exists_integral_weight_le (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)
    (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (h0 : (tangentGain (S.kernel p) U).det ≠ 0)
    (hs : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), z.re < 2⁻¹)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < (Fintype.card m : ℝ) / 2 - (tangentGain (S.kernel p) U).trace) :
    ∃ (W : Matrix m m ℝ) (s C : ℝ), W.PosDef ∧ 0 < s ∧ 0 ≤ C ∧ ∀ n : ℕ,
      ∫ ω, weight W s (a + n)
        (tangentCoord U ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p))
          ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) ≤
        C * (a + n) ^ (-ρ) := by
  obtain ⟨ρ₁, h1, h2⟩ := exists_between hρ
  obtain ⟨W, s, c, hW, hs0, hc, hstep⟩ := exists_step S ha hcont hU hP h0 hs (hρ0.trans h1.le) h2
  obtain ⟨C, hC, h⟩ := exists_le_rpow (u := fun n : ℕ => ∫ ω, weight W s (a + n)
      (tangentCoord U ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p))
        ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)))
    ha hρ0 h1 hc zero_le_one (fun n => integral_nonneg fun ω => (Real.exp_pos _).le) (by
      filter_upwards [hstep] with n hn
      have e1 : a + ((n + 1 : ℕ) : ℝ) = a + n + 1 := by
        push_cast
        ring
      simp only [tangentCoord_state_succ S ha q₀ p hU hP, e1]
      rw [integral_prefix_next (P := vecLaw (p : EuclideanSpace ℝ E))
        (g := fun (x : Fin n → E) y => weight W s (a + n + 1)
          (nextState U S p (S.state ha q₀ n x) (a + n + 1) y))
        StronglyMeasurable.of_discrete (C := 1) (fun x y => by
          rw [Real.norm_of_nonneg (show 0 ≤ weight W s (a + n + 1) (nextState U S p
            (S.state ha q₀ n x) (a + n + 1) y) from (Real.exp_pos _).le)]
          exact weight_le_one hW hs0.le (by positivity) _)]
      have hi := integrable_comp_samplePrefix (P := vecLaw (p : EuclideanSpace ℝ E)) (n := n)
        fun x => weight W s (a + n)
          (tangentCoord U ((S.state ha q₀ n x : EuclideanSpace ℝ E) - p))
      refine (integral_mono (integrable_comp_samplePrefix
        (P := vecLaw (p : EuclideanSpace ℝ E)) (n := n) fun x => ∫ y, weight W s (a + n + 1)
          (nextState U S p (S.state ha q₀ n x) (a + n + 1) y) ∂(vecLaw (p : EuclideanSpace ℝ E)))
        ((hi.const_mul (Real.exp (-ρ₁ * (a + n + 1)⁻¹))).add
          (integrable_const (Real.exp (-c * (a + n + 1))))) fun ω => hn _).trans (le_of_eq ?_)
      simp only [Pi.add_apply]
      rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const]
      simp)
  exact ⟨W, s, C, hW, hs0, hC, h⟩

 
theorem le_weight (W : Matrix m m ℝ) {s r : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n)
    {θ : EuclideanSpace ℝ m} (h : √n * ‖θ‖ ≤ r) :
    Real.exp (-(s / 2) * ((a + 1) * ‖toEuclideanCLM (n := m) (𝕜 := ℝ) W‖ * r ^ 2)) ≤
      weight W s (a + n) θ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨T, hT⟩ : ∃ T, T = toEuclideanCLM (n := m) (𝕜 := ℝ) W := ⟨_, rfl⟩
  rw [weight, ← hT]
  have h2 : ⟪θ, T θ⟫ ≤ ‖T‖ * ‖θ‖ ^ 2 := by
    calc ⟪θ, T θ⟫ ≤ ‖θ‖ * ‖T θ‖ := real_inner_le_norm _ _
      _ ≤ ‖θ‖ * (‖T‖ * ‖θ‖) := mul_le_mul_of_nonneg_left (T.le_opNorm θ) (norm_nonneg _)
      _ = ‖T‖ * ‖θ‖ ^ 2 := by ring
  have h3 : n * ‖θ‖ ^ 2 ≤ r ^ 2 := by
    have h4 := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h4
  have h5 : a + n ≤ (a + 1) * n := by nlinarith
  have h6 : (a + n) * ⟪θ, T θ⟫ ≤ (a + 1) * ‖T‖ * r ^ 2 := by
    calc (a + n) * ⟪θ, T θ⟫ ≤ (a + n) * (‖T‖ * ‖θ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (a + 1) * n * (‖T‖ * ‖θ‖ ^ 2) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = (a + 1) * ‖T‖ * (n * ‖θ‖ ^ 2) := by ring
      _ ≤ (a + 1) * ‖T‖ * r ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
  refine Real.exp_le_exp.2 ?_
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ s / 2)
  linarith

 
theorem exists_measureReal_state_le (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)
    (hcont : ContinuousAt S.kernel p) (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)
    (h0 : (tangentGain (S.kernel p) U).det ≠ 0)
    (hs : ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), z.re < 2⁻¹)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < (Fintype.card m : ℝ) / 2 - (tangentGain (S.kernel p) U).trace) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | √n * ‖(S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p‖ ≤ r} ≤
          C * (n : ℝ) ^ (-ρ) := by
  obtain ⟨W, s, C, hW, hs0, hC, h⟩ :=
    exists_integral_weight_le S ha q₀ p hcont hU hP h0 hs hρ0 hρ
  obtain ⟨b, hb⟩ : ∃ b, b = Real.exp (-(s / 2) *
    ((a + 1) * ‖toEuclideanCLM (n := m) (𝕜 := ℝ) W‖ * r ^ 2)) := ⟨_, rfl⟩
  have hb0 : 0 < b := hb ▸ Real.exp_pos _
  refine ⟨C / b, by positivity, fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (μ := Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E))
    (f := fun ω => weight W s (a + n)
      (tangentCoord U ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p)))
    (ae_of_all _ fun ω => (Real.exp_pos _).le) (integrable_comp_samplePrefix
      (P := vecLaw (p : EuclideanSpace ℝ E)) (n := n) fun x => weight W s (a + n)
        (tangentCoord U ((S.state ha q₀ n x : EuclideanSpace ℝ E) - p))) b
  refine (measureReal_mono (s₂ := {ω | b ≤ weight W s (a + n) (tangentCoord U
    ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p))}) fun ω hω => ?_).trans ?_
  · rw [Set.mem_ofPred_eq] at hω ⊢
    rw [← norm_tangentCoord hP (sum_sub_openSimplex _ p)] at hω
    rw [hb]
    exact le_weight W hs0.le ha.le hn hω
  have h1 : (a + n) ^ (-ρ) ≤ (n : ℝ) ^ (-ρ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ hb0, mul_comm]
  exact (hmk.trans (h n)).trans (mul_le_mul_of_nonneg_left h1 hC)

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
 
theorem trace_tangentGain [Nonempty E] {K : Matrix E E ℝ} (hK : K ∈ rowStochastic ℝ E)
    (hP : U * Uᵀ = simplexProjector E) : (tangentGain K U).trace = K.trace - 1 := by
  have h1 : (vecMulVec (simplexOnes E) (simplexOnes E) * Kᵀ).trace = Fintype.card E := by
    simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, simplexOnes, one_mul,
      transpose_apply]
    rw [Finset.sum_congr rfl fun i _ => sum_row_of_mem_rowStochastic hK i]
    simp
  have h2 : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [tangentGain, trace_mul_comm, ← Matrix.mul_assoc, hP, simplexProjector, Matrix.sub_mul,
    Matrix.one_mul, Matrix.smul_mul, trace_sub, trace_smul, h1, trace_transpose, smul_eq_mul,
    inv_mul_cancel₀ h2]

 
theorem sqrt_mul_norm_le_of_mem (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)
    {α : ℝ} (hα : 0 < α) (n : ℕ) (x : Fin n → E)
    (h : (p : EuclideanSpace ℝ E) ∈ (S.rule ha q₀).credibleBall
      (fun x => EuclideanSpace.single x (1 : ℝ)) α n x) :
    √n * ‖(S.state ha q₀ n x : EuclideanSpace ℝ E) - p‖ ≤ 1 / √α := by
  have := nonempty_of_openSimplex p
  rw [← deviation_rule]
  have h1 := massVec_vecLaw fun j => (p.2.1 j).le
  rw [HarmonicRule.credibleBall, Set.mem_ofPred_eq, ← massVec_eq_integral, norm_sub_rev, ← h1] at h
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans
    ((S.rule ha q₀).sqrt_mul_credibleRadius_le ha (measurable_of_countable _).stronglyMeasurable
      one_pos (fun x => by simp) hα n x)










theorem spectral_collapse_rate (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)
    (hcont : ContinuousAt S.kernel p)
    (hlam : ∀ z : ℂ, IsTangentEigenvalue (S.kernel p) z → z ≠ 0 ∧ z.re < 1 / 2) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < ((Fintype.card E : ℝ) + 1) / 2 - (S.kernel p).trace) :
    (∀ r : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | √n * ‖(S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p‖ ≤ r} ≤
          C * (n : ℝ) ^ (-ρ)) ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)).real
        {ω | (p : EuclideanSpace ℝ E) ∈ (S.rule ha q₀).credibleBall
          (fun x => EuclideanSpace.single x (1 : ℝ)) α n (samplePrefix n ω)} ≤
            C * (n : ℝ) ^ (-ρ) := by
  have := nonempty_of_openSimplex p
  obtain ⟨U, hU, hP⟩ := PersistentCoverage.exists_tangentBasis E
  have hmem (z : ℂ)
      (hz : z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom)) :
      z ≠ 0 ∧ z.re < 1 / 2 :=
    hlam z ((isTangentEigenvalue_iff_mem_spectrum (S.rowStochastic p) hU hP).2 hz)
  have h0 : (tangentGain (S.kernel p) U).det ≠ 0 := by
    have h1 : (0 : ℂ) ∉ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom) :=
      fun h => (hmem 0 h).1 rfl
    rw [spectrum.zero_notMem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h1
    intro h2
    apply h1
    have h3 := RingHom.map_det Complex.ofRealHom (tangentGain (S.kernel p) U)
    rw [h2, map_zero] at h3
    exact h3.symm
  have hρ' : ρ < (Fintype.card (Fin (Fintype.card E - 1)) : ℝ) / 2 -
      (tangentGain (S.kernel p) U).trace := by
    rw [trace_tangentGain (S.rowStochastic p) hP, Fintype.card_fin, Nat.cast_pred Fintype.card_pos]
    linarith
  have hmain := exists_measureReal_state_le S ha q₀ p hcont hU hP h0
    (fun z hz => by
      have h4 := (hmem z hz).2
      norm_num at h4 ⊢
      exact h4) hρ0 hρ'
  refine ⟨hmain, fun α hα => ?_⟩
  obtain ⟨C, hC, h⟩ := hmain (1 / √α)
  exact ⟨C, hC, fun n hn => (measureReal_mono fun ω hω =>
    sqrt_mul_norm_le_of_mem S ha q₀ p hα.1 n _ hω).trans (h n hn)⟩

end CovarianceLoss.CollapseRate
