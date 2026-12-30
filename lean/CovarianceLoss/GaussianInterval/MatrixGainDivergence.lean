import CovarianceLoss.AveragedLimit.MatrixGain
import CovarianceLoss.CollapseRate.WeightForms
import CovarianceLoss.SpectralCollapse.GainAsymptotics
import CovarianceLoss.SpectralCollapse.LimitCovariance
















































namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.CovarianceOrder (lyapunovShift lyapunovShift_spectrum_re stable_unique)
open CovarianceLoss.HilbertCoupling (featureVariance)
open CovarianceLoss.AveragedLimit (MatrixGainRecursion secondMoment quadForm_secondMoment)
open CovarianceLoss.SpectralCollapse (StepWeights hermForm hermForm_apply hermForm_mul_mul_transpose
  re_hermForm hermForm_pos exists_left_eigenvector log_sub_log_le_sum tendsto_natCast_div_add)
open scoped Topology RealInnerProductSpace ComplexOrder

section Scalar




theorem eventually_log_le_mul {p : ℕ → ℝ} {a c c' : ℝ} (ha : 0 ≤ a) (hc' : 0 ≤ c') (hc : c' < c)
    (h : ∀ᶠ n : ℕ in atTop, (a + n) * p n + c * (a + n + 1)⁻¹ ≤ (a + n + 1) * p (n + 1)) :
    ∀ᶠ n : ℕ in atTop, c' * Real.log n ≤ n * p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun n => ∑ i ∈ range n, (a + i + 1)⁻¹ := ⟨_, rfl⟩
  have hSs (n : ℕ) : S (n + 1) = S n + (a + n + 1)⁻¹ := by rw [hS]; exact sum_range_succ _ _
  have h1 (n : ℕ) (hn : N ≤ n) : c * S n + ((a + N) * p N - c * S N) ≤ (a + n) * p n := by
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih =>
      have h2 := hN n hn
      rw [hSs]
      push_cast
      have h3 : a + ((n : ℝ) + 1) = a + n + 1 := by ring
      rw [h3]
      linarith
  obtain ⟨C, hC⟩ : ∃ C, C = c * Real.log (a + 1) - ((a + N) * p N - c * S N) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc'.trans hc.le
  have h4 (n : ℕ) (hn : N ≤ n) (hn0 : 0 < n) : c * Real.log n - C ≤ (a + n) * p n := by
    have h5 := log_sub_log_le_sum ha n
    have h6 : Real.log n ≤ Real.log (a + n + 1) :=
      Real.log_le_log (Nat.cast_pos.2 hn0) (by linarith)
    have h7 : c * (Real.log n - Real.log (a + 1)) ≤ c * S n := by
      refine mul_le_mul_of_nonneg_left ?_ hc0
      rw [hS]
      linarith
    have h8 := h1 n hn
    rw [hC]
    linarith
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h9 : Tendsto (fun n : ℕ => (n / (a + n) : ℝ) * (c - C / Real.log n)) atTop (𝓝 c) := by
    have h10 := (tendsto_natCast_div_add a).mul
      ((tendsto_const_nhds (x := C)).div_atTop hlog |>.const_sub c)
    rwa [sub_zero, one_mul] at h10
  filter_upwards [h9.eventually_const_lt hc, eventually_ge_atTop N, eventually_gt_atTop 0,
    hlog.eventually_gt_atTop 0] with n h11 hn hn0 hl
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hs : 0 < a + n := by linarith
  calc c' * Real.log n ≤ (n / (a + n) : ℝ) * (c - C / Real.log n) * Real.log n :=
        mul_le_mul_of_nonneg_right h11.le hl.le
    _ = (n / (a + n) : ℝ) * (c * Real.log n - C) := by
        have := hl.ne'
        field_simp
    _ ≤ (n / (a + n) : ℝ) * ((a + n) * p n) :=
        mul_le_mul_of_nonneg_left (h4 n hn hn0) (div_nonneg hn'.le hs.le)
    _ = n * p n := by field_simp

 
theorem tendsto_atTop_of_log_le {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ x n) : Tendsto x atTop atTop :=
  tendsto_atTop_mono' _ h ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    hc)

 
theorem one_sub_le_norm_one_sub_sq {γ : ℝ} (hγ : 0 ≤ γ) {lam : ℂ} (hl : lam.re ≤ 1 / 2) :
    1 - γ ≤ ‖1 - (γ : ℂ) * lam‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 : (1 - (γ : ℂ) * lam).re = 1 - γ * lam.re := by simp
  have h2 : (1 - (γ : ℂ) * lam).im = -(γ * lam.im) := by simp
  rw [h1, h2]
  nlinarith [mul_nonneg hγ (by linarith : 0 ≤ 1 / 2 - lam.re), mul_self_nonneg (γ * lam.re),
    mul_self_nonneg (γ * lam.im)]

end Scalar

section Eigenvector

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {m : Type*} [Fintype m]
  [DecidableEq m]

omit [DecidableEq m] in


theorem norm_sq_dotProduct_ofReal (w : m → ℂ) (x : m → ℝ) :
    ‖w ⬝ᵥ fun i => ((x i : ℝ) : ℂ)‖ ^ 2 =
      ((fun i => (w i).re) ⬝ᵥ x) ^ 2 + ((fun i => (w i).im) ⬝ᵥ x) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 : (w ⬝ᵥ fun i => ((x i : ℝ) : ℂ)).re = (fun i => (w i).re) ⬝ᵥ x := by
    rw [dotProduct, Complex.re_sum]
    exact sum_congr rfl fun i _ => Complex.re_mul_ofReal _ _
  have h2 : (w ⬝ᵥ fun i => ((x i : ℝ) : ℂ)).im = (fun i => (w i).im) ⬝ᵥ x := by
    rw [dotProduct, Complex.im_sum]
    exact sum_congr rfl fun i _ => Complex.im_mul_ofReal _ _
  rw [h1, h2]
  ring

omit [DecidableEq m] in
 
theorem integral_norm_sq_dotProduct {X : Ω → EuclideanSpace ℝ m} (hX : MemLp X 2 μ) (w : m → ℂ) :
    ∫ ω, ‖w ⬝ᵥ fun i => ((X ω i : ℝ) : ℂ)‖ ^ 2 ∂μ = (hermForm w (secondMoment μ X)).re := by
  have h1 (u : m → ℝ) : MemLp (fun ω => ⟪WithLp.toLp 2 u, X ω⟫) 2 μ := hX.const_inner _
  have h2 (u : m → ℝ) (ω : Ω) : ⟪WithLp.toLp 2 u, X ω⟫ = u ⬝ᵥ (X ω).ofLp := by
    rw [PiLp.inner_apply, dotProduct]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have h3 (ω : Ω) : ‖w ⬝ᵥ fun i => ((X ω i : ℝ) : ℂ)‖ ^ 2 =
      ⟪WithLp.toLp 2 fun i => (w i).re, X ω⟫ ^ 2 + ⟪WithLp.toLp 2 fun i => (w i).im, X ω⟫ ^ 2 := by
    rw [h2, h2]
    exact norm_sq_dotProduct_ofReal w (X ω).ofLp
  simp only [h3]
  rw [integral_add (h1 _).integrable_sq (h1 _).integrable_sq, re_hermForm]
  exact congrArg₂ _ (quadForm_secondMoment hX _).symm (quadForm_secondMoment hX _).symm

omit [Fintype m] in
theorem map_one_sub_smul (H : Matrix m m ℝ) (γ : ℝ) :
    (1 - γ • H).map ((↑) : ℝ → ℂ) = 1 - (γ : ℂ) • H.map ((↑) : ℝ → ℂ) := by
  ext i j
  rw [map_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    map_apply, Complex.ofReal_sub, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul,
    Matrix.one_apply, Matrix.one_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero]

 
theorem star_vecMul_one_sub_smul {H : Matrix m m ℝ} {w : m → ℂ} {lam : ℂ}
    (hw : star w ᵥ* H.map ((↑) : ℝ → ℂ) = lam • star w) (γ : ℝ) :
    star w ᵥ* (1 - γ • H).map ((↑) : ℝ → ℂ) = (1 - (γ : ℂ) * lam) • star w := by
  rw [map_one_sub_smul, vecMul_sub, vecMul_one, vecMul_smul, hw, smul_smul, sub_smul, one_smul]

variable {𝒢 : Filtration ℕ m₀} {A G Γ : Matrix m m ℝ} {x ξ : ℕ → Ω → EuclideanSpace ℝ m}
  [IsProbabilityMeasure μ] {w : m → ℂ} {lam : ℂ}



theorem integral_norm_sq_dotProduct_succ (h : MatrixGainRecursion μ 𝒢 G A x ξ)
    (hw : star w ᵥ* (G * A).map ((↑) : ℝ → ℂ) = lam • star w) (n : ℕ) :
    ∫ ω, ‖w ⬝ᵥ fun i => ((x (n + 1) ω i : ℝ) : ℂ)‖ ^ 2 ∂μ =
      ‖1 - ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * lam‖ ^ 2 *
          ∫ ω, ‖w ⬝ᵥ fun i => ((x n ω i : ℝ) : ℂ)‖ ^ 2 ∂μ +
        (((n : ℝ) + 1)⁻¹) ^ 2 * (hermForm w (G * secondMoment μ (ξ n) * Gᵀ)).re := by
  rw [integral_norm_sq_dotProduct (h.memLp _), integral_norm_sq_dotProduct (h.memLp _),
    h.secondMoment_succ, map_add, map_smul,
    hermForm_mul_mul_transpose (star_vecMul_one_sub_smul hw _), Complex.add_re,
    Complex.re_ofReal_mul, Complex.smul_re, smul_eq_mul]



theorem eventually_log_le_mul_integral (h : MatrixGainRecursion μ 𝒢 G A x ξ)
    (hw : star w ᵥ* (G * A).map ((↑) : ℝ → ℂ) = lam • star w) (hlam : lam.re ≤ 1 / 2)
    (hΓ : Tendsto (fun n => secondMoment μ (ξ n)) atTop (𝓝 Γ)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c < (star w ⬝ᵥ (G * Γ * Gᵀ).map ((↑) : ℝ → ℂ) *ᵥ w).re) :
    ∀ᶠ n : ℕ in atTop,
      c * Real.log n ≤ n * ∫ ω, ‖w ⬝ᵥ fun i => ((x n ω i : ℝ) : ℂ)‖ ^ 2 ∂μ := by
  rw [← hermForm_apply] at hc
  obtain ⟨c', hc1, hc2⟩ := exists_between hc
  have h1 : Tendsto (fun n => (hermForm w (G * secondMoment μ (ξ n) * Gᵀ)).re) atTop
      (𝓝 (hermForm w (G * Γ * Gᵀ)).re) :=
    (Complex.continuous_re.tendsto _).comp (((hermForm w).continuous.tendsto _).comp
      ((hΓ.const_mul G).mul_const Gᵀ))
  refine eventually_log_le_mul (a := 0) le_rfl hc0 hc1 ?_
  filter_upwards [h1.eventually_const_lt hc2] with n hn
  have h2 : (0 : ℝ) < n + 1 := by positivity
  have h3 := one_sub_le_norm_one_sub_sq (inv_pos.2 h2).le hlam
  have h4 : 0 ≤ ∫ ω, ‖w ⬝ᵥ fun i => ((x n ω i : ℝ) : ℂ)‖ ^ 2 ∂μ :=
    integral_nonneg fun ω => sq_nonneg _
  rw [integral_norm_sq_dotProduct_succ h hw n, zero_add]
  have h5 : (n : ℝ) = ((n : ℝ) + 1) * (1 - ((n : ℝ) + 1)⁻¹) := by field_simp; ring
  have h6 : ((n : ℝ) + 1) * ((((n : ℝ) + 1)⁻¹) ^ 2) = ((n : ℝ) + 1)⁻¹ := by field_simp
  rw [mul_add, ← mul_assoc, ← mul_assoc, h6]
  refine add_le_add ?_ ?_
  · refine mul_le_mul_of_nonneg_right ?_ h4
    calc (n : ℝ) = ((n : ℝ) + 1) * (1 - ((n : ℝ) + 1)⁻¹) := h5
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 h2.le
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hn.le (inv_pos.2 h2).le



theorem tendsto_mul_integral_atTop (h : MatrixGainRecursion μ 𝒢 G A x ξ)
    (hw : star w ᵥ* (G * A).map ((↑) : ℝ → ℂ) = lam • star w) (hlam : lam.re ≤ 1 / 2)
    (hΓ : Tendsto (fun n => secondMoment μ (ξ n)) atTop (𝓝 Γ))
    (hpos : 0 < (star w ⬝ᵥ (G * Γ * Gᵀ).map ((↑) : ℝ → ℂ) *ᵥ w).re) :
    Tendsto (fun n : ℕ => n * ∫ ω, ‖w ⬝ᵥ fun i => ((x n ω i : ℝ) : ℂ)‖ ^ 2 ∂μ) atTop atTop :=
  tendsto_atTop_of_log_le (half_pos hpos)
    (eventually_log_le_mul_integral h hw hlam hΓ (half_pos hpos).le (half_lt_self hpos))

omit [IsProbabilityMeasure μ] [DecidableEq m] in
 
theorem norm_sq_dotProduct_le (w : m → ℂ) (y : EuclideanSpace ℝ m) :
    ‖w ⬝ᵥ fun i => ((y i : ℝ) : ℂ)‖ ^ 2 ≤
      (‖WithLp.toLp 2 fun i => (w i).re‖ ^ 2 + ‖WithLp.toLp 2 fun i => (w i).im‖ ^ 2) *
        ‖y‖ ^ 2 := by
  have h1 (u : m → ℝ) : (u ⬝ᵥ y.ofLp) ^ 2 ≤ ‖WithLp.toLp 2 u‖ ^ 2 * ‖y‖ ^ 2 := by
    have h2 : ⟪WithLp.toLp 2 u, y⟫ = u ⬝ᵥ y.ofLp := by
      rw [PiLp.inner_apply, dotProduct]
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [← h2, ← mul_pow]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
  refine (norm_sq_dotProduct_ofReal w y.ofLp).trans_le ?_
  rw [add_mul]
  exact add_le_add (h1 _) (h1 _)







theorem tfae_secondMoment (h : MatrixGainRecursion μ 𝒢 G A x ξ)
    (hΓ : Tendsto (fun n => secondMoment μ (ξ n)) atTop (𝓝 Γ)) (hG : (G * Γ * Gᵀ).PosDef) :
    [∀ z ∈ spectrum ℂ ((G * A).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re,
      ∃ V, Tendsto (fun n : ℕ => (n : ℝ) • secondMoment μ (x n)) atTop (𝓝 V),
      ∃ C : ℝ, ∀ n : ℕ, n * ∫ ω, ‖x n ω‖ ^ 2 ∂μ ≤ C].TFAE := by
  tfae_have 1 → 2 := fun h1 => by
    obtain ⟨V, hV, -⟩ := stable_unique (lyapunovShift (G * A)) (G * Γ * Gᵀ)
      (lyapunovShift_spectrum_re h1)
    exact ⟨V, h.tendsto_secondMoment h1 hΓ hV⟩
  tfae_have 2 → 3 := by
    rintro ⟨V, hV⟩
    have h1 (n : ℕ) : n * ∫ ω, ‖x n ω‖ ^ 2 ∂μ = ∑ i, ((n : ℝ) • secondMoment μ (x n)) i i := by
      have h2 (ω : Ω) : ‖x n ω‖ ^ 2 = ∑ i, x n ω i * x n ω i := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact sum_congr rfl fun i _ => sq _
      have h4 (i : m) : Integrable (fun ω => x n ω i * x n ω i) μ :=
        ((h.memLp n).eval_piLp i).integrable_mul ((h.memLp n).eval_piLp i)
      simp only [h2]
      rw [integral_finsetSum _ fun i _ => h4 i, mul_sum]
      rfl
    have h3 : Tendsto (fun n : ℕ => n * ∫ ω, ‖x n ω‖ ^ 2 ∂μ) atTop (𝓝 (∑ i, V i i)) := by
      simp only [h1]
      exact tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hV i)) i
    obtain ⟨C, hC⟩ := h3.bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  tfae_have 3 → 1 := by
    rintro ⟨C, hC⟩ z hz
    by_contra hcon
    obtain ⟨w, hw0, hw⟩ := exists_left_eigenvector hz
    have h1 := tendsto_mul_integral_atTop h hw (by linarith [not_lt.1 hcon]) hΓ
      (by rw [← hermForm_apply]; exact (Complex.pos_iff.1 (hermForm_pos hG hw0)).1)
    obtain ⟨B, hB⟩ : ∃ B, B = ‖WithLp.toLp 2 fun i => (w i).re‖ ^ 2 +
      ‖WithLp.toLp 2 fun i => (w i).im‖ ^ 2 := ⟨_, rfl⟩
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    obtain ⟨n, hn⟩ := (h1.eventually_gt_atTop (B * C)).exists
    refine absurd hn (not_lt.2 ?_)
    have h2 : ∫ ω, ‖w ⬝ᵥ fun i => ((x n ω i : ℝ) : ℂ)‖ ^ 2 ∂μ ≤ B * ∫ ω, ‖x n ω‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _)
        ((h.memLp n).norm.integrable_sq.const_mul B) (.of_forall fun ω => ?_)
      rw [hB]
      exact norm_sq_dotProduct_le w (x n ω)
    calc (n : ℝ) * ∫ ω, ‖w ⬝ᵥ fun i => ((x n ω i : ℝ) : ℂ)‖ ^ 2 ∂μ
        ≤ n * (B * ∫ ω, ‖x n ω‖ ^ 2 ∂μ) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
      _ = B * (n * ∫ ω, ‖x n ω‖ ^ 2 ∂μ) := by ring
      _ ≤ B * C := mul_le_mul_of_nonneg_left (hC n) hB0
  tfae_finish



theorem tendsto_mul_integral_sq_atTop (h : MatrixGainRecursion μ 𝒢 G A x ξ) {u : m → ℝ} {r : ℝ}
    (hu : u ᵥ* (G * A) = r • u) (hr : r ≤ 1 / 2)
    (hΓ : Tendsto (fun n => secondMoment μ (ξ n)) atTop (𝓝 Γ))
    (hpos : 0 < u ⬝ᵥ (G * Γ * Gᵀ) *ᵥ u) :
    Tendsto (fun n : ℕ => n * ∫ ω, (u ⬝ᵥ (x n ω).ofLp) ^ 2 ∂μ) atTop atTop := by
  obtain ⟨w, hw⟩ : ∃ w : m → ℂ, w = fun i => ((u i : ℝ) : ℂ) := ⟨_, rfl⟩
  have hs : star w = w := by
    rw [hw]
    exact funext fun i => Complex.conj_ofReal _
  have h1 : star w ᵥ* (G * A).map ((↑) : ℝ → ℂ) = (r : ℂ) • star w := by
    rw [hs, hw]
    ext j
    have h2 := congrArg (fun y : ℝ => (y : ℂ)) (congrFun hu j)
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul] at h2
    simpa only [vecMul, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] using h2
  have hre : (fun i => (w i).re) = u := by rw [hw]; rfl
  have him : (fun i => (w i).im) = 0 := by rw [hw]; rfl
  have h3 : (star w ⬝ᵥ (G * Γ * Gᵀ).map ((↑) : ℝ → ℂ) *ᵥ w).re = u ⬝ᵥ (G * Γ * Gᵀ) *ᵥ u := by
    rw [← hermForm_apply, re_hermForm, hre, him, SpectralCollapse.quadForm_apply,
      SpectralCollapse.quadForm_apply, zero_dotProduct, add_zero]
  refine (tendsto_mul_integral_atTop h h1 (by rwa [Complex.ofReal_re]) hΓ
    (hpos.trans_eq h3.symm)).congr fun n => ?_
  congr 1
  refine integral_congr_ae (.of_forall fun ω => ?_)
  refine (norm_sq_dotProduct_ofReal w (x n ω).ofLp).trans ?_
  rw [hre, him, zero_dotProduct]
  ring

end Eigenvector

section RightEigenvector

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {m : Type*} [Fintype m]
  [DecidableEq m] {𝒢 : Filtration ℕ m₀} {A G Γ : Matrix m m ℝ}
  {x ξ : ℕ → Ω → EuclideanSpace ℝ m} {v : m → ℂ} {lam : ℂ}

omit [DecidableEq m] in
 
theorem hermForm_conjugate (B S : Matrix m m ℝ) (u : m → ℂ) :
    hermForm u (B * S * Bᵀ) = hermForm ((B.map ((↑) : ℝ → ℂ))ᵀ *ᵥ u) S := by
  have h1 : (B * S * Bᵀ).map ((↑) : ℝ → ℂ) =
      B.map ((↑) : ℝ → ℂ) * S.map ((↑) : ℝ → ℂ) * (B.map ((↑) : ℝ → ℂ))ᵀ := by
    have h2 := Matrix.map_mul (L := B * S) (M := Bᵀ) (f := Complex.ofRealHom)
    have h3 := Matrix.map_mul (L := B) (M := S) (f := Complex.ofRealHom)
    exact h2.trans (congrArg (· * _) h3)
  have h4 : star ((B.map ((↑) : ℝ → ℂ))ᵀ *ᵥ u) = star u ᵥ* B.map ((↑) : ℝ → ℂ) := by
    rw [star_mulVec]
    congr 1
  rw [hermForm_apply, hermForm_apply, h1, h4, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]

omit [DecidableEq m] in
theorem hermForm_nonneg {S : Matrix m m ℝ} (hS : S.PosSemidef) (u : m → ℂ) :
    0 ≤ (hermForm u S).re := by
  have h1 (t : m → ℝ) : 0 ≤ t ⬝ᵥ S *ᵥ t := by
    have h := hS.dotProduct_mulVec_nonneg t
    rwa [star_trivial] at h
  rw [re_hermForm]
  exact add_nonneg (h1 _) (h1 _)

omit [DecidableEq m] in
 
theorem norm_sq_toLp_complex (u : m → ℂ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℂ m)‖ ^ 2 =
      ‖WithLp.toLp 2 fun i => (u i).re‖ ^ 2 + ‖WithLp.toLp 2 fun i => (u i).im‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

 
theorem exists_eventually_le_hermForm {W : ℕ → Matrix m m ℝ} {W₀ : Matrix m m ℝ}
    (hW₀ : W₀.PosDef) (h : Tendsto W atTop (𝓝 W₀)) :
    ∃ c, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : m → ℂ,
      c * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ m)‖ ^ 2 ≤ (hermForm u (W n)).re := by
  obtain ⟨c, hc, hle⟩ := CollapseRate.exists_pos_le_inner hW₀
  have h1 : Continuous (toEuclideanCLM (n := m) (𝕜 := ℝ)) :=
    (toEuclideanCLM (n := m) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have h2 := tendsto_iff_norm_sub_tendsto_zero.1 ((h1.tendsto W₀).comp h)
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [h2.eventually_le_const (half_pos hc)] with n hn u
  have h3 (t : m → ℝ) : c / 2 * ‖WithLp.toLp 2 t‖ ^ 2 ≤ t ⬝ᵥ W n *ᵥ t := by
    set y : EuclideanSpace ℝ m := WithLp.toLp 2 t with hy
    have h4 : t ⬝ᵥ W n *ᵥ t = ⟪y, toEuclideanCLM (n := m) (𝕜 := ℝ) (W n) y⟫ := by
      rw [inner_toEuclideanCLM]
    have h5 : ⟪y, toEuclideanCLM (n := m) (𝕜 := ℝ) (W n) y⟫ =
        ⟪y, toEuclideanCLM (n := m) (𝕜 := ℝ) W₀ y⟫ + ⟪y, (toEuclideanCLM (n := m) (𝕜 := ℝ) (W n) -
          toEuclideanCLM (n := m) (𝕜 := ℝ) W₀) y⟫ := by
      rw [← inner_add_right]
      congr 1
      exact (add_sub_cancel (toEuclideanCLM (n := m) (𝕜 := ℝ) W₀ y)
        (toEuclideanCLM (n := m) (𝕜 := ℝ) (W n) y)).symm
    have h6 : |⟪y, (toEuclideanCLM (n := m) (𝕜 := ℝ) (W n) -
        toEuclideanCLM (n := m) (𝕜 := ℝ) W₀) y⟫| ≤ c / 2 * ‖y‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h7 := (ContinuousLinearMap.le_opNorm (toEuclideanCLM (n := m) (𝕜 := ℝ) (W n) -
        toEuclideanCLM (n := m) (𝕜 := ℝ) W₀) y).trans
          (mul_le_mul_of_nonneg_right hn (norm_nonneg y))
      calc ‖y‖ * _ ≤ ‖y‖ * (c / 2 * ‖y‖) := mul_le_mul_of_nonneg_left h7 (norm_nonneg y)
        _ = c / 2 * ‖y‖ ^ 2 := by ring
    rw [h4, h5]
    linarith [hle y, neg_le_of_abs_le h6]
  rw [norm_sq_toLp_complex, re_hermForm, mul_add]
  exact add_le_add (h3 _) (h3 _)

omit [DecidableEq m] in
 
theorem norm_sq_star_dotProduct_le (u v : m → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℂ m)‖ ^ 2 *
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ m)‖ ^ 2 := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ m) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

variable [IsProbabilityMeasure μ]




theorem exists_rank_one_lower_bound (h : MatrixGainRecursion μ 𝒢 G A x ξ)
    (hv : (G * A).map ((↑) : ℝ → ℂ) *ᵥ v = lam • v) {c : ℝ} (hc : 0 ≤ c) {N : ℕ}
    (hN : ∀ n, N ≤ n → ∀ u : m → ℂ,
      c * ‖star u ⬝ᵥ v‖ ^ 2 ≤ (hermForm u (G * secondMoment μ (ξ n) * Gᵀ)).re) :
    ∃ t : ℕ → ℝ, (∀ n, 0 ≤ t n) ∧
      (∀ n (u : m → ℂ), t n * ‖star u ⬝ᵥ v‖ ^ 2 ≤ (hermForm u (secondMoment μ (x n))).re) ∧
      ∀ n, N ≤ n → t (n + 1) = ‖1 - ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * lam‖ ^ 2 * t n +
        (((n : ℝ) + 1)⁻¹) ^ 2 * c := by
  classical
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℕ → ℝ, t 0 = 0 ∧ ∀ n, t (n + 1) =
      ‖1 - ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * lam‖ ^ 2 * t n +
        if N ≤ n then (((n : ℝ) + 1)⁻¹) ^ 2 * c else 0 :=
    ⟨fun n => Nat.rec 0 (fun n t => ‖1 - ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * lam‖ ^ 2 * t +
      if N ≤ n then (((n : ℝ) + 1)⁻¹) ^ 2 * c else 0) n, rfl, fun n => rfl⟩
  refine ⟨t, fun n => ?_, fun n => ?_, fun n hn => by rw [ht, ite_eq_left hn]⟩
  · induction n with
    | zero => exact ht0.ge
    | succ n ih =>
      rw [ht]
      refine add_nonneg (mul_nonneg (sq_nonneg _) ih) ?_
      split_ifs
      · positivity
      · exact le_rfl
  · induction n with
    | zero =>
      intro u
      rw [ht0, zero_mul]
      exact hermForm_nonneg (AveragedLimit.secondMoment_posSemidef (h.memLp 0)) u
    | succ n ih =>
      intro u
      obtain ⟨K, hK⟩ : ∃ K : Matrix m m ℝ, K = 1 - ((n : ℝ) + 1)⁻¹ • (G * A) := ⟨_, rfl⟩
      have h1 : K.map ((↑) : ℝ → ℂ) *ᵥ v = (1 - ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * lam) • v := by
        have h2 : K.map ((↑) : ℝ → ℂ) =
            1 - ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • (G * A).map ((↑) : ℝ → ℂ) := by
          rw [hK]
          exact map_one_sub_smul _ _
        rw [h2, sub_mulVec, one_mulVec, smul_mulVec, hv, smul_smul, sub_smul, one_smul]
      have h3 : star ((K.map ((↑) : ℝ → ℂ))ᵀ *ᵥ u) ⬝ᵥ v =
          (1 - ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * lam) * (star u ⬝ᵥ v) := by
        have h4 : star ((K.map ((↑) : ℝ → ℂ))ᵀ *ᵥ u) = star u ᵥ* K.map ((↑) : ℝ → ℂ) := by
          rw [star_mulVec]
          congr 1
        rw [h4, ← dotProduct_mulVec, h1, dotProduct_smul, smul_eq_mul]
      have h5 := ih ((K.map ((↑) : ℝ → ℂ))ᵀ *ᵥ u)
      rw [h3, norm_mul, mul_pow] at h5
      rw [h.secondMoment_succ, ← hK, map_add, map_smul, hermForm_conjugate, Complex.add_re,
        Complex.smul_re, smul_eq_mul, ht, add_mul]
      refine add_le_add (by linarith) ?_
      split_ifs with hn
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hN n hn u) (sq_nonneg _)
      · rw [zero_mul]
        have h6 : (G * secondMoment μ (ξ n) * Gᵀ).PosSemidef := by
          have h7 := (AveragedLimit.secondMoment_posSemidef
            (h.memLp_noise n)).mul_mul_conjTranspose_same G
          rwa [conjTranspose_eq_transpose_of_trivial] at h7
        exact mul_nonneg (sq_nonneg _) (hermForm_nonneg h6 u)




theorem exists_log_le_of_right_eigenvector (h : MatrixGainRecursion μ 𝒢 G A x ξ) (hv0 : v ≠ 0)
    (hv : (G * A).map ((↑) : ℝ → ℂ) *ᵥ v = lam • v) (hlam : lam.re ≤ 1 / 2)
    (hΓ : Tendsto (fun n => secondMoment μ (ξ n)) atTop (𝓝 Γ)) (hG : (G * Γ * Gᵀ).PosDef) :
    ∃ c, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ u : m → ℂ, c * ‖star u ⬝ᵥ v‖ ^ 2 * Real.log n ≤
      n * ∫ ω, ‖u ⬝ᵥ fun i => ((x n ω i : ℝ) : ℂ)‖ ^ 2 ∂μ := by
  obtain ⟨c₁, hc₁, h1⟩ := exists_eventually_le_hermForm hG ((hΓ.const_mul G).mul_const Gᵀ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  have hB : 0 < ‖(WithLp.toLp 2 v : EuclideanSpace ℂ m)‖ ^ 2 := by
    have h2 : (WithLp.toLp 2 v : EuclideanSpace ℂ m) ≠ 0 := by
      intro h3
      exact hv0 (congrArg WithLp.ofLp h3)
    positivity
  obtain ⟨c, hc⟩ : ∃ c, c = c₁ / ‖(WithLp.toLp 2 v : EuclideanSpace ℂ m)‖ ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨t, ht0, ht, hts⟩ := exists_rank_one_lower_bound h hv hc0.le (N := N) fun n hn u => by
    refine le_trans ?_ (hN n hn u)
    calc c * ‖star u ⬝ᵥ v‖ ^ 2 ≤ c * (‖(WithLp.toLp 2 u : EuclideanSpace ℂ m)‖ ^ 2 *
          ‖(WithLp.toLp 2 v : EuclideanSpace ℂ m)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_sq_star_dotProduct_le u v) hc0.le
      _ = c₁ * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ m)‖ ^ 2 := by
          rw [hc, mul_comm (‖(WithLp.toLp 2 u : EuclideanSpace ℂ m)‖ ^ 2), ← mul_assoc,
            div_mul_cancel₀ _ hB.ne']
  have h4 : ∀ᶠ n : ℕ in atTop, c / 2 * Real.log n ≤ n * t n := by
    refine eventually_log_le_mul (a := 0) le_rfl (half_pos hc0).le (half_lt_self hc0) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have h5 : (0 : ℝ) < n + 1 := by positivity
    have h6 := one_sub_le_norm_one_sub_sq (inv_pos.2 h5).le hlam
    have h8 : ((n : ℝ) + 1) * ((((n : ℝ) + 1)⁻¹) ^ 2) = ((n : ℝ) + 1)⁻¹ := by field_simp
    have h9 : (n : ℝ) = ((n : ℝ) + 1) * (1 - ((n : ℝ) + 1)⁻¹) := by field_simp; ring
    rw [hts n hn, zero_add, mul_add, ← mul_assoc, ← mul_assoc, h8, mul_comm c]
    refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ (ht0 n)) _
    calc (n : ℝ) = ((n : ℝ) + 1) * (1 - ((n : ℝ) + 1)⁻¹) := h9
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 h5.le
  refine ⟨c / 2, half_pos hc0, ?_⟩
  filter_upwards [h4] with n hn u
  rw [integral_norm_sq_dotProduct (h.memLp n)]
  calc c / 2 * ‖star u ⬝ᵥ v‖ ^ 2 * Real.log n = c / 2 * Real.log n * ‖star u ⬝ᵥ v‖ ^ 2 := by ring
    _ ≤ n * t n * ‖star u ⬝ᵥ v‖ ^ 2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    _ = n * (t n * ‖star u ⬝ᵥ v‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ht n u) (Nat.cast_nonneg n)




theorem tendsto_mul_integral_atTop_of_right_eigenvector (h : MatrixGainRecursion μ 𝒢 G A x ξ)
    (hv0 : v ≠ 0) (hv : (G * A).map ((↑) : ℝ → ℂ) *ᵥ v = lam • v) (hlam : lam.re ≤ 1 / 2)
    (hΓ : Tendsto (fun n => secondMoment μ (ξ n)) atTop (𝓝 Γ)) (hG : (G * Γ * Gᵀ).PosDef) :
    Tendsto (fun n : ℕ => n * ∫ ω, ‖v ⬝ᵥ fun i => ((x n ω i : ℝ) : ℂ)‖ ^ 2 ∂μ) atTop atTop := by
  obtain ⟨c, hc, h1⟩ := exists_log_le_of_right_eigenvector h hv0 hv hlam hΓ hG
  have h2 : star v ⬝ᵥ v ≠ 0 := by rwa [Ne, dotProduct_star_self_eq_zero]
  exact tendsto_atTop_of_log_le (c := c * ‖star v ⬝ᵥ v‖ ^ 2) (by positivity)
    (h1.mono fun n hn => hn v)

end RightEigenvector

section Printed

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {m : Type*} [Fintype m] [DecidableEq m]




structure PrintedGainRecursion (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (G A : Matrix m m ℝ)
    (b : EuclideanSpace ℝ m) (θ Δ : ℕ → Ω → EuclideanSpace ℝ m) : Prop where
  measurable_start : StronglyMeasurable[𝒢 0] (θ 0)
  memLp_start : MemLp (θ 0) 2 μ
  measurable_noise : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (Δ (n + 1))
  memLp_noise : ∀ n, MemLp (Δ (n + 1)) 2 μ
  centred : ∀ n, μ[Δ (n + 1) | 𝒢 n] =ᵐ[μ] 0
  step : ∀ n ω, θ (n + 1) ω = θ n ω + ((n : ℝ) + 1)⁻¹ • toEuclideanCLM (n := m) (𝕜 := ℝ) G
    (toEuclideanCLM (n := m) (𝕜 := ℝ) A (θ n ω) - b + Δ (n + 1) ω)

namespace PrintedGainRecursion

variable {μ : Measure Ω} {𝒢 : Filtration ℕ m₀} {G A Γ : Matrix m m ℝ}
  {b ϑ : EuclideanSpace ℝ m} {θ Δ : ℕ → Ω → EuclideanSpace ℝ m} [IsProbabilityMeasure μ]

 
theorem error (h : PrintedGainRecursion μ 𝒢 G A b θ Δ)
    (hϑ : toEuclideanCLM (n := m) (𝕜 := ℝ) A ϑ = b) :
    MatrixGainRecursion μ 𝒢 G (-A) (fun n ω => θ n ω - ϑ) fun n => Δ (n + 1) where
  measurable_start := h.measurable_start.sub stronglyMeasurable_const
  memLp_start := h.memLp_start.sub (memLp_const ϑ)
  measurable_noise := h.measurable_noise
  memLp_noise := h.memLp_noise
  centred := h.centred
  step n ω := by
    have h1 : toEuclideanCLM (n := m) (𝕜 := ℝ) (-A) (θ n ω - ϑ) =
        b - toEuclideanCLM (n := m) (𝕜 := ℝ) A (θ n ω) := by
      rw [map_neg, ← hϑ, map_sub]
      change -toEuclideanCLM (n := m) (𝕜 := ℝ) A (θ n ω) -
        -toEuclideanCLM (n := m) (𝕜 := ℝ) A ϑ = _
      abel
    have h2 : Δ (n + 1) ω - (b - toEuclideanCLM (n := m) (𝕜 := ℝ) A (θ n ω)) =
        toEuclideanCLM (n := m) (𝕜 := ℝ) A (θ n ω) - b + Δ (n + 1) ω := by abel
    rw [h.step, h1, h2]
    abel

omit [DecidableEq m] in
theorem map_mul_neg (G A : Matrix m m ℝ) :
    (G * -A).map ((↑) : ℝ → ℂ) = -(G * A).map ((↑) : ℝ → ℂ) := by
  rw [Matrix.mul_neg]
  ext i j
  exact Complex.ofReal_neg _





theorem tendsto_atTop (h : PrintedGainRecursion μ 𝒢 G A b θ Δ)
    (hϑ : toEuclideanCLM (n := m) (𝕜 := ℝ) A ϑ = b) {w : m → ℂ} {lam : ℂ}
    (hw : star w ᵥ* (G * A).map ((↑) : ℝ → ℂ) = lam • star w) (hlam : -(1 / 2) ≤ lam.re)
    (hΓ : Tendsto (fun n => secondMoment μ (Δ (n + 1))) atTop (𝓝 Γ))
    (hpos : 0 < (star w ⬝ᵥ (G * Γ * Gᵀ).map ((↑) : ℝ → ℂ) *ᵥ w).re) :
    Tendsto (fun n : ℕ => n * ∫ ω, ‖w ⬝ᵥ fun i => (((θ n ω - ϑ) i : ℝ) : ℂ)‖ ^ 2 ∂μ)
      atTop atTop := by
  refine tendsto_mul_integral_atTop (lam := -lam) (h.error hϑ) ?_ ?_ hΓ hpos
  · rw [map_mul_neg, vecMul_neg, hw, neg_smul]
  · rw [Complex.neg_re]
    linarith




theorem tendsto_atTop_of_right_eigenvector (h : PrintedGainRecursion μ 𝒢 G A b θ Δ)
    (hϑ : toEuclideanCLM (n := m) (𝕜 := ℝ) A ϑ = b) {v : m → ℂ} {lam : ℂ} (hv0 : v ≠ 0)
    (hv : (G * A).map ((↑) : ℝ → ℂ) *ᵥ v = lam • v) (hlam : -(1 / 2) ≤ lam.re)
    (hΓ : Tendsto (fun n => secondMoment μ (Δ (n + 1))) atTop (𝓝 Γ))
    (hG : (G * Γ * Gᵀ).PosDef) :
    Tendsto (fun n : ℕ => n * ∫ ω, ‖v ⬝ᵥ fun i => (((θ n ω - ϑ) i : ℝ) : ℂ)‖ ^ 2 ∂μ)
      atTop atTop := by
  refine tendsto_mul_integral_atTop_of_right_eigenvector (lam := -lam) (h.error hϑ) hv0 ?_ ?_ hΓ hG
  · rw [map_mul_neg, neg_mulVec, hv, neg_smul]
  · rw [Complex.neg_re]
    linarith



theorem tendsto_atTop_of_isSymm (h : PrintedGainRecursion μ 𝒢 G A b θ Δ)
    (hϑ : toEuclideanCLM (n := m) (𝕜 := ℝ) A ϑ = b) (hs : (G * A).IsSymm) {v : m → ℂ} {lam : ℂ}
    (hv : (G * A).map ((↑) : ℝ → ℂ) *ᵥ v = lam • v) (hlam : -(1 / 2) ≤ lam.re)
    (hΓ : Tendsto (fun n => secondMoment μ (Δ (n + 1))) atTop (𝓝 Γ))
    (hpos : 0 < (star v ⬝ᵥ (G * Γ * Gᵀ).map ((↑) : ℝ → ℂ) *ᵥ v).re) :
    Tendsto (fun n : ℕ => n * ∫ ω, ‖v ⬝ᵥ fun i => (((θ n ω - ϑ) i : ℝ) : ℂ)‖ ^ 2 ∂μ)
      atTop atTop := by
  refine h.tendsto_atTop hϑ (lam := star lam) ?_ (by simpa using hlam) hΓ hpos
  have h1 : ((G * A).map ((↑) : ℝ → ℂ))ᴴ = (G * A).map ((↑) : ℝ → ℂ) := by
    ext i j
    rw [conjTranspose_apply, map_apply, map_apply, ← hs.apply i j]
    exact Complex.conj_ofReal _
  rw [← h1, ← star_mulVec, hv, star_smul]




theorem existsUnique_tendsto (h : PrintedGainRecursion μ 𝒢 G A b θ Δ)
    (hϑ : toEuclideanCLM (n := m) (𝕜 := ℝ) A ϑ = b)
    (hGA : ∀ z ∈ spectrum ℂ ((G * A).map Complex.ofRealHom), z.re < -(1 / 2))
    (hΓ : Tendsto (fun n => secondMoment μ (Δ (n + 1))) atTop (𝓝 Γ)) :
    ∃! V, (G * A + (1 / 2 : ℝ) • 1) * V + V * (G * A + (1 / 2 : ℝ) • 1)ᵀ + G * Γ * Gᵀ = 0 ∧
      Tendsto (fun n : ℕ => (n : ℝ) • secondMoment μ fun ω => θ n ω - ϑ) atTop (𝓝 V) := by
  have h1 : ∀ z ∈ spectrum ℂ ((G * -A).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re := by
    intro z hz
    have h2 : (G * -A).map Complex.ofRealHom = -(G * A).map Complex.ofRealHom := map_mul_neg G A
    rw [h2, ← spectrum.neg_eq, Set.mem_neg] at hz
    have h3 := hGA _ hz
    rw [Complex.neg_re] at h3
    linarith
  obtain ⟨V, hV, -⟩ := stable_unique (lyapunovShift (G * -A)) (G * Γ * Gᵀ)
    (lyapunovShift_spectrum_re h1)
  have h4 : lyapunovShift (G * -A) = -(G * A + (1 / 2 : ℝ) • 1) := by
    rw [lyapunovShift, Matrix.mul_neg, one_div]
    abel
  refine ⟨V, ⟨?_, (h.error hϑ).tendsto_secondMoment h1 hΓ hV⟩, fun V' hV' =>
    tendsto_nhds_unique hV'.2 ((h.error hϑ).tendsto_secondMoment h1 hΓ hV)⟩
  change lyapunovShift (G * -A) * V + V * (lyapunovShift (G * -A))ᵀ = G * Γ * Gᵀ at hV
  rw [← hV, h4, transpose_neg, Matrix.neg_mul, Matrix.mul_neg]
  abel



theorem error_scalar {g : ℝ} (h : PrintedGainRecursion μ 𝒢 (g • 1) (-1) b θ Δ) :
    MatrixGainRecursion μ 𝒢 (g • 1) 1 (fun n ω => θ n ω + b) fun n => Δ (n + 1) := by
  have h1 : toEuclideanCLM (n := m) (𝕜 := ℝ) (-1) (-b) = b := by
    have h3 : toEuclideanCLM (n := m) (𝕜 := ℝ) (-1) = -1 := by rw [map_neg, map_one]
    rw [h3]
    exact neg_neg b
  have h2 := h.error h1
  rw [neg_neg] at h2
  simpa only [sub_neg_eq_add] using h2




theorem tendsto_scalar_gain {g : ℝ} (h : PrintedGainRecursion μ 𝒢 (g • 1) (-1) b θ Δ)
    (hg : 1 / 2 < g) (hΓ : Tendsto (fun n => secondMoment μ (Δ (n + 1))) atTop (𝓝 Γ)) :
    Tendsto (fun n : ℕ => (n : ℝ) • secondMoment μ fun ω => θ n ω + b) atTop
      (𝓝 ((g ^ 2 / (2 * g - 1)) • Γ)) := by
  have h0 : 2 * g - 1 ≠ 0 := by linarith
  refine h.error_scalar.tendsto_secondMoment (V := (g ^ 2 / (2 * g - 1)) • Γ) ?_ hΓ ?_
  · intro z hz
    have h1 : ((g • 1 * 1 : Matrix m m ℝ)).map Complex.ofRealHom =
        algebraMap ℂ (Matrix m m ℂ) (g : ℂ) := by
      ext i j
      rw [Matrix.mul_one, map_apply, Matrix.smul_apply, Matrix.one_apply, algebraMap_matrix_apply]
      split_ifs <;> simp
    rw [h1] at hz
    rcases isEmpty_or_nonempty m with hm | hm
    · exact absurd hz (by simp [spectrum.of_subsingleton])
    · rw [spectrum.scalar_eq, Set.mem_singleton_iff] at hz
      rw [hz, Complex.ofReal_re]
      linarith
  · rw [lyapunovShift, Matrix.mul_one, transpose_sub, transpose_smul, transpose_smul,
      transpose_one, ← sub_smul, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one,
      smul_smul, ← add_smul, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one,
      smul_smul]
    congr 1
    calc _ = (2 * g - 1) * (g ^ 2 / (2 * g - 1)) := by ring
      _ = g * g := by rw [mul_div_cancel₀ _ h0, sq]




theorem tendsto_atTop_scalar_gain {g : ℝ} (h : PrintedGainRecursion μ 𝒢 (g • 1) (-1) b θ Δ)
    (hg0 : 0 < g) (hg : g ≤ 1 / 2)
    (hΓ : Tendsto (fun n => secondMoment μ (Δ (n + 1))) atTop (𝓝 Γ)) {u : m → ℝ}
    (hpos : 0 < u ⬝ᵥ Γ *ᵥ u) :
    Tendsto (fun n : ℕ => n * ∫ ω, (u ⬝ᵥ (θ n ω + b).ofLp) ^ 2 ∂μ) atTop atTop := by
  refine tendsto_mul_integral_sq_atTop h.error_scalar (r := g) ?_ hg hΓ ?_
  · rw [Matrix.mul_one, vecMul_smul, vecMul_one]
  · rw [transpose_smul, transpose_one, smul_mul_assoc, Matrix.one_mul, mul_smul_comm,
      Matrix.mul_one, smul_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (mul_pos hg0 hg0) hpos

end PrintedGainRecursion

end Printed

section PersistentRule

variable {w : StepWeights} {a g : ℝ}



theorem tendsto_mul_sampleFactor_atTop (ha : 0 ≤ a) (hg0 : 0 < g) (hg : g ≤ 1 / 2)
    (hw : ∀ i, w i = g / (a + i + 1)) :
    Tendsto (fun n : ℕ => n * w.sampleFactor n) atTop atTop := by
  have hg2 : 0 < g ^ 2 := by positivity
  refine tendsto_atTop_of_log_le (half_pos hg2) (eventually_log_le_mul ha (half_pos hg2).le
    (half_lt_self hg2) (.of_forall fun n => ?_))
  have h1 : (0 : ℝ) < a + n + 1 := by positivity
  have h2 : (a + n + 1) * w.sampleFactor (n + 1) - ((a + n) * w.sampleFactor n +
      g ^ 2 * (a + n + 1)⁻¹) =
        (1 - 2 * g + g ^ 2 * (a + n + 1)⁻¹) * w.sampleFactor n := by
    rw [w.sampleFactor_succ, hw]
    field_simp
    ring
  have h3 : 0 ≤ (1 - 2 * g + g ^ 2 * (a + n + 1)⁻¹) * w.sampleFactor n :=
    mul_nonneg (add_nonneg (by linarith) (by positivity)) (w.sampleFactor_mem n).1
  linarith

universe u




theorem tendsto_mul_integral_sampleMean_atTop (ha : 0 ≤ a) (hg0 : 0 < g) (hg : g ≤ 1 / 2)
    (hw : ∀ i, w i = g / (a + i + 1)) {E : Type u} [MeasurableSpace E] (Q₀ P : Measure E)
    [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Φ : E → H} (hΦ : StronglyMeasurable Φ) (h0 : Integrable Φ Q₀)
    (hi : MemLp Φ 2 P) (hv : 0 < featureVariance P Φ) :
    Tendsto (fun n : ℕ => n * ∫ ω, ‖w.sampleMean Q₀ Φ n ω - ∫ y, Φ y ∂P‖ ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_)
    ((tendsto_mul_sampleFactor_atTop ha hg0 hg hw).atTop_mul_const hv)
  rw [w.integral_sampleMean_sub_sq Q₀ P hΦ h0 hi, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg n)

end PersistentRule

end CovarianceLoss.GaussianInterval
