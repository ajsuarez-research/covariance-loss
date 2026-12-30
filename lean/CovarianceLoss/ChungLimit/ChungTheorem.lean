import CovarianceLoss.ChungLimit.ArbitraryStart





















namespace CovarianceLoss.ChungLimit

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.DriftConvergence Asymptotics
open scoped Topology ENNReal NNReal Nat







structure ChungAssumptions (κ : Kernel ℝ ℝ) (α θ α₁ σ : ℝ) : Prop where
  sign : ∀ x, x ≠ θ → 0 < (x - θ) * (meanResponse κ x - α)
  slope_pos : 0 < α₁
  slope : (fun x => meanResponse κ x - α - α₁ * (x - θ)) =o[𝓝 θ] fun x => x - θ
  separated : ∀ δ > 0, ∃ m > 0, ∀ x, δ < |x - θ| → m ≤ |meanResponse κ x - α|
  variance : ∀ x, ∫ y, (y - meanResponse κ x) ^ 2 ∂(κ x) = σ ^ 2
  bounded : ∀ R, ∃ C, ∀ x, |x| ≤ R → |meanResponse κ x| ≤ C
  growth : ∃ a > 0, ∃ b R, ∀ x, R ≤ |x| → a ≤ meanResponse κ x / x ∧ meanResponse κ x / x ≤ b
  memLp : ∀ (x : ℝ) (p : ℕ), MemLp id p (κ x)
  moments : ∀ p : ℕ, Even p → ∃ C, ∀ x, ∫ y, (y - meanResponse κ x) ^ p ∂(κ x) ≤ C

 
noncomputable def lowerSlope (κ : Kernel ℝ ℝ) (α θ : ℝ) : ℝ :=
  ⨅ x : {x : ℝ // x ≠ θ}, (meanResponse κ x - α) / (x - θ)

variable {κ : Kernel ℝ ℝ} {α θ α₁ σ : ℝ}

namespace ChungAssumptions

 
theorem exists_near (h : ChungAssumptions κ α θ α₁ σ) :
    ∃ d > 0, ∀ x, |x - θ| < d → α₁ / 2 * |x - θ| ≤ |meanResponse κ x - α| ∧
      |meanResponse κ x - α| ≤ 2 * α₁ * |x - θ| := by
  have h1 := h.slope.def (show 0 < α₁ / 2 by linarith [h.slope_pos])
  obtain ⟨d, hd, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨d, hd, fun x hx => ?_⟩
  have h3 := h2 (show dist x θ < d by rwa [Real.dist_eq])
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h3
  have h4 : |α₁ * (x - θ)| = α₁ * |x - θ| := by rw [abs_mul, abs_of_pos h.slope_pos]
  have h5 := abs_sub_abs_le_abs_sub (α₁ * (x - θ)) (meanResponse κ x - α)
  have h6 := abs_sub_abs_le_abs_sub (meanResponse κ x - α) (α₁ * (x - θ))
  rw [abs_sub_comm (α₁ * (x - θ))] at h5
  have h7 : 0 ≤ α₁ * |x - θ| := mul_nonneg h.slope_pos.le (abs_nonneg _)
  constructor <;> linarith

 
theorem exists_far (h : ChungAssumptions κ α θ α₁ σ) :
    ∃ k > 0, ∃ L R, ∀ x, R ≤ |x| → k * |x - θ| ≤ |meanResponse κ x - α| ∧
      |meanResponse κ x - α| ≤ L * |x - θ| := by
  obtain ⟨a, ha, b, R, hR⟩ := h.growth
  refine ⟨a / 4, by positivity, 2 * (b + a), max R (max 1 (max (2 * |θ|) (2 * |α| / a))),
    fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.1 hx
  obtain ⟨h3, h4⟩ := max_le_iff.1 h2
  obtain ⟨h5, h6⟩ := max_le_iff.1 h4
  rw [div_le_iff₀ ha] at h6
  obtain ⟨h7, h8⟩ := hR x h1
  have hx0 : 0 < |x| := by linarith
  have hx1 : x ≠ 0 := abs_pos.1 hx0
  have h9 : |meanResponse κ x| = meanResponse κ x / x * |x| := by
    have h10 : 0 < meanResponse κ x / x := ha.trans_le h7
    rw [← abs_of_pos h10, abs_div, div_mul_cancel₀ _ hx0.ne']
  have h10 : a * |x| ≤ |meanResponse κ x| := by
    rw [h9]
    exact mul_le_mul_of_nonneg_right h7 hx0.le
  have h11 : |meanResponse κ x| ≤ b * |x| := by
    rw [h9]
    exact mul_le_mul_of_nonneg_right h8 hx0.le
  have h12 := abs_sub_abs_le_abs_sub (meanResponse κ x) α
  have h13 := abs_sub (meanResponse κ x) α
  have h14 := abs_sub_abs_le_abs_sub x θ
  have h15 := abs_sub x θ
  have h16 : 0 < b := ha.trans_le (h7.trans h8)
  constructor
  · nlinarith [abs_nonneg θ]
  · have h17 : |x| / 2 ≤ |x - θ| := by linarith
    have h18 : (b + a) * |x| ≤ 2 * (b + a) * |x - θ| := by nlinarith
    linarith



theorem exists_linear_bounds (h : ChungAssumptions κ α θ α₁ σ) :
    ∃ k > 0, ∃ L, ∀ x, k * |x - θ| ≤ |meanResponse κ x - α| ∧
      |meanResponse κ x - α| ≤ L * |x - θ| := by
  obtain ⟨d, hd, hnear⟩ := h.exists_near
  obtain ⟨k, hk, L, R, hfar⟩ := h.exists_far
  obtain ⟨m, hm, hsep⟩ := h.separated (d / 2) (by positivity)
  obtain ⟨C, hC⟩ := h.bounded R
  have hS : 0 < |R| + |θ| + 1 := by positivity
  refine ⟨min (α₁ / 2) (min k (m / (|R| + |θ| + 1))),
    lt_min (by linarith [h.slope_pos]) (lt_min hk (by positivity)),
    max (2 * α₁) (max L ((|C| + |α|) / d)), fun x => ?_⟩
  have h0 := abs_nonneg (x - θ)
  have hl : ∀ {a b : ℝ}, a ≤ b → a * |x - θ| ≤ b * |x - θ| := fun hab =>
    mul_le_mul_of_nonneg_right hab h0
  rcases lt_or_ge |x - θ| d with h1 | h1
  · obtain ⟨h2, h3⟩ := hnear x h1
    exact ⟨(hl (min_le_left _ _)).trans h2, h3.trans (hl (le_max_left _ _))⟩
  rcases le_or_gt R |x| with h2 | h2
  · obtain ⟨h3, h4⟩ := hfar x h2
    exact ⟨(hl ((min_le_right _ _).trans (min_le_left _ _))).trans h3,
      h4.trans (hl ((le_max_left _ _).trans (le_max_right _ _)))⟩
  · have h3 := hsep x (by linarith)
    have h4 := hC x h2.le
    have h5 : |x - θ| ≤ |R| + |θ| + 1 := by
      have h6 := abs_sub x θ
      have h7 := le_abs_self R
      linarith
    constructor
    · refine (hl ((min_le_right _ _).trans (min_le_right _ _))).trans (le_trans ?_ h3)
      rw [div_mul_eq_mul_div, div_le_iff₀ hS]
      exact mul_le_mul_of_nonneg_left h5 hm.le
    · refine le_trans ?_ (hl ((le_max_right _ _).trans (le_max_right _ _)))
      have h6 := abs_sub (meanResponse κ x) α
      have h7 := le_abs_self C
      calc |meanResponse κ x - α| ≤ |C| + |α| := by linarith
        _ = (|C| + |α|) / d * d := by rw [div_mul_cancel₀ _ hd.ne']
        _ ≤ (|C| + |α|) / d * |x - θ| := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem mean_root (h : ChungAssumptions κ α θ α₁ σ) : meanResponse κ θ = α := by
  obtain ⟨k, -, L, hL⟩ := h.exists_linear_bounds
  have h1 := (hL θ).2
  rw [sub_self, abs_zero, mul_zero] at h1
  linarith [abs_nonpos_iff.1 h1]

variable [IsMarkovKernel κ]



theorem exists_responseBounds (h : ChungAssumptions κ α θ α₁ σ) :
    ∃ L, ResponseBounds κ α θ (lowerSlope κ α θ) L := by
  obtain ⟨k, hk, L, hL⟩ := h.exists_linear_bounds
  have hratio : ∀ x, x ≠ θ → k ≤ (meanResponse κ x - α) / (x - θ) := fun x hx => by
    have h1 := h.sign x hx
    have h2 : 0 < |x - θ| := abs_pos.2 (sub_ne_zero.2 hx)
    have h3 : (meanResponse κ x - α) / (x - θ) = |meanResponse κ x - α| / |x - θ| := by
      rw [← abs_div, abs_of_pos]
      have h4 : (meanResponse κ x - α) / (x - θ) =
          (x - θ) * (meanResponse κ x - α) / (x - θ) ^ 2 := by
        have := sub_ne_zero.2 hx
        field_simp
      rw [h4]
      have := sub_ne_zero.2 hx
      positivity
    rw [h3, le_div_iff₀ h2]
    exact (hL x).1
  have hbdd : BddBelow (Set.range fun x : {x : ℝ // x ≠ θ} =>
      (meanResponse κ x - α) / ((x : ℝ) - θ)) := by
    refine ⟨k, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hratio x x.2
  have : Nonempty {x : ℝ // x ≠ θ} := ⟨⟨θ + 1, by simp⟩⟩
  refine ⟨L, hk.trans_le (le_ciInf fun x => hratio x x.2), fun x => ?_, fun x => (hL x).2,
    h.memLp, fun p => ?_⟩
  · rcases eq_or_ne x θ with rfl | hx
    · simp
    · have h1 : lowerSlope κ α θ ≤ (meanResponse κ x - α) / (x - θ) :=
        ciInf_le hbdd (⟨x, hx⟩ : {x : ℝ // x ≠ θ})
      have h2 : x - θ ≠ 0 := sub_ne_zero.2 hx
      calc lowerSlope κ α θ * (x - θ) ^ 2
          ≤ (meanResponse κ x - α) / (x - θ) * (x - θ) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (x - θ) * (meanResponse κ x - α) := by
            field_simp
  · obtain ⟨C, hC⟩ := h.moments (2 * p) (even_two_mul p)
    refine ⟨1 + C, fun x => ?_⟩
    have hm : ∀ p : ℕ, MemLp (fun y => y - meanResponse κ x) p (κ x) := fun p =>
      (h.memLp x p).sub (memLp_const _)
    have i1 := integrable_abs_pow hm p
    have i2 : Integrable (fun y => (y - meanResponse κ x) ^ (2 * p)) (κ x) := by
      simpa using integrable_pow_mul_pow hm hm (2 * p) 0
    have h1 := integral_mono i1 ((integrable_const (1 : ℝ)).add i2) fun y => by
      simp only [Pi.add_apply]
      have h2 : (y - meanResponse κ x) ^ (2 * p) = (|y - meanResponse κ x| ^ p) ^ 2 := by
        rw [← pow_mul, mul_comm p 2, pow_mul, pow_mul, sq_abs]
      rw [h2]
      nlinarith [sq_nonneg (|y - meanResponse κ x| ^ p - 1)]
    simp only [Pi.add_apply] at h1
    rw [integral_add (integrable_const _) i2, integral_const, probReal_univ, one_smul] at h1
    linarith [hC x]

end ChungAssumptions

section Theorem9

variable [IsMarkovKernel κ] {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {c : ℝ} {x y : ℕ → Ω → ℝ}

theorem half_lt_mul_of_lt {K c : ℝ} (hK : 0 < K) (hc : 1 / (2 * K) < c) : 1 / 2 < c * K := by
  rw [div_lt_iff₀ (by positivity)] at hc
  linarith





theorem chung_moments (h : ChungAssumptions κ α θ α₁ σ) (hy : HasResponseLaw x y (fun _ => κ) μ)
    (hstep : ∀ n : ℕ, ∀ᵐ ω ∂μ, x (n + 1) ω = x n ω - c / ((n : ℝ) + 1) * (y n ω - α))
    (hc : 1 / (2 * lowerSlope κ α θ) < c) (h0 : ∀ p : ℕ, MemLp (x 0) p μ) (r : ℕ) :
    Tendsto (fun n : ℕ => √((n : ℝ) + 1) ^ r * ∫ ω, (x n ω - θ) ^ r ∂μ) atTop
      (𝓝 (normalMoment (σ ^ 2 * c ^ 2 / (2 * α₁ * c - 1)) r)) := by
  obtain ⟨L, hL⟩ := h.exists_responseBounds
  have hx : RobbinsMonro μ κ α c x y := ⟨fun n => (hy n).comp_right, hstep⟩
  refine (hx.tendsto_integral_normalizedError_pow hL h0 (half_lt_mul_of_lt hL.lower_pos hc)
    h.slope (by simp only [h.variance]; exact tendsto_const_nhds) r).congr fun n => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact mul_pow _ _ _

 
theorem chung_moments_odd (h : ChungAssumptions κ α θ α₁ σ)
    (hy : HasResponseLaw x y (fun _ => κ) μ)
    (hstep : ∀ n : ℕ, ∀ᵐ ω ∂μ, x (n + 1) ω = x n ω - c / ((n : ℝ) + 1) * (y n ω - α))
    (hc : 1 / (2 * lowerSlope κ α θ) < c) (h0 : ∀ p : ℕ, MemLp (x 0) p μ) (s : ℕ) :
    Tendsto (fun n : ℕ => √((n : ℝ) + 1) ^ (2 * s + 1) * ∫ ω, (x n ω - θ) ^ (2 * s + 1) ∂μ) atTop
      (𝓝 0) := by
  have h1 := chung_moments h hy hstep hc h0 (2 * s + 1)
  rwa [normalMoment_odd] at h1



theorem chung_moments_even (h : ChungAssumptions κ α θ α₁ σ)
    (hy : HasResponseLaw x y (fun _ => κ) μ)
    (hstep : ∀ n : ℕ, ∀ᵐ ω ∂μ, x (n + 1) ω = x n ω - c / ((n : ℝ) + 1) * (y n ω - α))
    (hc : 1 / (2 * lowerSlope κ α θ) < c) (h0 : ∀ p : ℕ, MemLp (x 0) p μ) (s : ℕ) :
    Tendsto (fun n : ℕ => √((n : ℝ) + 1) ^ (2 * s) * ∫ ω, (x n ω - θ) ^ (2 * s) ∂μ) atTop
      (𝓝 ((σ ^ 2 * c ^ 2 / (2 * α₁ * c - 1)) ^ s * ((2 * s - 1)‼ : ℕ))) := by
  have h1 := chung_moments h hy hstep hc h0 (2 * s)
  rwa [normalMoment_even] at h1




theorem chung_normal_limit (h : ChungAssumptions κ α θ α₁ σ)
    (hy : HasResponseLaw x y (fun _ => κ) μ)
    (hstep : ∀ n : ℕ, ∀ᵐ ω ∂μ, x (n + 1) ω = x n ω - c / ((n : ℝ) + 1) * (y n ω - α))
    (hc : 1 / (2 * lowerSlope κ α θ) < c)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (σ ^ 2 * c ^ 2 / (2 * α₁ * c - 1)).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => √((n : ℝ) + 1) * (x n ω - θ)) atTop Z (fun _ => μ)
      P' := by
  obtain ⟨L, hL⟩ := h.exists_responseBounds
  exact tendstoInDistribution_normalizedError hy hstep hL (half_lt_mul_of_lt hL.lower_pos hc)
    h.slope (by simp only [h.variance]; exact tendsto_const_nhds) hZ

end Theorem9

end CovarianceLoss.ChungLimit
