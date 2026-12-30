import CovarianceLoss.GaussianInterval.DirichletExponential
import CovarianceLoss.GaussianInterval.PosteriorConverse
import CovarianceLoss.GaussianInterval.TriggerCoverage
import CovarianceLoss.GaussianInterval.UniformBridgeLimit


















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling CovarianceLoss.TraceClass

open scoped ENNReal NNReal Topology

section Truncation

 
noncomputable def truncExp (u κ x : ℝ) : ℝ := Real.exp (min (u * x) κ)

theorem measurable_truncExp (u κ : ℝ) : Measurable (truncExp u κ) := by
  unfold truncExp
  fun_prop

theorem truncExp_pos (u κ x : ℝ) : 0 < truncExp u κ x := Real.exp_pos _

theorem truncExp_le (u κ x : ℝ) : truncExp u κ x ≤ Real.exp κ :=
  Real.exp_le_exp.2 (min_le_right _ _)

theorem truncExp_sub_le (u κ x y : ℝ) :
    truncExp u κ x - truncExp u κ y ≤ Real.exp κ * (|u| * |x - y|) := by
  set p := min (u * x) κ
  set r := min (u * y) κ
  have h1 : p - r ≤ |u| * |x - y| := by
    have h2 := (le_abs_self (p - r)).trans (abs_min_sub_min_le_max (u * x) κ (u * y) κ)
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← mul_sub, abs_mul] at h2
    exact h2
  have h2 : Real.exp p - Real.exp r ≤ Real.exp p * (p - r) := by
    have h3 := Real.add_one_le_exp (r - p)
    have h4 : Real.exp r = Real.exp p * Real.exp (r - p) := by rw [← Real.exp_add]; ring_nf
    rw [h4]
    nlinarith [Real.exp_pos p]
  rcases le_total (p - r) 0 with h | h
  · have h3 : Real.exp p ≤ Real.exp r := Real.exp_le_exp.2 (by linarith)
    exact (sub_nonpos.2 h3).trans (by positivity)
  · exact h2.trans (mul_le_mul (truncExp_le u κ x) h1 h (Real.exp_pos κ).le)

theorem abs_truncExp_sub_le (u κ x y : ℝ) :
    |truncExp u κ x - truncExp u κ y| ≤ Real.exp κ * (|u| * |x - y|) := by
  rw [abs_le]
  have h1 := truncExp_sub_le u κ x y
  have h2 := truncExp_sub_le u κ y x
  rw [abs_sub_comm y x] at h2
  constructor <;> linarith

theorem truncExp_le_exp (u κ x : ℝ) : truncExp u κ x ≤ Real.exp (u * x) :=
  Real.exp_le_exp.2 (min_le_left _ _)

theorem exp_sub_truncExp_le (u κ x : ℝ) :
    Real.exp (u * x) - truncExp u κ x ≤ Real.exp (-κ) * Real.exp (2 * u * x) := by
  rw [truncExp]
  rcases le_total (u * x) κ with h | h
  · rw [min_eq_left h, sub_self]
    positivity
  · rw [min_eq_right h, ← Real.exp_add]
    have h1 : Real.exp (u * x) ≤ Real.exp (-κ + 2 * u * x) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos κ]

 
theorem abs_integral_exp_sub_truncExp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {u κ A : ℝ}
    (hi1 : Integrable (fun ω => Real.exp (u * X ω)) μ)
    (hi2 : Integrable (fun ω => Real.exp (2 * u * X ω)) μ)
    (hA : ∫ ω, Real.exp (2 * u * X ω) ∂μ ≤ A) :
    |∫ ω, Real.exp (u * X ω) ∂μ - ∫ ω, truncExp u κ (X ω) ∂μ| ≤ Real.exp (-κ) * A := by
  have hi3 : Integrable (fun ω => truncExp u κ (X ω)) μ :=
    Integrable.of_bound ((measurable_truncExp u κ).comp hX).aestronglyMeasurable (Real.exp κ)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (truncExp_pos _ _ _).le]
        exact truncExp_le _ _ _)
  rw [← integral_sub hi1 hi3, abs_of_nonneg (integral_nonneg fun ω =>
    sub_nonneg.2 (truncExp_le_exp u κ (X ω)))]
  calc ∫ ω, (Real.exp (u * X ω) - truncExp u κ (X ω)) ∂μ ≤
        ∫ ω, Real.exp (-κ) * Real.exp (2 * u * X ω) ∂μ :=
        integral_mono (hi1.sub hi3) (hi2.const_mul _) fun ω => exp_sub_truncExp_le u κ (X ω)
    _ = Real.exp (-κ) * ∫ ω, Real.exp (2 * u * X ω) ∂μ := integral_const_mul _ _
    _ ≤ Real.exp (-κ) * A := mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le

end Truncation

section Uniform



theorem integral_exp_centred_le {E : Type*} [MeasurableSpace E] {s : ℝ} (hs : 0 < s) (q : Measure E)
    [IsProbabilityMeasure q] {f : E → ℝ} (hf : Measurable f) {b : ℝ} (hfb : ∀ x, |f x| ≤ b) {u : ℝ}
    (hu : |u| * (2 * b) < √s / 2) :
    Integrable (fun M : ProbabilityMeasure E =>
        Real.exp (u * (√s * (∫ x, f x ∂(M : Measure E) - ∫ x, f x ∂q)))) (stickLaw s hs q) ∧
      ∫ M : ProbabilityMeasure E, Real.exp (u * (√s * (∫ x, f x ∂(M : Measure E) - ∫ x, f x ∂q)))
        ∂(stickLaw s hs q) ≤ Real.exp (u ^ 2 * b ^ 2) := by
  have hq := abs_integral_le_of_abs_le (q := q) hfb
  have hi (p : Measure E) [IsProbabilityMeasure p] : Integrable f p :=
    Integrable.of_bound hf.aestronglyMeasurable b (ae_of_all _ hfb)
  have hL : MemLp f 2 q := MemLp.of_bound hf.aestronglyMeasurable b (ae_of_all _ hfb)
  have h1 (M : ProbabilityMeasure E) : ∫ x, f x ∂(M : Measure E) - ∫ x, f x ∂q =
      ∫ x, (f x - ∫ y, f y ∂q) ∂(M : Measure E) := by
    rw [integral_sub (hi _) (integrable_const _), integral_const, probReal_univ, one_smul]
  have hg : Measurable fun x => f x - ∫ y, f y ∂q := hf.sub_const _
  have hgb (x : E) : |f x - ∫ y, f y ∂q| ≤ 2 * b := by
    refine (abs_sub _ _).trans ?_
    linarith [hfb x]
  have h0 : ∫ x, (f x - ∫ y, f y ∂q) ∂q = 0 := by
    rw [integral_sub (hi q) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  simp only [h1]
  refine ⟨integrable_exp_mean hs q hg hgb u,
    (integral_exp_stickLaw_le hs q hg hgb h0 hu).trans (Real.exp_le_exp.2 ?_)⟩
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)
  rw [← variance_eq_integral hf.aemeasurable]
  exact variance_le_sq_of_abs_le hf hfb





theorem uniform_laplace_limit {b t ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (s : ℝ) (hs : 0 < s), s₀ ≤ s →
      ∀ {E : Type*} [MeasurableSpace E] (q : Measure E) [IsProbabilityMeasure q] (f : E → ℝ),
        Measurable f → (∀ x, |f x| ≤ b) → ∀ u : ℝ, |u| ≤ t →
          |∫ M, Real.exp (u * (√s * (∫ x, f x ∂((M : ProbabilityMeasure E) : Measure E) -
              ∫ x, f x ∂q))) ∂(stickLaw s hs q) - Real.exp (u ^ 2 * Var[f; q] / 2)| ≤ ε := by
  set T := max t 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  set A := Real.exp ((2 * T) ^ 2 * b ^ 2)
  have hA : 0 < A := Real.exp_pos _
  set κ := Real.log (3 * A / ε)
  have hκ : Real.exp (-κ) * A = ε / 3 := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  set L := Real.exp κ * T
  have hL : 0 < L := by positivity
  obtain ⟨s₁, hs₁, h1⟩ := uniform_scalar_limit hb (div_pos hε (mul_pos three_pos hL))
  refine ⟨max s₁ ((8 * T * b + 1) ^ 2), lt_max_of_lt_left hs₁,
    fun s hs hs₀ E _ q _ f hf hfb u hu => ?_⟩
  have huT : |u| ≤ T := hu.trans (le_max_left _ _)
  have hsq : 8 * T * b + 1 ≤ √s := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hs₀)
  have hu2 : |2 * u| * (2 * b) < √s / 2 := by
    rw [abs_mul, abs_two]
    have h2 : |u| * b ≤ T * b := mul_le_mul_of_nonneg_right huT hb
    nlinarith
  have hu1 : |u| * (2 * b) < √s / 2 := by
    refine lt_of_le_of_lt ?_ hu2
    rw [abs_mul, abs_two]
    nlinarith [mul_nonneg (abs_nonneg u) hb]
  have hle (v : ℝ) (hv : v ≤ b ^ 2) : (2 * u) ^ 2 * v ≤ (2 * T) ^ 2 * b ^ 2 := by
    have h2 : (2 * u) ^ 2 ≤ (2 * T) ^ 2 := by
      rw [mul_pow, mul_pow, ← sq_abs u]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) huT 2) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right h2 (sq_nonneg b))
  let X : ProbabilityMeasure E → ℝ := fun M => √s * (∫ x, f x ∂(M : Measure E) - ∫ x, f x ∂q)
  have hX : Measurable X := ((measurable_mean hf).sub_const _).const_mul _
  obtain ⟨hi1, -⟩ := integral_exp_centred_le hs q hf hfb hu1
  obtain ⟨hi2, hA2⟩ := integral_exp_centred_le hs q hf hfb hu2
  have e1 := abs_integral_exp_sub_truncExp_le (μ := stickLaw s hs q) hX (κ := κ) hi1 hi2
    (hA2.trans (Real.exp_le_exp.2 (hle _ le_rfl)))
  set v := Var[f; q]
  have hv0 : 0 ≤ v := variance_nonneg _ _
  have hvb : v ≤ b ^ 2 := variance_le_sq_of_abs_le hf hfb
  set γ := gaussianReal 0 v.toNNReal
  have hγ (r : ℝ) : ∫ x, Real.exp (r * x) ∂γ = Real.exp (r ^ 2 * v / 2) := by
    have h2 := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v.toNNReal)) r
    rw [mgf, zero_mul, zero_add, Real.coe_toNNReal _ hv0] at h2
    rw [h2, mul_comm]
  have e2 := abs_integral_exp_sub_truncExp_le (μ := γ) (X := fun x => x) measurable_id (κ := κ)
    (integrable_exp_mul_gaussianReal u) (integrable_exp_mul_gaussianReal (2 * u)) (A := A) (by
      rw [hγ]
      refine Real.exp_le_exp.2 (le_trans ?_ (hle v hvb))
      linarith [mul_nonneg (sq_nonneg (2 * u)) hv0])
  have e3 : |∫ M, truncExp u κ (X M) ∂(stickLaw s hs q) - ∫ x, truncExp u κ x ∂γ| ≤ ε / 3 := by
    have h2 := h1 s hs ((le_max_left _ _).trans hs₀) q f hf hfb (fun x => L⁻¹ * truncExp u κ x)
      (fun x => ?_) (LipschitzWith.of_dist_le_mul fun x y => ?_)
    · rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hL),
        inv_mul_le_iff₀ hL] at h2
      refine h2.trans_eq ?_
      field_simp
    · rw [abs_mul, abs_of_pos (inv_pos.2 hL), abs_of_pos (truncExp_pos _ _ _),
        inv_mul_le_iff₀ hL, mul_one]
      refine (truncExp_le u κ x).trans ?_
      exact le_mul_of_one_le_right (Real.exp_pos κ).le (le_max_right _ _)
    · rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.2 hL), inv_mul_le_iff₀ hL]
      refine (abs_truncExp_sub_le u κ x y).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left huT (Real.exp_pos κ).le) (abs_nonneg _)
  rw [hκ] at e1 e2
  rw [hγ] at e2
  have e1' : |∫ M, Real.exp (u * X M) ∂(stickLaw s hs q) -
      ∫ M, truncExp u κ (X M) ∂(stickLaw s hs q)| ≤ ε / 3 := e1
  change |∫ M, Real.exp (u * X M) ∂(stickLaw s hs q) - Real.exp (u ^ 2 * v / 2)| ≤ ε
  rw [abs_le] at e1' e2 e3 ⊢
  constructor <;> linarith [e1'.1, e1'.2, e2.1, e2.2, e3.1, e3.2]

end Uniform

section Posterior

open HarmonicRule



theorem tendsto_laplace_of_variance {E : Type*} [MeasurableSpace E] {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hs1 : Tendsto s atTop atTop) (q : ℕ → Measure E) [∀ n, IsProbabilityMeasure (q n)] {f : E → ℝ}
    (hf : Measurable f) {b : ℝ} (hfb : ∀ x, |f x| ≤ b) {v : ℝ}
    (hv : Tendsto (fun n => Var[f; q n]) atTop (𝓝 v)) {r c : ℕ → ℝ}
    (hr : Tendsto (fun n => r n / √(s n)) atTop (𝓝 1))
    (hc : Tendsto (fun n => r n * (∫ x, f x ∂(q n) - c n)) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => ∫ M, Real.exp (t * (r n *
      (∫ x, f x ∂((M : ProbabilityMeasure E) : Measure E) - c n))) ∂(stickLaw (s n) (hs n) (q n)))
        atTop (𝓝 (Real.exp (t ^ 2 * v / 2))) := by
  have hb : 0 ≤ b := by
    obtain ⟨x⟩ := (q 0).nonempty_of_neZero
    exact (abs_nonneg _).trans (hfb x)
  let u : ℕ → ℝ := fun n => t * (r n / √(s n))
  have hu : Tendsto u atTop (𝓝 t) := by simpa using hr.const_mul t
  let I : ℕ → ℝ := fun n => ∫ M, Real.exp (u n * (√(s n) *
    (∫ x, f x ∂((M : ProbabilityMeasure E) : Measure E) - ∫ x, f x ∂(q n)))) ∂(stickLaw (s n) (hs n)
      (q n))
  have h1 : Tendsto (fun n => I n - Real.exp (u n ^ 2 * Var[f; q n] / 2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s₀, -, h2⟩ := uniform_laplace_limit (t := |t| + 1) hb (half_pos hε)
    filter_upwards [hs1.eventually_ge_atTop s₀,
      hu.abs.eventually_le_const (lt_add_one |t|)] with n h3 h4
    rw [Real.dist_eq, sub_zero]
    exact (h2 (s n) (hs n) h3 (q n) f hf hfb (u n) h4).trans_lt (half_lt_self hε)
  have h2 : Tendsto (fun n => Real.exp (u n ^ 2 * Var[f; q n] / 2)) atTop
      (𝓝 (Real.exp (t ^ 2 * v / 2))) :=
    (Real.continuous_exp.tendsto _).comp (((hu.pow 2).mul hv).div_const 2)
  have h3 : Tendsto I atTop (𝓝 (Real.exp (t ^ 2 * v / 2))) := by simpa using h1.add h2
  have h4 : Tendsto (fun n => Real.exp (t * (r n * (∫ x, f x ∂(q n) - c n)))) atTop (𝓝 1) := by
    have h5 := (Real.continuous_exp.tendsto _).comp (hc.const_mul t)
    rwa [mul_zero, Real.exp_zero] at h5
  have h5 := h4.mul h3
  rw [one_mul] at h5
  refine h5.congr fun n => ?_
  simp only [I]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun M => ?_)
  have h6 : √(s n) ≠ 0 := (Real.sqrt_pos.2 (hs n)).ne'
  beta_reduce
  rw [← Real.exp_add]
  refine congrArg Real.exp ?_
  simp only [u]
  field_simp
  ring

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a) {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}
  {B : ℝ}





theorem ae_tendsto_laplace_posterior (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ t : ℝ, Tendsto (fun n : ℕ =>
      ∫ M, Real.exp (t * (√n * (∫ y, f y ∂((M : ProbabilityMeasure E) : Measure E) -
        empMean f n (samplePrefix n ω)))) ∂(stickLaw (a + n) (by positivity)
          ((polyaRule Q₀ ha).opinion n (samplePrefix n ω)))) atTop
      (𝓝 (Real.exp (t ^ 2 * Var[f; P] / 2))) := by
  have hs1 : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => √(n : ℝ) / √(a + n)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) / (a + n)) atTop (𝓝 1) := by
      have h2 := (tendsto_const_div_add_nat (a := a) a).const_sub 1
      rw [sub_zero] at h2
      refine h2.congr fun n => ?_
      have h3 : a + n ≠ 0 := by positivity
      field_simp
      ring
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    rw [Real.sqrt_one] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Real.sqrt_div (Nat.cast_nonneg n)]
  filter_upwards [ae_tendsto_variance_polyaRule Q₀ ha (P := P) hf hB] with ω hω t
  have := fun n => (polyaRule Q₀ ha).markov_opinion n
  refine tendsto_laplace_of_variance (s := fun n : ℕ => a + (n : ℝ)) (fun n => by positivity) hs1
    (fun n => (polyaRule Q₀ ha).opinion n (samplePrefix n ω)) hf hB hω (r := fun n : ℕ => √(n : ℝ))
    (c := fun n => empMean f n (samplePrefix n ω)) hr ?_ t
  refine squeeze_zero_norm (fun n => ?_) (tendsto_const_mul_sqrt_div ha (2 * a * B))
  have h := abs_sqrt_mul_integral_ofCellKernel_sub_le ha (isCellKernel_id Q₀) hf hB n
    (samplePrefix n ω)
  rw [cellMean_id hf] at h
  exact h

end Posterior

end CovarianceLoss.GaussianInterval
