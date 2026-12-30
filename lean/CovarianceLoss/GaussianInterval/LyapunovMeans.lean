import CovarianceLoss.GaussianInterval.FunctionalLimit
import CovarianceLoss.Intervention.ProjectionKernels
import CovarianceLoss.TraceClass.DirichletLindeberg
import Mathlib.Algebra.Order.Chebyshev

















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
  CovarianceLoss.TraceClass

open scoped ENNReal Topology BoundedContinuousFunction RealInnerProductSpace

section Tail

variable {E : Type*} [MeasurableSpace E] {q : Measure E} {g : E → ℝ}

 
theorem tailSquare_le_third (hg : Measurable g) (h3 : MemLp g 3 q) {R : ℝ} (hR : 0 < R) :
    tailSquare R q g ≤ R⁻¹ * ∫ y, |g y| ^ 3 ∂q := by
  have h1 : Integrable (fun y => |g y| ^ 3) q := by
    simpa only [Real.norm_eq_abs] using h3.integrable_norm_pow (p := 3) (by decide)
  have h2 : Integrable (fun y => R⁻¹ * |g y| ^ 3) q := h1.const_mul _
  rw [tailSquare_eq_indicator hg.stronglyMeasurable, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => Set.indicator_nonneg
    (fun _ _ => sq_nonneg _) y) h2 (ae_of_all _ fun y => ?_)
  change {y | R < ‖g y‖}.indicator (fun y => ‖g y‖ ^ 2) y ≤ R⁻¹ * |g y| ^ 3
  by_cases hy : R < |g y|
  · rw [Set.indicator_of_mem (show y ∈ {y | R < ‖g y‖} from hy), Real.norm_eq_abs,
      le_inv_mul_iff₀ hR, pow_succ' |g y| 2]
    exact mul_le_mul_of_nonneg_right hy.le (sq_nonneg _)
  · rw [Set.indicator_of_notMem (show y ∉ {y | R < ‖g y‖} from hy)]
    positivity

 
theorem abs_sum_pow_three_le {d : ℕ} (a : Fin d → ℝ) :
    |∑ i, a i| ^ 3 ≤ (d : ℝ) ^ 2 * ∑ i, |a i| ^ 3 := by
  have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun i : Fin d => |a i|)
    (fun i _ => abs_nonneg _) 2
  rw [Finset.card_univ, Fintype.card_fin] at h1
  exact (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 3).trans h1

end Tail

section Limit

variable {E : Type*} [MeasurableSpace E] {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ} {s : ℕ → ℝ}
  (hs : ∀ n, 0 < s n) {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)]
  {k : ℕ → Fin d → E → ℝ}

 
noncomputable def kernelCombination (s : ℕ → ℝ) (k : ℕ → Fin d → E → ℝ) (θ : Fin d → ℝ) (n : ℕ)
    (x : E) : ℝ :=
  (√(s n))⁻¹ * ∑ i, θ i * k n i x

section Combination

variable (hk : ∀ n i, Measurable (k n i)) (h3 : ∀ n i, MemLp (k n i) 3 (q n)) (θ : Fin d → ℝ)

include hk in
theorem measurable_kernelCombination (n : ℕ) : Measurable (kernelCombination s k θ n) :=
  (Finset.measurable_sum _ fun i _ => (hk n i).const_mul (θ i)).const_mul _

omit [∀ n, IsProbabilityMeasure (q n)] in
include h3 in
theorem memLp_kernelCombination (n : ℕ) : MemLp (kernelCombination s k θ n) 3 (q n) :=
  (memLp_finsetSum _ fun i _ => (h3 n i).const_mul (θ i)).const_mul _

include h3 in
theorem integral_kernelCombination (h0 : ∀ n i, ∫ x, k n i x ∂(q n) = 0) (n : ℕ) :
    ∫ x, kernelCombination s k θ n x ∂(q n) = 0 := by
  have h1 (i : Fin d) : Integrable (fun x => θ i * k n i x) (q n) :=
    ((h3 n i).integrable (by norm_num)).const_mul _
  simp only [kernelCombination]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => h1 i]
  simp only [integral_const_mul, h0, mul_zero, Finset.sum_const_zero]

include h3 hs in
 
theorem tendsto_sq_kernelCombination
    (hcov : ∀ i j, Tendsto (fun n => (s n)⁻¹ * ∫ x, k n i x * k n j x ∂(q n)) atTop
      (𝓝 (Γ i j))) :
    Tendsto (fun n => ∫ x, kernelCombination s k θ n x ^ 2 ∂(q n)) atTop
      (𝓝 (∑ i, ∑ j, θ i * θ j * Γ i j)) := by
  have h2 (n : ℕ) (i : Fin d) : MemLp (k n i) 2 (q n) := (h3 n i).mono_exponent (by norm_num)
  have h4 : Tendsto (fun n => ∑ i, ∑ j, θ i * θ j * ((s n)⁻¹ * ∫ x, k n i x * k n j x ∂(q n)))
      atTop (𝓝 (∑ i, ∑ j, θ i * θ j * Γ i j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hcov i j).const_mul _
  refine h4.congr fun n => ?_
  have h5 (x : E) : kernelCombination s k θ n x ^ 2 =
      ∑ i, ∑ j, θ i * θ j * (s n)⁻¹ * (k n i x * k n j x) := by
    rw [kernelCombination, mul_pow, inv_pow, Real.sq_sqrt (hs n).le, sq, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h6 (i j : Fin d) : Integrable (fun x => θ i * θ j * (s n)⁻¹ * (k n i x * k n j x)) (q n) :=
    ((h2 n i).integrable_mul (h2 n j)).const_mul _
  simp only [h5]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h6 i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h6 i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

omit [∀ n, IsProbabilityMeasure (q n)] in
include hk h3 hs in
 
theorem tendsto_tailSquare_kernelCombination
    (hlya : ∀ i, Tendsto (fun n => (s n ^ 2)⁻¹ * ∫ x, |k n i x| ^ 3 ∂(q n)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => tailSquare (δ * √(s n)) (q n) (kernelCombination s k θ n)) atTop (𝓝 0) := by
  have h4 : Tendsto (fun n => δ⁻¹ * ((d : ℝ) ^ 2 * ∑ i, |θ i| ^ 3 *
      ((s n ^ 2)⁻¹ * ∫ x, |k n i x| ^ 3 ∂(q n)))) atTop (𝓝 0) := by
    have h5 := (tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
      (hlya i).const_mul (|θ i| ^ 3)).const_mul ((d : ℝ) ^ 2)
    simpa only [mul_zero, Finset.sum_const_zero] using h5.const_mul δ⁻¹
  refine squeeze_zero (fun n => tailSquare_nonneg _ _ _) (fun n => ?_) h4
  have hr : 0 < √(s n) := Real.sqrt_pos.2 (hs n)
  refine (tailSquare_le_third (measurable_kernelCombination hk θ n)
    (memLp_kernelCombination h3 θ n) (mul_pos hδ hr)).trans ?_
  have h6 (i : Fin d) : Integrable (fun x => |k n i x| ^ 3) (q n) := by
    simpa only [Real.norm_eq_abs] using (h3 n i).integrable_norm_pow (p := 3) (by decide)
  have h7 : ∫ x, |kernelCombination s k θ n x| ^ 3 ∂(q n) ≤
      ∫ x, (√(s n) ^ 3)⁻¹ * ((d : ℝ) ^ 2 * ∑ i, |θ i| ^ 3 * |k n i x| ^ 3) ∂(q n) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
      (((integrable_finsetSum _ fun i _ => (h6 i).const_mul _).const_mul _).const_mul _)
      (ae_of_all _ fun x => ?_)
    change |(√(s n))⁻¹ * ∑ i, θ i * k n i x| ^ 3 ≤ _
    rw [abs_mul, mul_pow, abs_of_pos (inv_pos.2 hr), inv_pow]
    refine mul_le_mul_of_nonneg_left ((abs_sum_pow_three_le _).trans_eq ?_) (by positivity)
    simp only [abs_mul, mul_pow]
  have h8 : ∫ x, (√(s n) ^ 3)⁻¹ * ((d : ℝ) ^ 2 * ∑ i, |θ i| ^ 3 * |k n i x| ^ 3) ∂(q n) =
      (√(s n) ^ 3)⁻¹ * ((d : ℝ) ^ 2 * ∑ i, |θ i| ^ 3 * ∫ x, |k n i x| ^ 3 ∂(q n)) := by
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => (h6 i).const_mul _]
    simp only [integral_const_mul]
  have h9 : (δ * √(s n))⁻¹ * (√(s n) ^ 3)⁻¹ = δ⁻¹ * (s n ^ 2)⁻¹ := by
    rw [mul_inv, mul_assoc, ← mul_inv, ← pow_succ']
    congr 2
    rw [show 3 + 1 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hs n).le]
  calc (δ * √(s n))⁻¹ * ∫ x, |kernelCombination s k θ n x| ^ 3 ∂(q n) ≤
        (δ * √(s n))⁻¹ * ((√(s n) ^ 3)⁻¹ *
          ((d : ℝ) ^ 2 * ∑ i, |θ i| ^ 3 * ∫ x, |k n i x| ^ 3 ∂(q n))) := by
        rw [← h8]
        exact mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = δ⁻¹ * ((d : ℝ) ^ 2 * ∑ i, |θ i| ^ 3 *
          ((s n ^ 2)⁻¹ * ∫ x, |k n i x| ^ 3 ∂(q n))) := by
        rw [← mul_assoc, h9, mul_assoc]
        congr 1
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

end Combination




theorem tendsto_integral_dirichletMeans (hΓ : Γ.PosSemidef) (hst : Tendsto s atTop atTop)
    (hk : ∀ n i, Measurable (k n i)) (h3 : ∀ n i, MemLp (k n i) 3 (q n))
    (h0 : ∀ n i, ∫ x, k n i x ∂(q n) = 0)
    (hcov : ∀ i j, Tendsto (fun n => (s n)⁻¹ * ∫ x, k n i x * k n j x ∂(q n)) atTop (𝓝 (Γ i j)))
    (hlya : ∀ i, Tendsto (fun n => (s n ^ 2)⁻¹ * ∫ x, |k n i x| ^ 3 ∂(q n)) atTop (𝓝 0))
    (g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    Tendsto (fun n => ∫ M, g (WithLp.toLp 2 fun i => ∫ x, k n i x
        ∂((M : ProbabilityMeasure E) : Measure E)) ∂(stickLaw (s n) (hs n) (q n))) atTop
      (𝓝 (∫ x, g x ∂(multivariateGaussian 0 Γ))) := by
  have hL : Continuous (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    PiLp.continuous_toLp 2 _
  have hV (n : ℕ) : Measurable fun (M : ProbabilityMeasure E) (i : Fin d) =>
      ∫ x, k n i x ∂(M : Measure E) :=
    Measurable.of_eval fun i =>
      ((hk n i).stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable
  have hW : Measurable fun (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) => x i :=
    (PiLp.continuous_ofLp 2 _).measurable
  refine tendsto_integral_of_cexp (P := multivariateGaussian 0 Γ)
    (V := fun n (M : ProbabilityMeasure E) (i : Fin d) => ∫ x, k n i x ∂(M : Measure E))
    (W := fun (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) => x i)
    (μ := fun n => stickLaw (s n) (hs n) (q n)) (fun n => (hV n).aemeasurable) hW.aemeasurable
    (fun θ => ?_) (g.compContinuous ⟨WithLp.toLp 2, hL⟩)
  have hgm := measurable_kernelCombination (s := s) hk θ
  have h4 := tendsto_charFun_of_lindeberg hs hst hgm
    (fun n => (memLp_kernelCombination (s := s) h3 θ n).mono_exponent (by norm_num))
    (integral_kernelCombination (s := s) h3 θ h0) (tendsto_sq_kernelCombination hs h3 θ hcov)
    (fun δ hδ => tendsto_tailSquare_kernelCombination hs hk h3 θ hlya hδ) 1
  have h5 : ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp ((∑ i, θ i * x i : ℝ) * Complex.I)
      ∂(multivariateGaussian 0 Γ) =
        Complex.exp ((-(1 ^ 2 / 2 * ∑ i, ∑ j, θ i * θ j * Γ i j) : ℝ) : ℂ) := by
    have h6 := charFun_multivariateGaussian (μ := 0) hΓ (WithLp.toLp 2 θ)
    rw [charFun_apply] at h6
    have h7 (x : EuclideanSpace ℝ (Fin d)) : ⟪x, WithLp.toLp 2 θ⟫ = ∑ i, θ i * x i := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by simp
    simp only [h7] at h6
    rw [h6, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    congr 1
    have h8 : θ ⬝ᵥ Γ.mulVec θ = ∑ i, ∑ j, θ i * θ j * Γ i j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    change -(((θ ⬝ᵥ Γ.mulVec θ : ℝ) : ℂ) / 2) = _
    rw [h8]
    push_cast
    ring
  rw [h5]
  refine h4.congr fun n => ?_
  have hr : √(s n) ≠ 0 := (Real.sqrt_pos.2 (hs n)).ne'
  have hm : Measurable fun p : ProbabilityMeasure E =>
      √(s n) * ∫ y, kernelCombination s k θ n y ∂(p : Measure E) :=
    ((hgm n).stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable.const_mul _
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  have h9 (i : Fin d) : ∀ᵐ p : ProbabilityMeasure E ∂(stickLaw (s n) (hs n) (q n)),
      Integrable (k n i) (p : Measure E) := by
    refine Measure.ae_integrable_of_integrable_comp (κ := evaluation E) ?_
    rw [evaluation_comp_stickLaw]
    exact (h3 n i).integrable (by norm_num)
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 h9] with p hp
  have h10 : √(s n) * ∫ y, kernelCombination s k θ n y ∂(p : Measure E) =
      ∑ i, θ i * ∫ x, k n i x ∂(p : Measure E) := by
    simp only [kernelCombination]
    rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hr, one_mul,
      integral_finsetSum _ fun i _ => (hp i).const_mul _]
    simp only [integral_const_mul]
  rw [h10, Complex.ofReal_one, one_mul]

end Limit



theorem meansLimit (d : ℕ) : MeansLimit d := by
  intro Γ hΓ s hs q k hst hk hi h0 hcov hlya g
  have h1 (n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
      ∫ x, f x ∂(ENNReal.ofReal (s n) • (q n : Measure (EuclideanSpace ℝ (Fin d)))) =
        s n * ∫ x, f x ∂(q n : Measure (EuclideanSpace ℝ (Fin d))) :=
    integral_parameter_measure (hs n).le f
  have h2 (n : ℕ) (i : Fin d) :
      MemLp (k n i) 3 (q n : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h3 : ENNReal.ofReal (s n) ≠ 0 := (ENNReal.ofReal_pos.2 (hs n)).ne'
    have h4 := (hi n i).smul_measure (ENNReal.inv_ne_top.2 h3)
    rwa [smul_smul, ENNReal.inv_mul_cancel h3 ENNReal.ofReal_ne_top, one_smul] at h4
  refine tendsto_integral_dirichletMeans hs hΓ hst hk h2 (fun n i => ?_) (fun i j => ?_)
    (fun i => ?_) g
  · have h3 := h0 n i
    rw [h1] at h3
    exact (mul_eq_zero.1 h3).resolve_left (hs n).ne'
  · refine (hcov i j).congr fun n => ?_
    rw [h1, ← mul_assoc]
    congr 1
    field_simp [(hs n).ne']
  · refine (hlya i).congr fun n => ?_
    rw [h1, ← mul_assoc]
    congr 1
    field_simp [(hs n).ne']

section Projections

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  {B : ℝ} {d : ℕ}



theorem tendsto_projections_dirichlet (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)
    (u : Fin d → H) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hst : Tendsto s atTop atTop)
    (q : ℕ → ProbabilityMeasure E) (Γ : Matrix (Fin d) (Fin d) ℝ)
    (hΓ : ∀ i j, Tendsto (fun n => ⟪u i, (covariance (q n : Measure E) Φ : H →L[ℝ] H) (u j)⟫) atTop
      (𝓝 (Γ i j))) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    Tendsto (fun n => ∫ M, g (WithLp.toLp 2 fun i => √(s n) *
          ⟪u i, ∫ x, Φ x ∂((M : ProbabilityMeasure E) : Measure E) - ∫ x, Φ x ∂(q n : Measure E)⟫)
        ∂(stickLaw (s n) (hs n) (q n : Measure E))) atTop
      (𝓝 (∫ x, g x ∂(multivariateGaussian 0 Γ))) :=
  tendsto_projections (meansLimit d) hΦ hB u hs hst q Γ hΓ g

end Projections

end CovarianceLoss.GaussianInterval
