import CovarianceLoss.Intervention.ProjectionTail
import CovarianceLoss.TraceClass.Covariance
import CovarianceLoss.TransportRegion.StickMap
import Mathlib.Probability.Distributions.Gaussian.Multivariate

















open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling CovarianceLoss.TransportRegion
open CovarianceLoss.TraceClass CovarianceLoss.GaussianInterval
open scoped ENNReal Topology RealInnerProductSpace BoundedContinuousFunction

namespace CovarianceLoss.Intervention

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {q : Measure E} [IsProbabilityMeasure q] {Φ : E → H} {B s : ℝ}

 
noncomputable def projectionKernel (s : ℝ) (q : Measure E) (Φ : E → H) (u : H) (x : E) : ℝ :=
  √s * ⟪u, Φ x - ∫ y, Φ y ∂q⟫

omit [IsProbabilityMeasure q] in
 
theorem integral_parameter_measure (hs : 0 ≤ s) (f : E → ℝ) :
    ∫ x, f x ∂(ENNReal.ofReal s • q) = s * ∫ x, f x ∂q := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal hs, smul_eq_mul]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem integral_projectionKernel (hs : 0 ≤ s) (hi : Integrable Φ q) (u : H) :
    ∫ x, projectionKernel s q Φ u x ∂(ENNReal.ofReal s • q) = 0 := by
  have h1 : Integrable (fun x => Φ x - ∫ y, Φ y ∂q) q := hi.sub (integrable_const _)
  unfold projectionKernel
  rw [integral_parameter_measure hs, integral_const_mul, integral_inner h1,
    integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self,
    inner_zero_right, mul_zero, mul_zero]

 
theorem integral_projectionKernel_mul (hs : 0 < s) (hi : MemLp Φ 2 q) (u v : H) :
    1 / s ^ 2 * ∫ x, projectionKernel s q Φ u x * projectionKernel s q Φ v x
        ∂(ENNReal.ofReal s • q) = ⟪u, (covariance q Φ : H →L[ℝ] H) v⟫ := by
  have h1 (x : E) : projectionKernel s q Φ u x * projectionKernel s q Φ v x =
      s * (⟪Φ x - ∫ y, Φ y ∂q, u⟫ * ⟪Φ x - ∫ y, Φ y ∂q, v⟫) := by
    rw [projectionKernel, projectionKernel, real_inner_comm, real_inner_comm _ v]
    linear_combination (⟪Φ x - ∫ y, Φ y ∂q, u⟫ * ⟪Φ x - ∫ y, Φ y ∂q, v⟫) * Real.mul_self_sqrt hs.le
  simp only [h1]
  rw [integral_parameter_measure hs.le, integral_const_mul,
    ← inner_featureCovariance_eq_integral hi u v, coe_covariance hi,
    featureCovariance_symm, real_inner_comm]
  field_simp

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem abs_projectionKernel_le (hB : ∀ x, ‖Φ x‖ ≤ B) (s : ℝ) (u : H) (x : E) :
    |projectionKernel s q Φ u x| ≤ √s * (‖u‖ * (2 * B)) := by
  rw [projectionKernel, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg u))) (Real.sqrt_nonneg s)
  have h1 : ‖∫ y, Φ y ∂q‖ ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (μ := q) (ae_of_all _ hB)
  linarith [norm_sub_le (Φ x) (∫ y, Φ y ∂q), hB x]

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem integral_abs_projectionKernel_pow_le (hs : 0 < s) (hB : ∀ x, ‖Φ x‖ ≤ B) (u : H) :
    1 / s ^ 3 * ∫ x, |projectionKernel s q Φ u x| ^ 3 ∂(ENNReal.ofReal s • q) ≤
      8 * B ^ 3 * ‖u‖ ^ 3 / √s := by
  have h1 : ∫ x, |projectionKernel s q Φ u x| ^ 3 ∂q ≤ (√s * (‖u‖ * (2 * B))) ^ 3 := by
    have h := integral_mono_of_nonneg (μ := q)
      (ae_of_all _ fun x => pow_nonneg (abs_nonneg (projectionKernel s q Φ u x)) 3)
      (integrable_const ((√s * (‖u‖ * (2 * B))) ^ 3))
      (ae_of_all _ fun x => pow_le_pow_left₀ (abs_nonneg _) (abs_projectionKernel_le hB s u x) 3)
    simpa using h
  have h2 : 0 < √s := Real.sqrt_pos.2 hs
  have h3 : √s * √s = s := Real.mul_self_sqrt hs.le
  rw [integral_parameter_measure hs.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hs.le)
    (by positivity)).trans (le_of_eq ?_)
  rw [eq_div_iff h2.ne']
  have h4 : (√s * (‖u‖ * (2 * B))) ^ 3 * √s = s ^ 2 * (8 * B ^ 3 * ‖u‖ ^ 3) := by
    linear_combination (8 * B ^ 3 * ‖u‖ ^ 3 * (√s * √s + s)) * h3
  calc 1 / s ^ 3 * (s * (√s * (‖u‖ * (2 * B))) ^ 3) * √s =
        1 / s ^ 3 * (s * ((√s * (‖u‖ * (2 * B))) ^ 3 * √s)) := by ring
    _ = 8 * B ^ 3 * ‖u‖ ^ 3 := by
        rw [h4]
        field_simp




def MeansLimit (d : ℕ) : Prop :=
  ∀ (Γ : Matrix (Fin d) (Fin d) ℝ), Γ.PosSemidef → ∀ (s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
    (q : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (k : ℕ → Fin d → EuclideanSpace ℝ (Fin d) → ℝ), Tendsto s atTop atTop →
    (∀ n i, Measurable (k n i)) →
    (∀ n i, MemLp (k n i) 3 (ENNReal.ofReal (s n) • (q n : Measure (EuclideanSpace ℝ (Fin d))))) →
    (∀ n i, ∫ x, k n i x ∂(ENNReal.ofReal (s n) • (q n : Measure (EuclideanSpace ℝ (Fin d)))) = 0) →
    (∀ i j, Tendsto (fun n => 1 / s n ^ 2 * ∫ x, k n i x * k n j x
      ∂(ENNReal.ofReal (s n) • (q n : Measure (EuclideanSpace ℝ (Fin d))))) atTop (𝓝 (Γ i j))) →
    (∀ i, Tendsto (fun n => 1 / s n ^ 3 * ∫ x, |k n i x| ^ 3
      ∂(ENNReal.ofReal (s n) • (q n : Measure (EuclideanSpace ℝ (Fin d))))) atTop (𝓝 0)) →
    ∀ g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ,
      Tendsto (fun n => ∫ M, g (WithLp.toLp 2 fun i => ∫ x, k n i x
          ∂((M : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure _))
        ∂(stickLaw (s n) (hs n) (q n : Measure (EuclideanSpace ℝ (Fin d))))) atTop
        (𝓝 (∫ x, g x ∂(multivariateGaussian 0 Γ)))

section Application

variable {d : ℕ}

 
noncomputable def coordinates (Φ : E → H) (u : Fin d → H) (x : E) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => ⟪u i, Φ x⟫

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem measurable_coordinates (hΦ : StronglyMeasurable Φ) (u : Fin d → H) :
    Measurable (coordinates Φ u) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun _ => (stronglyMeasurable_const.inner hΦ).measurable)

omit [SecondCountableTopology H] in
 
theorem posSemidef_projections [SecondCountableTopology H] (hi : MemLp Φ 2 q) (u : Fin d → H) :
    (Matrix.of fun i j => ⟪u i, (covariance q Φ : H →L[ℝ] H) (u j)⟫).PosSemidef := by
  have h1 (i j : Fin d) : ⟪u i, (covariance q Φ : H →L[ℝ] H) (u j)⟫ =
      cov[fun x => ⟪u i, Φ x⟫, fun x => ⟪u j, Φ x⟫; q] := by
    rw [coe_covariance hi, real_inner_comm, ← featureCovariance_symm,
      inner_featureCovariance_eq_integral hi, ProbabilityTheory.covariance]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h2 (v : H) : ⟪Φ x - ∫ y, Φ y ∂q, v⟫ = ⟪v, Φ x⟫ - ∫ y, ⟪v, Φ y⟫ ∂q := by
      rw [integral_inner (hi.integrable one_le_two), real_inner_comm, inner_sub_right]
    simp only [h2]
  simp only [h1]
  exact posSemidef_covariance fun i => hi.const_inner (𝕜 := ℝ) (u i)




theorem tendsto_projections (hT : MeansLimit d) (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)
    (u : Fin d → H) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hst : Tendsto s atTop atTop)
    (q : ℕ → ProbabilityMeasure E) (Γ : Matrix (Fin d) (Fin d) ℝ)
    (hΓ : ∀ i j, Tendsto (fun n => ⟪u i, (covariance (q n : Measure E) Φ : H →L[ℝ] H) (u j)⟫) atTop
      (𝓝 (Γ i j))) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    Tendsto (fun n => ∫ M, g (WithLp.toLp 2 fun i => √(s n) *
          ⟪u i, ∫ x, Φ x ∂((M : ProbabilityMeasure E) : Measure E) - ∫ x, Φ x ∂(q n : Measure E)⟫)
        ∂(stickLaw (s n) (hs n) (q n : Measure E))) atTop
      (𝓝 (∫ x, g x ∂(multivariateGaussian 0 Γ))) := by
  have hi (p : Measure E) [IsProbabilityMeasure p] : MemLp Φ 2 p := memLp_two_of_norm_le hΦ hB p
  have hπ := measurable_coordinates hΦ u
  have hc (i : Fin d) : Measurable fun y : EuclideanSpace ℝ (Fin d) => y i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  let q' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n => pushProbability hπ (q n)
  let k : ℕ → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun n i y =>
    √(s n) * (y i - ⟪u i, ∫ x, Φ x ∂(q n : Measure E)⟫)
  have hk (n : ℕ) (i : Fin d) : Measurable (k n i) := ((hc i).sub_const _).const_mul _
  have hkπ (n : ℕ) (i : Fin d) (x : E) :
      k n i (coordinates Φ u x) = projectionKernel (s n) (q n : Measure E) Φ (u i) x := by
    change √(s n) * (⟪u i, Φ x⟫ - ⟪u i, ∫ x, Φ x ∂(q n : Measure E)⟫) = _
    rw [← inner_sub_right]
    rfl
  have hint (n : ℕ) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) :
      ∫ y, F y ∂(ENNReal.ofReal (s n) • (q' n : Measure (EuclideanSpace ℝ (Fin d)))) =
        ∫ x, F (coordinates Φ u x) ∂(ENNReal.ofReal (s n) • (q n : Measure E)) := by
    rw [integral_parameter_measure (hs n).le, integral_parameter_measure (hs n).le]
    congr 1
    exact integral_map hπ.aemeasurable hF.aestronglyMeasurable
  have hpsd : Γ.PosSemidef := by
    refine isClosed_setOfPred_posSemidef.mem_of_tendsto
      (f := fun n => Matrix.of fun i j =>
        ⟪u i, (covariance (q n : Measure E) Φ : H →L[ℝ] H) (u j)⟫) (b := atTop) ?_
      (Eventually.of_forall fun n => posSemidef_projections (hi _) u)
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hΓ i j
  have hlim := hT Γ hpsd s hs q' k hst hk (fun n i => ?_) (fun n i => ?_) (fun i j => ?_)
    (fun i => ?_) g
  · refine hlim.congr fun n => ?_
    have hpush : (stickLaw (s n) (hs n) (q n : Measure E)).map (pushProbability hπ) =
        stickLaw (s n) (hs n) (q' n : Measure (EuclideanSpace ℝ (Fin d))) :=
      stickLaw_push (hs n) hπ _ _ rfl
    have hGm : Measurable fun M : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) =>
        WithLp.toLp 2 fun i => ∫ y, k n i y ∂(M : Measure (EuclideanSpace ℝ (Fin d))) :=
      (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i =>
        ((hk n i).stronglyMeasurable.integral_kernel
          (κ := evaluation (EuclideanSpace ℝ (Fin d)))).measurable)
    rw [← hpush]
    refine (integral_map (f := fun M : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) =>
      g (WithLp.toLp 2 fun i => ∫ y, k n i y ∂(M : Measure (EuclideanSpace ℝ (Fin d)))))
      (measurable_pushProbability hπ).aemeasurable
      (g.continuous.measurable.comp hGm).aestronglyMeasurable).trans ?_
    refine integral_congr_ae (ae_of_all _ fun M => ?_)
    change g (WithLp.toLp 2 fun i => ∫ y, k n i y ∂(M : Measure E).map (coordinates Φ u)) = _
    congr 2
    funext i
    rw [integral_map hπ.aemeasurable (hk n i).aestronglyMeasurable]
    simp only [hkπ, projectionKernel]
    have h1 := (hi (M : Measure E)).integrable one_le_two
    have h2 : Integrable (fun x => Φ x - ∫ y, Φ y ∂(q n : Measure E)) (M : Measure E) :=
      h1.sub (integrable_const _)
    rw [integral_const_mul, integral_inner h2, integral_sub h1 (integrable_const _), integral_const,
      probReal_univ, one_smul]
  · refine MemLp.smul_measure ?_ ENNReal.ofReal_ne_top
    refine (memLp_map_measure_iff (hk n i).aestronglyMeasurable hπ.aemeasurable).2 ?_
    have h1 : k n i ∘ coordinates Φ u = projectionKernel (s n) (q n : Measure E) Φ (u i) :=
      funext (hkπ n i)
    rw [h1]
    refine MemLp.of_bound ?_ _ (ae_of_all _ (abs_projectionKernel_le hB (s n) (u i)))
    rw [← h1]
    exact ((hk n i).comp hπ).aestronglyMeasurable
  · rw [hint n (hk n i)]
    simp only [hkπ]
    exact integral_projectionKernel (hs n).le ((hi _).integrable one_le_two) (u i)
  · refine (hΓ i j).congr fun n => ?_
    rw [hint n (F := fun y => k n i y * k n j y) ((hk n i).mul (hk n j))]
    simp only [hkπ]
    exact (integral_projectionKernel_mul (hs n) (hi _) (u i) (u j)).symm
  · have h1 : Tendsto (fun n => 8 * B ^ 3 * ‖u i‖ ^ 3 / √(s n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hst)
    refine squeeze_zero (fun n => ?_) (fun n => ?_) h1
    · have := (hs n).le
      exact mul_nonneg (by positivity) (integral_nonneg fun y => pow_nonneg (abs_nonneg _) 3)
    · rw [hint n (F := fun y => |k n i y| ^ 3)
        ((continuous_abs.measurable.comp (hk n i)).pow_const 3)]
      simp only [hkπ]
      exact integral_abs_projectionKernel_pow_le (hs n) hB (u i)

end Application

end CovarianceLoss.Intervention
