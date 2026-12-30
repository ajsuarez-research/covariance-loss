import CovarianceLoss.BasisVariance
import CovarianceLoss.BergerCorollary.TailMoments











namespace CovarianceLoss.BergerCorollary

open MeasureTheory ProbabilityTheory Filter Finset LocalizedSampling
open scoped Topology ENNReal RealInnerProductSpace

variable {Ω H ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]



theorem memLp_of_hasSum [Countable ι] (b : HilbertBasis ι ℝ H) {X : Ω → H}
    (hX : AEStronglyMeasurable X P) {v : ι → ℝ} {s : ℝ} (hi : ∀ i, MemLp (fun ω => ⟪b i, X ω⟫) 2 P)
    (hv : ∀ i, ∫ ω, ⟪b i, X ω⟫ ^ 2 ∂P = v i) (hs : HasSum v s) :
    MemLp X 2 P ∧ ∫ ω, ‖X ω‖ ^ 2 ∂P = s := by
  have h1 (ω : Ω) : HasSum (fun i => ⟪b i, X ω⟫ ^ 2) (‖X ω‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using b.hasSum_norm_inner_sq (X ω)
  have hi' (i : ι) : Integrable (fun ω => ⟪b i, X ω⟫ ^ 2) P := (hi i).integrable_sq
  have hv0 (i : ι) : 0 ≤ v i := by
    rw [← hv]
    exact integral_nonneg fun ω => sq_nonneg _
  have h2 : ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ 2) ∂P = ENNReal.ofReal s := by
    have e (ω : Ω) : ENNReal.ofReal (‖X ω‖ ^ 2) = ∑' i, ENNReal.ofReal (⟪b i, X ω⟫ ^ 2) := by
      rw [← (h1 ω).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) (h1 ω).summable]
    simp only [e]
    rw [lintegral_tsum fun i => (hi' i).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    have e2 (i : ι) : ∫⁻ ω, ENNReal.ofReal (⟪b i, X ω⟫ ^ 2) ∂P = ENNReal.ofReal (v i) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi' i) (ae_of_all _ fun ω => sq_nonneg _), hv]
    simp only [e2]
    rw [← ENNReal.ofReal_tsum_of_nonneg hv0 hs.summable, hs.tsum_eq]
  have h3 : Integrable (fun ω => ‖X ω‖ ^ 2) P := by
    refine ⟨hX.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _), h2]
    exact ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq_norm hX).2 h3, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
    h3.aestronglyMeasurable, h2, ENNReal.toReal_ofReal (hs.nonneg hv0)]

variable {S : H →L[ℝ] H} {W : ℝ → Ω → H} {τ : ℝ} {s t : ℝ}

theorem stronglyMeasurable_path (hW : BrownianMoments P S W) (s : ℝ) : StronglyMeasurable (W s) :=
  hW.measurable.comp_measurable measurable_prodMk_left

theorem integral_inner_path_sq (hW : BrownianMoments P S W) (hs : s ∈ Set.Ioc (0 : ℝ) 1) (x : H) :
    ∫ ω, ⟪x, W s ω⟫ ^ 2 ∂P = s * ⟪S x, x⟫ := by
  simp only [sq]
  rw [hW.moment s hs s hs, min_self, real_inner_comm]

theorem integral_inner_increment_sq (hW : BrownianMoments P S W) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x : H) :
    ∫ ω, ⟪x, W t ω - W s ω⟫ ^ 2 ∂P = |t - s| * ⟪S x, x⟫ := by
  have i1 : Integrable (fun ω => ⟪x, W t ω⟫ ^ 2) P := (hW.memLp t ht x).integrable_sq
  have i2 : Integrable (fun ω => ⟪x, W s ω⟫ ^ 2) P := (hW.memLp s hs x).integrable_sq
  have i3 : Integrable (fun ω => ⟪x, W t ω⟫ * ⟪x, W s ω⟫) P :=
    (hW.memLp t ht x).integrable_mul (hW.memLp s hs x)
  have e (ω : Ω) : ⟪x, W t ω - W s ω⟫ ^ 2 =
      ⟪x, W t ω⟫ ^ 2 + ⟪x, W s ω⟫ ^ 2 - 2 * (⟪x, W t ω⟫ * ⟪x, W s ω⟫) := by
    rw [inner_sub_right]
    ring
  have i4 : Integrable (fun ω => ⟪x, W t ω⟫ ^ 2 + ⟪x, W s ω⟫ ^ 2) P := i1.add i2
  simp only [e]
  rw [integral_sub i4 (i3.const_mul 2), integral_add i1 i2, integral_const_mul,
    integral_inner_path_sq hW hs, integral_inner_path_sq hW ht, hW.moment t ht s hs,
    real_inner_comm x (S x)]
  rcases le_total s t with h | h
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
    ring
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
    ring

variable [SecondCountableTopology H]

 
theorem memLp_path (b : HilbertBasis ι ℝ H) (hW : BrownianMoments P S W)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    MemLp (W s) 2 P ∧ ∫ ω, ‖W s ω‖ ^ 2 ∂P = s * τ := by
  have : Countable ι := HilbertCoupling.countable_orthonormal b.orthonormal
  exact memLp_of_hasSum b (stronglyMeasurable_path hW s).aestronglyMeasurable
    (fun i => hW.memLp s hs (b i)) (fun i => integral_inner_path_sq hW hs (b i)) (hτ.mul_left s)

 
theorem memLp_increment (b : HilbertBasis ι ℝ H) (hW : BrownianMoments P S W)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    MemLp (fun ω => W t ω - W s ω) 2 P ∧ ∫ ω, ‖W t ω - W s ω‖ ^ 2 ∂P = |t - s| * τ := by
  have : Countable ι := HilbertCoupling.countable_orthonormal b.orthonormal
  have h1 (i : ι) : MemLp (fun ω => ⟪b i, W t ω - W s ω⟫) 2 P := by
    simp only [inner_sub_right]
    exact (hW.memLp t ht (b i)).sub (hW.memLp s hs (b i))
  exact memLp_of_hasSum b ((stronglyMeasurable_path hW t).sub
    (stronglyMeasurable_path hW s)).aestronglyMeasurable h1
      (fun i => integral_inner_increment_sq hW hs ht (b i)) (hτ.mul_left _)

 
theorem integral_norm_sub_proj_path (b : HilbertBasis ι ℝ H) (hW : BrownianMoments P S W)
    (hτ : HasSum (fun i => ⟪S (b i), b i⟫) τ) (F : Finset ι) (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ ω, ‖W s ω - proj b F (W s ω)‖ ^ 2 ∂P = s * tailTrace S τ b F := by
  obtain ⟨h1, h2⟩ := memLp_path b hW hτ hs
  have i1 (i : ι) : Integrable (fun ω => ⟪W s ω, b i⟫ ^ 2) P := by
    simp only [real_inner_comm (b i)]
    exact (hW.memLp s hs (b i)).integrable_sq
  simp only [norm_sub_proj_sq b.orthonormal]
  rw [integral_sub (h1.integrable_norm_pow two_ne_zero) (integrable_finsetSum _ fun i _ => i1 i),
    integral_finsetSum _ fun i _ => i1 i, h2, tailTrace, mul_sub, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← integral_inner_path_sq hW hs]
  simp only [real_inner_comm (b i)]

end CovarianceLoss.BergerCorollary
