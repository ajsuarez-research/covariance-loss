import CovarianceLoss.ContinuationLimit.HilbertLimit
import CovarianceLoss.FixedKernel.SquareTails
import CovarianceLoss.FixedKernel.WorkingPath















namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open CovarianceLoss.ContinuationLimit
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} {K : Kernel E E}
  {f : E → ℝ} {B : ℝ}

 
theorem UsesKernel.increment_eq (h : UsesKernel R K) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) (ω : ℕ → E) :
    opinionMean R f (n + 1) ω - opinionMean R f n ω =
      (cellMean K f (ω n) - opinionMean R f n ω) / (a + n + 1) := by
  rw [opinionMean_succ_sub ha hf hB, h, cellMean]

theorem UsesKernel.abs_cellMean_sub_le (hB : ∀ y, |f y| ≤ B) [IsMarkovKernel K] (y : E) (n : ℕ)
    (ω : ℕ → E) : |cellMean K f y - opinionMean R f n ω| ≤ 2 * B :=
  (abs_sub _ _).trans (by
    linarith [abs_cellMean_le (K := K) hB y, abs_opinionMean_le (R := R) hB n ω])

 
theorem UsesKernel.abs_mul_increment_le (h : UsesKernel R K) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) (ω : ℕ → E) :
    |((n : ℝ) + 1) * (opinionMean R f (n + 1) ω - opinionMean R f n ω)| ≤ 2 * B := by
  have := h.isMarkovKernel
  have h1 : (0 : ℝ) < n + 1 := by positivity
  have h2 : (0 : ℝ) < a + n + 1 := by positivity
  have h3 := UsesKernel.abs_cellMean_sub_le (R := R) (K := K) hB (ω n) n ω
  rw [h.increment_eq ha hf hB, abs_mul, abs_div, abs_of_pos h1, abs_of_pos h2, mul_div_assoc',
    div_le_iff₀ h2]
  nlinarith [abs_nonneg (cellMean K f (ω n) - opinionMean R f n ω)]

section Variance

variable [StandardBorelSpace E] [Nonempty E]

 
theorem UsesKernel.condExp_increment_sq (h : UsesKernel R K) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) :
    R.workingLaw[fun ω =>
        (((n : ℝ) + 1) * (opinionMean R f (n + 1) ω - opinionMean R f n ω)) ^ 2 |
          prefixFiltration E n] =ᵐ[R.workingLaw]
      fun ω => (((n : ℝ) + 1) / (a + n + 1)) ^ 2 *
        Var[cellMean K f; R.opinion n (samplePrefix n ω)] := by
  have := h.isMarkovKernel
  have hm := measurable_cellMean (K := K) hf
  have hb := abs_cellMean_le (K := K) hB
  set φ : (Fin n → E) × E → ℝ := fun p =>
    (((n : ℝ) + 1) / (a + n + 1) * (cellMean K f p.2 - ∫ z, f z ∂R.opinion n p.1)) ^ 2 with hφd
  have hq : StronglyMeasurable fun x : Fin n → E => ∫ z, f z ∂R.opinion n x :=
    hf.stronglyMeasurable.integral_kernel
  have hφ : StronglyMeasurable φ := by
    refine Measurable.stronglyMeasurable ?_
    exact (((hm.comp measurable_snd).sub (hq.measurable.comp measurable_fst)).const_mul
      _).pow_const 2
  have he (ω : ℕ → E) : (((n : ℝ) + 1) * (opinionMean R f (n + 1) ω - opinionMean R f n ω)) ^ 2 =
      φ (samplePrefix n ω, ω n) := by
    rw [h.increment_eq ha hf hB, hφd]
    simp only [opinionMean]
    ring
  have hi : Integrable (fun ω => φ (samplePrefix n ω, ω n)) R.workingLaw := by
    refine Integrable.of_bound (hφ.comp_measurable ((measurable_samplePrefix n).prodMk
      (measurable_pi_apply n))).aestronglyMeasurable ((2 * B) ^ 2) (ae_of_all _ fun ω => ?_)
    rw [← he, norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.abs_mul_increment_le ha hf hB n ω) 2
  simp only [he]
  refine (condExp_next_working R n hφ hi).trans (ae_of_all _ fun ω => ?_)
  have h1 : ∫ z, cellMean K f z ∂R.opinion n (samplePrefix n ω) =
      ∫ z, f z ∂R.opinion n (samplePrefix n ω) :=
    integral_cellMean (h.comp_opinion n _) hf hB
  simp only [hφd, mul_pow, integral_const_mul]
  rw [variance_eq_integral hm.aemeasurable, h1]

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

 
theorem ae_tendsto_variance (R : HarmonicRule E a) (ha : 0 < a) {g : E → ℝ} (hg : Measurable g)
    (hB : ∀ y, |g y| ≤ B) :
    ∀ᵐ ω ∂R.workingLaw, Tendsto (fun n => Var[g; R.opinion n (samplePrefix n ω)]) atTop
      (𝓝 Var[g; (R.occupation ω : Measure E)]) := by
  have hB2 (y : E) : |g y ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
  filter_upwards [ae_working_limits R ha hg hB, ae_working_limits R ha (hg.pow_const 2) hB2]
    with ω h1 h2
  rw [variance_eq_sub (memLp_two_of_abs_le hg hB)]
  refine (h2.1.sub (h1.1.pow 2)).congr fun n => ?_
  rw [variance_eq_sub (memLp_two_of_abs_le hg hB)]
  rfl

 
theorem UsesKernel.ae_tendsto_condExp_increment_sq (h : UsesKernel R K) (ha : 0 < a)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂R.workingLaw, Tendsto (fun n : ℕ => (R.workingLaw[fun ω =>
        (((n : ℝ) + 1) * (opinionMean R f (n + 1) ω - opinionMean R f n ω)) ^ 2 |
          prefixFiltration E n]) ω) atTop (𝓝 Var[cellMean K f; (R.occupation ω : Measure E)]) := by
  have := h.isMarkovKernel
  have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / (a + n + 1)) ^ 2) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => a + (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have h3 := ((h2.const_div_atTop a).const_sub 1).pow 2
    rw [sub_zero, one_pow] at h3
    refine h3.congr fun n => ?_
    have h4 : a + (n : ℝ) + 1 ≠ 0 := by positivity
    congr 1
    rw [eq_div_iff h4, sub_mul, div_mul_cancel₀ _ h4]
    ring
  filter_upwards [ae_all_iff.2 fun n => h.condExp_increment_sq ha hf hB n,
    ae_tendsto_variance R ha (measurable_cellMean (K := K) hf) (abs_cellMean_le hB)] with ω h2 h3
  have h4 := h1.mul h3
  rw [one_mul] at h4
  exact h4.congr fun n => (h2 n).symm



theorem UsesKernel.ae_tendsto_realized (h : UsesKernel R K) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂R.workingLaw,
      (Summable fun k : ℕ => (opinionMean R f (k + 1) ω - opinionMean R f k ω) ^ 2) ∧
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) *
        ∑' k : ℕ, (opinionMean R f (n + k + 1) ω - opinionMean R f (n + k) ω) ^ 2) atTop
          (𝓝 Var[cellMean K f; (R.occupation ω : Measure E)]) := by
  have hY (k : ℕ) : StronglyMeasurable[prefixFiltration E (k + 1)] fun ω : ℕ → E =>
      (((k : ℝ) + 1) * (opinionMean R f (k + 1) ω - opinionMean R f k ω)) ^ 2 :=
    (((stronglyMeasurable_opinionMean hf (k + 1)).sub ((stronglyMeasurable_opinionMean hf k).mono
      ((prefixFiltration E).mono k.le_succ))).const_mul _).pow 2
  have hb (k : ℕ) (ω : ℕ → E) :
      |(((k : ℝ) + 1) * (opinionMean R f (k + 1) ω - opinionMean R f k ω)) ^ 2| ≤ (2 * B) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.abs_mul_increment_le ha hf hB k ω) 2
  filter_upwards [ae_tendsto_mul_tsum_div_sq hY hb (h.ae_tendsto_condExp_increment_sq ha hf hB)]
    with ω ⟨h1, h2⟩
  have he (k : ℕ) : (((k : ℝ) + 1) * (opinionMean R f (k + 1) ω - opinionMean R f k ω)) ^ 2 /
      ((k : ℝ) + 1) ^ 2 = (opinionMean R f (k + 1) ω - opinionMean R f k ω) ^ 2 := by
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  simp only [he] at h1 h2
  refine ⟨h1, ?_⟩
  have h3 : Tendsto (fun n : ℕ => ∑' k : ℕ,
      (opinionMean R f (n + k + 1) ω - opinionMean R f (n + k) ω) ^ 2) atTop (𝓝 0) := by
    have h4 := h2.mul tendsto_inv_atTop_nhds_zero_nat
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have h5 := h2.add h3
  rw [add_zero] at h5
  exact h5.congr fun n => by ring

end Variance

section Limit

 
noncomputable def meanSquareFeature (K : Kernel E E) (f : E → ℝ) (y : E) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[cellMean K f y, cellMean K f y ^ 2]

theorem stronglyMeasurable_meanSquareFeature (hf : Measurable f) :
    StronglyMeasurable (meanSquareFeature K f) := by
  have hm := measurable_cellMean (K := K) hf
  refine Measurable.stronglyMeasurable ?_
  refine (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp (Measurable.of_eval fun i => ?_)
  fin_cases i
  · exact hm
  · exact hm.pow_const 2

theorem norm_meanSquareFeature_le [IsMarkovKernel K] (hB : ∀ y, |f y| ≤ B) (y : E) :
    ‖meanSquareFeature K f y‖ ≤ √(B ^ 2 + (B ^ 2) ^ 2) := by
  have hb := abs_cellMean_le (K := K) hB y
  have h1 : cellMean K f y ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [meanSquareFeature, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  exact add_le_add h1 (pow_le_pow_left₀ (sq_nonneg _) h1 2)

theorem integral_meanSquareFeature (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) [IsMarkovKernel K]
    (q : Measure E) [IsProbabilityMeasure q] (i : Fin 2) :
    (∫ y, meanSquareFeature K f y ∂q) i = ∫ y, meanSquareFeature K f y i ∂q := by
  have hi : Integrable (meanSquareFeature K f) q :=
    Integrable.of_bound (stronglyMeasurable_meanSquareFeature hf).aestronglyMeasurable _
      (ae_of_all _ fun y => norm_meanSquareFeature_le hB y)
  exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integral_comp_comm hi).symm

variable [StandardBorelSpace E] [Nonempty E]

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem UsesKernel.smoothedVariance_eq (h : UsesKernel R K) (n : ℕ) (x : Fin n → E) :
    smoothedVariance R f n x = Var[cellMean K f; R.opinion n x] := by
  have h1 : (fun y => ∫ z, f z ∂(R.smoothing n (x, y))) = cellMean K f :=
    funext fun y => by rw [h, cellMean]
  rw [smoothedVariance, h1]

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem UsesKernel.settlesAt (h : UsesKernel R K) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (ψ : EuclideanSpace ℝ (Fin 2)) :
    SettlesAt R f (meanSquareFeature K f) ψ (ψ 1 - ψ 0 ^ 2) := by
  have := h.isMarkovKernel
  intro ε hε
  have hc : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u 1 - u 0 ^ 2 := by fun_prop
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hc.continuousAt ε hε
  refine ⟨δ / 2, half_pos hδ, 0, fun n _ x hx => ?_⟩
  have h1 := hd (x := ∫ z, meanSquareFeature K f z ∂R.opinion n x)
    (by rw [dist_eq_norm]; linarith)
  rw [Real.dist_eq, integral_meanSquareFeature hf hB, integral_meanSquareFeature hf hB] at h1
  rw [h.smoothedVariance_eq, variance_eq_sub (memLp_two_of_abs_le (measurable_cellMean hf)
    (abs_cellMean_le hB))]
  exact h1.le

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]




theorem UsesKernel.ae_tendsto_terminalErrorKernel (h : UsesKernel R K) (ha : 0 < a)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂R.workingLaw, ∀ φ : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => ∫ z, φ z ∂terminalErrorKernel R f n (samplePrefix n ω)) atTop
        (𝓝 (∫ z, φ z ∂gaussianReal 0
          Var[cellMean K f; (R.occupation ω : Measure E)].toNNReal)) := by
  have := h.isMarkovKernel
  have hm := measurable_cellMean (K := K) hf
  have hb := abs_cellMean_le (K := K) hB
  have hB2 (y : E) : |cellMean K f y ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2
  filter_upwards [ae_working_limits R ha hm hb, ae_working_limits R ha (hm.pow_const 2) hB2]
    with ω h1 h2 φ
  set M : Measure E := (R.occupation ω : Measure E) with hM
  set ψ := ∫ z, meanSquareFeature K f z ∂M with hψ
  have h0 : ψ 0 = ∫ z, cellMean K f z ∂M := integral_meanSquareFeature hf hB M 0
  have h3 : ψ 1 = ∫ z, cellMean K f z ^ 2 ∂M := integral_meanSquareFeature hf hB M 1
  have hv : ψ 1 - ψ 0 ^ 2 = Var[cellMean K f; M] := by
    rw [variance_eq_sub (memLp_two_of_abs_le hm hb), h0, h3]
    rfl
  have hx : Tendsto (fun n => ∫ z, meanSquareFeature K f z ∂R.opinion n (samplePrefix n ω)) atTop
      (𝓝 ψ) := by
    have h4 : Tendsto (fun n => ⇑(∫ z, meanSquareFeature K f z ∂R.opinion n (samplePrefix n ω)))
        atTop (𝓝 ⇑ψ) := by
      refine tendsto_pi_nhds.2 fun i => ?_
      fin_cases i
      · change Tendsto (fun n => (∫ z, meanSquareFeature K f z
          ∂R.opinion n (samplePrefix n ω)) 0) atTop (𝓝 (ψ 0))
        rw [h0]
        exact h1.1.congr fun n => (integral_meanSquareFeature hf hB _ 0).symm
      · change Tendsto (fun n => (∫ z, meanSquareFeature K f z
          ∂R.opinion n (samplePrefix n ω)) 1) atTop (𝓝 (ψ 1))
        rw [h3]
        exact h2.1.congr fun n => (integral_meanSquareFeature hf hB _ 1).symm
    exact (PiLp.homeomorph 2 fun _ : Fin 2 => ℝ).symm.continuous.continuousAt.tendsto.comp h4
  have h5 := tendsto_scaledFeatureLaw_of_settlesAt (R := R) ha hf hB
    (stronglyMeasurable_meanSquareFeature (K := K) hf) (norm_meanSquareFeature_le hB)
    (by rw [hv]; exact variance_nonneg _ _) (h.settlesAt hf hB ψ) tendsto_id
    (fun n => samplePrefix n ω) hx
  rw [hv] at h5
  have h6 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h5) φ
  refine h6.congr fun n => ?_
  rw [terminalErrorKernel_apply R ha hf hB]
  rfl

end Limit

end CovarianceLoss.FixedKernel
