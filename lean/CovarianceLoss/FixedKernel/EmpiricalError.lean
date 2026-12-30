import CovarianceLoss.FixedKernel.ConditionalLimit
import CovarianceLoss.FixedKernel.StableLimit














namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a} {K : Kernel E E}
  {f : E → ℝ} {B : ℝ}



noncomputable def empiricalStep (R : HarmonicRule E a) (f : E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  f (ω n) - opinionMean R f n ω -
    ((n : ℝ) + 1) * (opinionMean R f (n + 1) ω - opinionMean R f n ω)

 
noncomputable def empiricalError (R : HarmonicRule E a) (f : E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (ω i) - opinionMean R f n ω)

 
theorem sum_empiricalStep (n : ℕ) (ω : ℕ → E) :
    ∑ k ∈ Finset.range n, empiricalStep R f k ω =
      ∑ i ∈ Finset.range n, f (ω i) - n * opinionMean R f n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, empiricalStep]
    push_cast
    ring

theorem empiricalError_eq (n : ℕ) (ω : ℕ → E) :
    empiricalError R f n ω = (∑ k ∈ Finset.range n, empiricalStep R f k ω) / √(n : ℝ) := by
  rw [sum_empiricalStep, empiricalError]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    have h2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt h0.le
    rw [eq_div_iff h1]
    calc √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (ω i) - opinionMean R f n ω) * √(n : ℝ)
        = √(n : ℝ) * √(n : ℝ) *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (ω i) - opinionMean R f n ω) := by ring
      _ = ∑ i ∈ Finset.range n, f (ω i) - n * opinionMean R f n ω := by
          rw [h2, mul_sub, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]

theorem measurable_empiricalStep (hf : Measurable f) (n : ℕ) : Measurable (empiricalStep R f n) :=
  ((hf.comp (measurable_pi_apply n)).sub (measurable_opinionMean hf n)).sub
    (((measurable_opinionMean hf (n + 1)).sub (measurable_opinionMean hf n)).const_mul _)

theorem stronglyMeasurable_empiricalStep (hf : Measurable f) (n : ℕ) :
    StronglyMeasurable[prefixFiltration E (n + 1)] (empiricalStep R f n) := by
  have h1 : StronglyMeasurable[prefixFiltration E (n + 1)] fun ω : ℕ → E => f (ω n) := by
    have h2 : StronglyMeasurable fun x : Fin (n + 1) → E => f (x (Fin.last n)) :=
      (hf.comp (measurable_pi_apply _)).stronglyMeasurable
    exact h2.comp_measurable (comap_measurable (samplePrefix (n + 1)))
  have h3 := (stronglyMeasurable_opinionMean (R := R) hf n).mono
    ((prefixFiltration E).mono n.le_succ)
  exact (h1.sub h3).sub
    (((stronglyMeasurable_opinionMean (R := R) hf (n + 1)).sub h3).const_mul _)

 
theorem UsesKernel.empiricalStep_eq (h : UsesKernel R K) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) (ω : ℕ → E) :
    empiricalStep R f n ω = f (ω n) - cellMean K f (ω n) +
      a * (opinionMean R f (n + 1) ω - opinionMean R f n ω) := by
  have h0 : a + n + 1 ≠ 0 := by positivity
  have h1 := h.increment_eq ha hf hB n ω
  rw [eq_div_iff h0] at h1
  rw [empiricalStep]
  linear_combination -h1

 
theorem UsesKernel.abs_empiricalStep_le (h : UsesKernel R K) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) (ω : ℕ → E) : |empiricalStep R f n ω| ≤ 4 * B := by
  have h1 := h.abs_mul_increment_le ha hf hB n ω
  have h2 := abs_sub (f (ω n)) (opinionMean R f n ω)
  have h3 := abs_sub (f (ω n) - opinionMean R f n ω)
    (((n : ℝ) + 1) * (opinionMean R f (n + 1) ω - opinionMean R f n ω))
  rw [empiricalStep]
  linarith [hB (ω n), abs_opinionMean_le (R := R) hB n ω]



theorem UsesKernel.sqrt_mul_abs_increment_le (h : UsesKernel R K) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) (ω : ℕ → E) :
    √((n : ℝ) + 1) * |opinionMean R f (n + 1) ω - opinionMean R f n ω| ≤ 2 * B := by
  have h1 := h.abs_mul_increment_le ha hf hB n ω
  have h2 : (0 : ℝ) < n + 1 := by positivity
  rw [abs_mul, abs_of_pos h2] at h1
  refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)).trans h1
  rw [Real.sqrt_le_left h2.le]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

section Limit

variable [StandardBorelSpace E] [Nonempty E]

 
theorem condExp_next (R : HarmonicRule E a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (n : ℕ) :
    R.workingLaw[fun ω => f (ω n) | prefixFiltration E n] =ᵐ[R.workingLaw] opinionMean R f n := by
  have h1 : Integrable (fun ω : ℕ → E => f (ω n)) R.workingLaw :=
    integrable_of_abs_le (hf.comp (measurable_pi_apply n)) fun ω => hB (ω n)
  exact condExp_next_working R n (φ := fun p : (Fin n → E) × E => f p.2)
    (hf.comp measurable_snd).stronglyMeasurable h1

theorem integrable_opinionMean (R : HarmonicRule E a) (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    (n : ℕ) : Integrable (opinionMean R f n) R.workingLaw :=
  integrable_of_abs_le (measurable_opinionMean hf n) (abs_opinionMean_le hB n)

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

 
theorem condExp_opinionMean_succ (R : HarmonicRule E a) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) :
    R.workingLaw[opinionMean R f (n + 1) | prefixFiltration E n] =ᵐ[R.workingLaw]
      opinionMean R f n := by
  have h1 := condExp_occupation R ha hf hB (n + 1)
  have h2 := condExp_condExp_of_le (μ := R.workingLaw)
    (f := fun ω => ∫ z, f z ∂(R.occupation ω : Measure E))
    ((prefixFiltration E).mono n.le_succ) ((prefixFiltration E).le (n + 1))
  exact (condExp_congr_ae h1.symm).trans (h2.trans (condExp_occupation R ha hf hB n))

 
theorem condExp_empiricalStep (R : HarmonicRule E a) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) :
    R.workingLaw[empiricalStep R f n | prefixFiltration E n] =ᵐ[R.workingLaw] 0 := by
  have h1 : Integrable (fun ω : ℕ → E => f (ω n)) R.workingLaw :=
    integrable_of_abs_le (hf.comp (measurable_pi_apply n)) fun ω => hB (ω n)
  have h2 := integrable_opinionMean R hf hB n
  have h3 := integrable_opinionMean R hf hB (n + 1)
  have h4 : R.workingLaw[opinionMean R f n | prefixFiltration E n] = opinionMean R f n :=
    condExp_of_stronglyMeasurable ((prefixFiltration E).le n)
      (stronglyMeasurable_opinionMean hf n) h2
  have h5 : empiricalStep R f n = ((fun ω : ℕ → E => f (ω n)) - opinionMean R f n) -
      ((n : ℝ) + 1) • (opinionMean R f (n + 1) - opinionMean R f n) := by
    funext ω
    rfl
  have h6 := condExp_sub (h1.sub h2) ((h3.sub h2).smul ((n : ℝ) + 1)) (prefixFiltration E n)
  have h7 := condExp_sub h1 h2 (prefixFiltration E n)
  have h8 := condExp_smul (μ := R.workingLaw) ((n : ℝ) + 1)
    (opinionMean R f (n + 1) - opinionMean R f n) (prefixFiltration E n)
  have h9 := condExp_sub h3 h2 (prefixFiltration E n)
  rw [h5]
  filter_upwards [h6, h7, h8, h9, condExp_opinionMean_succ R ha hf hB n, condExp_next R hf hB n]
    with ω e6 e7 e8 e9 e10 e11
  rw [e6, Pi.sub_apply, e7, e8, Pi.sub_apply, Pi.smul_apply, e9, Pi.sub_apply, h4, e10, e11]
  simp



theorem UsesKernel.ae_integral_mul_cellMean (h : UsesKernel R K) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂R.workingLaw,
      ∫ y, cellMean K f y ∂(R.occupation ω : Measure E) =
          ∫ y, f y ∂(R.occupation ω : Measure E) ∧
      ∫ y, f y * cellMean K f y ∂(R.occupation ω : Measure E) =
          ∫ y, cellMean K f y ^ 2 ∂(R.occupation ω : Measure E) := by
  have := h.isMarkovKernel
  filter_upwards [h.ae_comp_occupation ha] with ω hω
  refine ⟨integral_cellMean hω hf hB, ?_⟩
  rw [integral_mul_cellMean hω (h.comp_row ha) hf hB hf hB]
  simp only [sq]

 
theorem UsesKernel.ae_integral_sub_cellMean_sq (h : UsesKernel R K) (ha : 0 < a)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂R.workingLaw, ∫ y, (f y - cellMean K f y) ^ 2 ∂(R.occupation ω : Measure E) =
      Var[f; (R.occupation ω : Measure E)] - Var[cellMean K f; (R.occupation ω : Measure E)] := by
  have := h.isMarkovKernel
  filter_upwards [h.ae_comp_occupation ha] with ω hω
  exact integral_sub_cellMean_sq hω (h.comp_row ha) hf hB

 
theorem UsesKernel.ae_tendsto_average_sq (h : UsesKernel R K) (ha : 0 < a) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂R.workingLaw, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, empiricalStep R f k ω ^ 2) atTop
      (𝓝 (Var[f; (R.occupation ω : Measure E)] -
        Var[cellMean K f; (R.occupation ω : Measure E)])) := by
  have := h.isMarkovKernel
  have hm := measurable_cellMean (K := K) hf
  have hg (y : E) : |f y - cellMean K f y| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hB y, abs_cellMean_le (K := K) hB y])
  have hg2 (y : E) : |(f y - cellMean K f y) ^ 2| ≤ (2 * B) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg y) 2
  filter_upwards [ae_working_limits R ha ((hf.sub hm).pow_const 2) hg2,
    h.ae_integral_sub_cellMean_sq ha hf hB] with ω h1 h2
  rw [← h2]
  set δ : ℕ → ℝ := fun n => opinionMean R f (n + 1) ω - opinionMean R f n ω with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => 2 * B * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * B)
    refine squeeze_zero_norm (fun n => ?_) h3
    have h4 := h.abs_mul_increment_le ha hf hB n ω
    have h5 : (0 : ℝ) < n + 1 := by positivity
    rw [abs_mul, abs_of_pos h5] at h4
    rw [Real.norm_eq_abs, mul_one_div, le_div_iff₀ h5]
    linarith
  have h6 : Tendsto (fun n : ℕ => 2 * a * (f (ω n) - cellMean K f (ω n)) * δ n + a ^ 2 * δ n ^ 2)
      atTop (𝓝 0) := by
    have h7 : Tendsto (fun n : ℕ => 2 * a * (f (ω n) - cellMean K f (ω n)) * δ n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_)
        (by simpa using (hδ0.norm).const_mul (2 * a * (2 * B)))
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg _) (by positivity))
        (norm_nonneg _)
    simpa using h7.add ((hδ0.pow 2).const_mul (a ^ 2))
  have h8 := h1.2.add h6.cesaro
  rw [add_zero] at h8
  refine h8.congr fun n => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.empiricalStep_eq ha hf hB]
  simp only [hδ, Pi.sub_apply]
  ring

theorem measurable_variance_occupation (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    Measurable fun ω => Var[f; (R.occupation ω : Measure E)] := by
  have h1 (ω : ℕ → E) : Var[f; (R.occupation ω : Measure E)] =
      ∫ y, f y ^ 2 ∂(R.occupation ω : Measure E) -
        (∫ y, f y ∂(R.occupation ω : Measure E)) ^ 2 := by
    rw [variance_eq_sub (memLp_two_of_abs_le hf hB)]
    rfl
  simp only [h1]
  exact (measurable_integral_occupation (hf.pow_const 2)).sub
    ((measurable_integral_occupation hf).pow_const 2)

 
noncomputable def errorVariance (R : HarmonicRule E a) (K : Kernel E E) (f : E → ℝ) (ω : ℕ → E) :
    ℝ := Var[f; (R.occupation ω : Measure E)] - Var[cellMean K f; (R.occupation ω : Measure E)]

theorem measurable_errorVariance [IsMarkovKernel K] (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    Measurable (errorVariance R K f) :=
  (measurable_variance_occupation hf hB).sub
    (measurable_variance_occupation (measurable_cellMean hf) (abs_cellMean_le hB))





theorem UsesKernel.stableLimit_empiricalError [IsMarkovKernel K] (h : UsesKernel R K) (ha : 0 < a)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    StableLimit R.workingLaw (empiricalError R f)
      (normalKernel (measurable_errorVariance (R := R) (K := K) hf hB)) := by
  have h1 := stableLimit_martingale (μ := R.workingLaw) (ℱ := prefixFiltration E)
    (ψ := empiricalStep R f) (C := 4 * B) (stronglyMeasurable_empiricalStep hf)
    (h.abs_empiricalStep_le ha hf hB) (condExp_empiricalStep R ha hf hB)
    (measurable_errorVariance (R := R) (K := K) hf hB) (h.ae_tendsto_average_sq ha hf hB)
  have h2 : empiricalError R f = fun n ω =>
      (∑ k ∈ Finset.range n, empiricalStep R f k ω) / √(n : ℝ) := by
    funext n ω
    exact empiricalError_eq n ω
  rw [h2]
  exact h1

omit [StandardBorelSpace E] [Nonempty E] [PolishSpace E] in


theorem errorVariance_indicator [IsMarkovKernel K] {A : Set E} (hA : MeasurableSet A)
    (ω : ℕ → E) : errorVariance R K (A.indicator 1) ω =
      (R.occupation ω : Measure E).real A * (1 - (R.occupation ω : Measure E).real A) -
        Var[fun y => (K y).real A; (R.occupation ω : Measure E)] := by
  have h1 : cellMean K (A.indicator 1) = fun y => (K y).real A := by
    funext y
    rw [cellMean, integral_indicator_one hA]
  have hb (y : E) : |A.indicator (1 : E → ℝ) y| ≤ 1 := by
    by_cases hy : y ∈ A <;> simp [hy]
  have h2 : (A.indicator (1 : E → ℝ)) ^ 2 = A.indicator 1 := by
    funext y
    by_cases hy : y ∈ A <;> simp [hy]
  rw [errorVariance, h1, variance_eq_sub (memLp_two_of_abs_le (measurable_one.indicator hA) hb),
    h2, integral_indicator_one hA]
  ring

end Limit

end CovarianceLoss.FixedKernel
