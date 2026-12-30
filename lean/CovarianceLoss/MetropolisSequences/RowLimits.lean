import CovarianceLoss.GeneralGains.KernelRule
import CovarianceLoss.MetropolisSequences.CountableLimits














namespace CovarianceLoss.MetropolisSequences

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.FixedKernel
open CovarianceLoss.StationaryPrediction CovarianceLoss.GeneralGains
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  {ι : Type*} {φ : ι → E → ℝ}

section Covariance

variable {p : ℕ → Measure E} [∀ n, IsProbabilityMeasure (p n)] {q : Measure E}
  [IsProbabilityMeasure q] {κ : ℕ → Kernel E E} [∀ n, IsMarkovKernel (κ n)] {κ₀ : Kernel E E}
  [IsMarkovKernel κ₀]



theorem tendsto_limitCovariance
    (hp : ∀ y, Tendsto (fun n => (p n).real {y}) atTop (𝓝 (q.real {y})))
    (hκ : ∀ y, q.real {y} ≠ 0 → ∀ z, Tendsto (fun n => (κ n y).real {z}) atTop
      (𝓝 ((κ₀ y).real {z})))
    (hC : ∀ i, ∃ C, ∀ y, |φ i y| ≤ C) :
    Tendsto (fun n => limitCovariance (κ n) (p n) φ) atTop (𝓝 (limitCovariance κ₀ q φ)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  obtain ⟨C, hC1⟩ := hC i
  obtain ⟨D, hD1⟩ := hC j
  have h1 : Tendsto (fun n => ∫ y, cellMean (κ n) (φ i) y * cellMean (κ n) (φ j) y ∂p n) atTop
      (𝓝 (∫ y, cellMean κ₀ (φ i) y * cellMean κ₀ (φ j) y ∂q)) := by
    refine tendsto_integral_of_tendsto_mass hp (C := C * D) (fun n y => ?_) fun y hy => ?_
    · rw [abs_mul]
      exact mul_le_mul (abs_cellMean_le hC1 y) (abs_cellMean_le hD1 y) (abs_nonneg _)
        ((abs_nonneg _).trans (hC1 y))
    · exact (tendsto_integral_of_tendsto_mass_const (hκ y hy) hC1).mul
        (tendsto_integral_of_tendsto_mass_const (hκ y hy) hD1)
  exact h1.sub ((tendsto_integral_of_tendsto_mass_const hp hC1).mul
    (tendsto_integral_of_tendsto_mass_const hp hD1))

end Covariance

section Limits

variable {P : Measure (ℕ → E)} [IsProbabilityMeasure P] {Q : ∀ n, Kernel (Fin n → E) E}
  [∀ n, IsMarkovKernel (Q n)] {M : Kernel (ℕ → E) E} [IsMarkovKernel M]

theorem ae_tendsto_mass (hM : IsDirectingMeasure P Q M) : ∀ᵐ ω ∂P, ∀ y,
    Tendsto (fun n => (Q n (samplePrefix n ω)).real {y}) atTop (𝓝 ((M ω).real {y})) := by
  refine ae_all_iff.2 fun y => ?_
  have hy : MeasurableSet ({y} : Set E) := measurableSet_singleton y
  filter_upwards [ae_tendsto_forecast hM (measurable_one.indicator hy) (C := 1) fun z => by
    by_cases hz : z ∈ ({y} : Set E) <;> simp [hz]] with ω hω
  simpa only [forecast, integral_indicator_one hy] using hω




theorem ae_tendsto_tvDist (hM : IsDirectingMeasure P Q M) :
    ∀ᵐ ω ∂P, Tendsto (fun n => tvDist (Q n (samplePrefix n ω)) (M ω)) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_mass hM] with ω hω
  have h1 := (tendsto_half_tvDist hω).const_mul 2
  rw [mul_zero] at h1
  exact h1.congr fun n => by ring

variable {K : ∀ n, Kernel ((Fin n → E) × E) E} [∀ n, IsMarkovKernel (K n)] {γ b : ℕ → ℝ} {c : ℝ}

omit [IsProbabilityMeasure P] in


theorem ae_rowCovariance_eq (h : GainRecursion P Q K γ) (hC : ∀ i, ∃ C, ∀ y, |φ i y| ≤ C)
    (i j : ι) : ∀ᵐ ω ∂P, ∀ n, rowCovariance Q K (φ i) (φ j) n ω =
      limitCovariance ((K n).sectR (samplePrefix n ω)) (Q n (samplePrefix n ω)) φ i j := by
  have hm (i : ι) : Measurable (φ i) := measurable_of_countable _
  have h1 (i : ι) : ∀ᵐ ω ∂P, ∀ n,
      ∫ y, rowMean K (φ i) n (samplePrefix n ω, y) ∂Q n (samplePrefix n ω) =
        forecast Q (φ i) n ω := ae_all_iff.2 fun n => by
    obtain ⟨C, hC⟩ := hC i
    exact h.ae_integral_rowMean (hm i) hC n
  filter_upwards [h1 i, h1 j] with ω hi hj n
  have hL (i : ι) : MemLp (fun y => rowMean K (φ i) n (samplePrefix n ω, y)) 2
      (Q n (samplePrefix n ω)) := by
    obtain ⟨C, hC⟩ := hC i
    exact .of_bound (measurable_of_countable _).aestronglyMeasurable C
      (ae_of_all _ fun y => abs_rowMean_le hC n _)
  have h2 := covariance_eq_sub (hL i) (hL j)
  rw [covariance, hi n, hj n] at h2
  exact h2

 
noncomputable def limitErrors (Q : ∀ n, Kernel (Fin n → E) E) (M : Kernel (ℕ → E) E) (b : ℕ → ℝ)
    (φ : ι → E → ℝ) : ℕ → (ℕ → E) → EuclideanSpace ℝ ι :=
  scaledErrors Q b φ fun i ω => ∫ y, φ i y ∂M ω

omit [IsProbabilityMeasure P] [IsMarkovKernel M] in
theorem measurable_limitErrors (n : ℕ) : Measurable (limitErrors Q M b φ n) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i =>
    ((stronglyMeasurable_integral_directing (measurable_of_countable (φ i))).measurable.sub
      ((stronglyMeasurable_forecast (measurable_of_countable (φ i)) n).mono
        ((prefixFiltration E).le n)).measurable).const_mul (b n))

variable [Fintype ι] [DecidableEq ι] [Nonempty E]





theorem ae_tendsto_condLaw_of_rows (h : GainRecursion P Q K γ) (hb : IsScale γ b c)
    (hM : IsDirectingMeasure P Q M) {L : (ℕ → E) → Kernel E E} [∀ ω, IsMarkovKernel (L ω)]
    (hL : ∀ᵐ ω ∂P, ∀ y, (M ω).real {y} ≠ 0 → ∀ z, Tendsto (fun n =>
      (K n (samplePrefix n ω, y)).real {z}) atTop (𝓝 ((L ω y).real {z})))
    (hC : ∀ i, ∃ C, ∀ y, |φ i y| ≤ C) {κ : ∀ n, Kernel (Fin n → E) (EuclideanSpace ℝ ι)}
    [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n, HasCondDistrib (limitErrors Q M b φ n) (samplePrefix n) (κ n) P) :
    ∀ᵐ ω ∂P, (limitCovariance (L ω) (M ω) φ).PosSemidef ∧
      Tendsto (fun n => (κ n (samplePrefix n ω)).toProbabilityMeasure) atTop
        (𝓝 (multivariateGaussian 0 (c • limitCovariance (L ω) (M ω) φ)).toProbabilityMeasure) := by
  have hm (i : ι) : Measurable (φ i) := measurable_of_countable _
  choose B hB using hC
  have hC' (i : ι) (y : E) : |φ i y| ≤ ∑ j, |B j| :=
    ((hB i y).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  refine h.ae_tendsto_condLaw hb hm hC' (Θ := fun i ω => ∫ y, φ i y ∂M ω)
    (fun i => (stronglyMeasurable_integral_directing (hm i)).measurable)
    (fun i => ae_tendsto_forecast hM (hm i) (hC' i))
    (S := fun ω => limitCovariance (L ω) (M ω) φ) (fun i j => ?_) hκ
  filter_upwards [ae_tendsto_mass hM, hL, ae_rowCovariance_eq h (fun i => ⟨B i, hB i⟩) i j]
    with ω h1 h2 h3
  have h4 := tendsto_limitCovariance (κ := fun n => (K n).sectR (samplePrefix n ω)) h1 h2
    fun i => ⟨B i, hB i⟩
  exact ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h4 i) j)).congr fun n => (h3 n).symm

end Limits

end CovarianceLoss.MetropolisSequences
