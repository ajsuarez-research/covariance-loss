import CovarianceLoss.GaussianInterval.LawQuantile
import CovarianceLoss.GaussianInterval.RareRule












namespace CovarianceLoss.DistributionLimit

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

section Grid

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

 
theorem real_Iio_lawQuantile_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ν.real (Iio (lawQuantile ν p)) ≤ p := by
  have h1 : Tendsto (fun x => ν.real (Iic x)) (𝓝[<] lawQuantile ν p)
      (𝓝 (ν.real (Iio (lawQuantile ν p)))) := by
    have h2 := (cdf ν).measure_Iio (tendsto_cdf_atBot ν) (lawQuantile ν p)
    have h3 := (monotone_cdf ν).tendsto_leftLim (lawQuantile ν p)
    rw [measure_cdf] at h2
    have h4 : ν.real (Iio (lawQuantile ν p)) = Function.leftLim (cdf ν) (lawQuantile ν p) := by
      rw [measureReal_def, h2, sub_zero, ENNReal.toReal_ofReal]
      exact ge_of_tendsto h3 (Eventually.of_forall fun x => cdf_nonneg ν x)
    have h5 : (fun x => ν.real (Iic x)) = cdf ν := funext fun x => (cdf_eq_real ν x).symm
    rw [h4, h5]
    exact h3
  refine le_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun x hx => ?_)
  exact (not_le.1 fun h => absurd ((lawQuantile_le_iff ν hp0 hp1).2 h) (not_le.2 hx)).le

 
theorem exists_finite_levels {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℝ, ∀ (m : Measure ℝ) [IsZeroOrProbabilityMeasure m] (δ : ℝ), 0 ≤ δ →
      (∀ x ∈ s, |m.real (Iic x) - ν.real (Iic x)| ≤ δ ∧ |m.real (Iio x) - ν.real (Iio x)| ≤ δ) →
      ∀ t, |m.real (Iic t) - ν.real (Iic t)| ≤ δ + ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  set N : ℕ := k + 1 with hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hNε : 1 / (N : ℝ) ≤ ε := by
    rw [hN]
    push_cast
    exact hk.le
  refine ⟨(Finset.range N).image fun j : ℕ => lawQuantile ν (j / N), fun m _ δ hδ h t => ?_⟩
  have h0 : 0 ≤ ν.real (Iic t) := measureReal_nonneg
  have h1 : ν.real (Iic t) ≤ 1 := measureReal_le_one
  have hp {j : ℕ} (hj0 : 0 < j) (hjN : j < N) : 0 < (j : ℝ) / N ∧ (j : ℝ) / N < 1 :=
    ⟨by positivity, (div_lt_one hN0).2 (Nat.cast_lt.2 hjN)⟩
  have hs {j : ℕ} (hjN : j < N) := h (lawQuantile ν (j / N))
    (Finset.mem_image_of_mem (fun j : ℕ => lawQuantile ν (j / N)) (Finset.mem_range.2 hjN))
  rw [abs_le]
  constructor
  · rcases h0.eq_or_lt with h2 | h2
    · linarith [measureReal_nonneg (μ := m) (s := Iic t)]
    obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, (j : ℝ) < N * ν.real (Iic t) ∧ N * ν.real (Iic t) ≤ j + 1 := by
      have h3 : 0 < ⌈N * ν.real (Iic t)⌉₊ := Nat.ceil_pos.2 (by positivity)
      have h4 := Nat.ceil_lt_add_one (mul_nonneg hN0.le h0)
      have h5 := Nat.le_ceil (N * ν.real (Iic t))
      have h6 : ((⌈N * ν.real (Iic t)⌉₊ - 1 : ℕ) : ℝ) = ⌈N * ν.real (Iic t)⌉₊ - 1 := by
        rw [Nat.cast_sub h3, Nat.cast_one]
      exact ⟨⌈N * ν.real (Iic t)⌉₊ - 1, by rw [h6]; linarith, by rw [h6]; linarith⟩
    have h3 : ν.real (Iic t) ≤ j / N + 1 / N := by
      rw [← add_div, le_div_iff₀ hN0, mul_comm]
      exact hj2
    have hjN : j < N := by
      have h4 : (j : ℝ) < N := hj1.trans_le (mul_le_of_le_one_right hN0.le h1)
      exact_mod_cast h4
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hj0, Nat.cast_zero, zero_div, zero_add] at h3
      linarith [measureReal_nonneg (μ := m) (s := Iic t)]
    · have h4 : lawQuantile ν (j / N) ≤ t := by
        rw [lawQuantile_le_iff ν (hp hj0 hjN).1 (hp hj0 hjN).2, div_le_iff₀ hN0, mul_comm]
        exact hj1.le
      have h5 : m.real (Iic (lawQuantile ν (j / N))) ≤ m.real (Iic t) :=
        measureReal_mono (Iic_subset_Iic.2 h4)
      have h6 : (j : ℝ) / N ≤ ν.real (Iic (lawQuantile ν (j / N))) :=
        (lawQuantile_le_iff ν (hp hj0 hjN).1 (hp hj0 hjN).2).1 le_rfl
      linarith [(abs_le.1 (hs hjN).1).1]
  · obtain ⟨j, hj0, hj1, hj2⟩ : ∃ j : ℕ, 0 < j ∧ N * ν.real (Iic t) < j ∧
        (j : ℝ) ≤ N * ν.real (Iic t) + 1 :=
      ⟨⌊N * ν.real (Iic t)⌋₊ + 1, Nat.succ_pos _, by
        push_cast
        exact Nat.lt_floor_add_one _, by
        push_cast
        linarith [Nat.floor_le (mul_nonneg hN0.le h0)]⟩
    have h2 : (j : ℝ) / N ≤ ν.real (Iic t) + 1 / N := by
      rw [div_le_iff₀ hN0, add_mul, one_div_mul_cancel hN0.ne', mul_comm (ν.real (Iic t))]
      exact hj2
    by_cases hjN : j < N
    · have h3 : t < lawQuantile ν (j / N) := by
        rw [← not_le, lawQuantile_le_iff ν (hp hj0 hjN).1 (hp hj0 hjN).2, not_le,
          lt_div_iff₀ hN0, mul_comm]
        exact hj1
      have h4 : m.real (Iic t) ≤ m.real (Iio (lawQuantile ν (j / N))) :=
        measureReal_mono (Iic_subset_Iio.2 h3)
      have h5 := real_Iio_lawQuantile_le ν (hp hj0 hjN).1 (hp hj0 hjN).2
      linarith [(abs_le.1 (hs hjN).2).2]
    · have h3 : (1 : ℝ) ≤ j / N := by
        rw [one_le_div hN0]
        exact Nat.cast_le.2 (not_lt.1 hjN)
      have h4 : m.real (Iic t) ≤ 1 := measureReal_le_one
      linarith



theorem exists_countable_levels : ∃ S : Set ℝ, S.Countable ∧
    ∀ (m : ℕ → Measure ℝ) [∀ n, IsZeroOrProbabilityMeasure (m n)],
      (∀ x ∈ S, Tendsto (fun n => (m n).real (Iic x)) atTop (𝓝 (ν.real (Iic x))) ∧
        Tendsto (fun n => (m n).real (Iio x)) atTop (𝓝 (ν.real (Iio x)))) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, |(m n).real (Iic t) - ν.real (Iic t)| ≤ ε := by
  have hpos (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  choose s hs using fun k : ℕ => exists_finite_levels ν (hpos k)
  refine ⟨⋃ k, (s k : Set ℝ), countable_iUnion fun k => (s k).countable_toSet,
    fun m _ h ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  have h1 : ∀ᶠ n in atTop, ∀ x ∈ s k, |(m n).real (Iic x) - ν.real (Iic x)| ≤ ε / 2 ∧
      |(m n).real (Iio x) - ν.real (Iio x)| ≤ ε / 2 := by
    refine (Filter.eventually_all_finset (s k)).2 fun x hx => ?_
    have hx' : x ∈ ⋃ k, (s k : Set ℝ) := mem_iUnion.2 ⟨k, hx⟩
    filter_upwards [Metric.tendsto_nhds.1 (h x hx').1 (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.1 (h x hx').2 (ε / 2) (half_pos hε)] with n h2 h3
    rw [Real.dist_eq] at h2 h3
    exact ⟨h2.le, h3.le⟩
  filter_upwards [h1] with n hn t
  exact (hs k (m n) (ε / 2) (half_pos hε).le hn t).trans (by linarith)

end Grid

section Sampling

variable {E : Type*} [MeasurableSpace E]

instance isZeroOrProbabilityMeasure_empiricalLaw {n : ℕ} (x : Fin n → E) :
    IsZeroOrProbabilityMeasure (empiricalLaw x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Or.inl ?_⟩
    rw [empiricalLaw, weightedAtoms_univ x fun _ => by positivity]
    simp
  · have : NeZero n := ⟨hn.ne'⟩
    infer_instance




theorem ae_uniform_frequencies (P : Measure E) [IsProbabilityMeasure P] {f : E → ℝ}
    (hf : Measurable f) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t,
      |(empiricalLaw (samplePrefix n ω)).real {x | f x ≤ t} - P.real {x | f x ≤ t}| ≤ ε := by
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  obtain ⟨S, hS, h⟩ := exists_countable_levels (P.map f)
  have h1 {A : Set ℝ} (hA : MeasurableSet A) : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => (empiricalLaw (samplePrefix n ω)).real (f ⁻¹' A)) atTop
        (𝓝 (P.real (f ⁻¹' A))) := by
    have h2 := ae_tendsto_empMean (P := P) (φ := (f ⁻¹' A).indicator fun _ => (1 : ℝ))
      (measurable_const.indicator (hf hA)) ((integrable_const (1 : ℝ)).indicator (hf hA))
    rw [integral_indicator_const _ (hf hA), smul_eq_mul, mul_one] at h2
    filter_upwards [h2] with ω hω
    refine hω.congr fun n => ?_
    rw [real_empiricalLaw _ (hf hA), empiricalMean_real]
  have h3 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ x ∈ S,
      Tendsto (fun n => (empiricalLaw (samplePrefix n ω)).real (f ⁻¹' Iic x)) atTop
        (𝓝 (P.real (f ⁻¹' Iic x))) ∧
      Tendsto (fun n => (empiricalLaw (samplePrefix n ω)).real (f ⁻¹' Iio x)) atTop
        (𝓝 (P.real (f ⁻¹' Iio x))) :=
    (ae_ball_iff hS).2 fun x _ => (h1 measurableSet_Iic).and (h1 measurableSet_Iio)
  filter_upwards [h3] with ω hω ε hε
  have h4 (n : ℕ) : IsZeroOrProbabilityMeasure ((empiricalLaw (samplePrefix n ω)).map f) :=
    inferInstance
  have h5 := h (fun n => (empiricalLaw (samplePrefix n ω)).map f) (fun x hx => by
    simp only [map_measureReal_apply hf measurableSet_Iic,
      map_measureReal_apply hf measurableSet_Iio]
    exact hω x hx) ε hε
  refine h5.mono fun n hn t => ?_
  have h6 := hn t
  rwa [map_measureReal_apply hf measurableSet_Iic, map_measureReal_apply hf measurableSet_Iic] at h6

end Sampling

end CovarianceLoss.DistributionLimit
