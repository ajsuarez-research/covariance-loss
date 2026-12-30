import CovarianceLoss.MeasureValuedUrn.Variance















namespace CovarianceLoss.MeasureValuedUrn

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

section Real

 
theorem exists_weighted_power_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, ((n : ℝ) + 1) ^ 4 * Real.exp (p / 2 * ((n : ℝ) + 1)) *
      (1 - p * (1 - Real.exp (-1))) ^ n ≤ C := by
  have he : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt two_pos (by
      have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
      linarith)
  have he0 := Real.exp_pos (-1)
  set q := 1 - p * (1 - Real.exp (-1)) with hq
  have hq0 : 0 < q := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (p / 2) * q := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ mul_pos (Real.exp_pos _) hq0
  have hr1 : r < 1 := by
    have h1 : q ≤ Real.exp (-(p * (1 - Real.exp (-1)))) := by
      have := Real.add_one_le_exp (-(p * (1 - Real.exp (-1))))
      linarith
    calc r ≤ Real.exp (p / 2) * Real.exp (-(p * (1 - Real.exp (-1)))) :=
          hr ▸ mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (p / 2 - p * (1 - Real.exp (-1))) := by rw [← Real.exp_add]; ring_nf
      _ < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
      _ = 1 := Real.exp_zero
  have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 4 * r ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (by rwa [abs_of_pos hr0])).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨C, hC⟩ := h2.bddAbove_range
  have hC' (n : ℕ) : ((n + 1 : ℕ) : ℝ) ^ 4 * r ^ (n + 1) ≤ C := hC ⟨n, rfl⟩
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) ^ 4 * r ^ (0 + 1)).trans (hC' 0)
  refine ⟨C / q, div_nonneg hC0 hq0.le, fun n => ?_⟩
  rw [le_div_iff₀ hq0]
  refine le_trans (le_of_eq ?_) (hC' n)
  have h3 : Real.exp (p / 2 * ((n : ℝ) + 1)) = Real.exp (p / 2) ^ (n + 1) := by
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  rw [hr, h3, mul_pow]
  push_cast
  ring

 
theorem fourth_power_ratio_le {p u s t : ℝ} (hp : 0 < p) (hu : 0 < u) (hs : 0 ≤ s) (ht : s ≤ t) :
    (u / (t + 1)) ^ 4 ≤ (2 / p) ^ 4 + u ^ 4 * Real.exp (p / 2 * u) * Real.exp (-s) := by
  have ht0 : 0 < t + 1 := by linarith
  have h0 : 0 ≤ u / (t + 1) := (div_pos hu ht0).le
  have h1 : 0 ≤ u ^ 4 * Real.exp (p / 2 * u) * Real.exp (-s) := by positivity
  rcases le_total (p / 2 * u) (s + 1) with h2 | h2
  · have h3 : u / (t + 1) ≤ 2 / p := by
      rw [div_le_div_iff₀ ht0 hp]
      nlinarith
    exact (pow_le_pow_left₀ h0 h3 4).trans (le_add_of_nonneg_right h1)
  · have h3 : u / (t + 1) ≤ u := div_le_self hu.le (by linarith)
    have h4 : 1 ≤ Real.exp (p / 2 * u) * Real.exp (-s) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have h5 : u ^ 4 ≤ u ^ 4 * Real.exp (p / 2 * u) * Real.exp (-s) := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by positivity) h4
    exact ((pow_le_pow_left₀ h0 h3 4).trans h5).trans (le_add_of_nonneg_left (by positivity))

end Real

section Mass

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace E] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → E} {θ : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]
  {R : Kernel E E}

 
noncomputable def reinforced (R : Kernel E E) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range n, (R (X i ω)).real Set.univ

theorem reinforced_nonneg (R : Kernel E E) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    0 ≤ reinforced R X n ω := sum_nonneg fun _ _ => measureReal_nonneg

theorem urnMass_eq_add_reinforced (θ : ℝ) (R : Kernel E E) (n : ℕ) (ω : Ω) :
    urnMass θ R (firstObservations X n ω) = θ + reinforced R X n ω :=
  urnMass_firstObservations n ω

theorem measurable_reinforced (R : Kernel E E) (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (reinforced R X n) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (measurable_kernel_real R MeasurableSet.univ).comp (hX i)

theorem exp_neg_reinforced_mem (n : ℕ) (ω : Ω) : |Real.exp (-reinforced R X n ω)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (reinforced_nonneg R X n ω))



theorem IsMeasureValuedUrn.integral_exp_neg_reinforced (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (n : ℕ) : ∫ ω, Real.exp (-reinforced R X n ω) ∂μ =
      (1 - activeMass ν R * (1 - Real.exp (-1))) ^ n := by
  have hrE := measurable_kernel_real R MeasurableSet.univ
  induction n with
  | zero => simp [reinforced]
  | succ n ih =>
    have hm := measurable_reinforced R hX n
    have hem : Measurable fun ω => Real.exp (-reinforced R X n ω) := hm.neg.exp
    have i1 : Integrable (fun ω => Real.exp (-reinforced R X n ω)) μ :=
      integrable_of_abs_le hem (exp_neg_reinforced_mem n)
    have hb (ω : Ω) : |Real.exp (-reinforced R X n ω) * (R (X n ω)).real Set.univ| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (exp_neg_reinforced_mem n ω) (abs_kernel_real_le hc _ _) (abs_nonneg _)
        zero_le_one).trans (one_mul (1 : ℝ)).le
    have i2 : Integrable (fun ω => Real.exp (-reinforced R X n ω) * (R (X n ω)).real Set.univ) μ :=
      integrable_of_abs_le (hem.mul (hrE.comp (hX n))) hb
    have h1 (ω : Ω) : Real.exp (-reinforced R X (n + 1) ω) = Real.exp (-reinforced R X n ω) -
        (1 - Real.exp (-1)) * (Real.exp (-reinforced R X n ω) * (R (X n ω)).real Set.univ) := by
      have h2 : reinforced R X (n + 1) ω = reinforced R X n ω + (R (X n ω)).real Set.univ :=
        sum_range_succ _ _
      rw [h2, neg_add, Real.exp_add]
      rcases hc.mass_eq (X n ω) with h3 | h3
      · rw [h3, neg_zero, Real.exp_zero]
        ring
      · rw [h3]
        ring
    have h2 : ∫ ω, Real.exp (-reinforced R X n ω) * (R (X n ω)).real Set.univ ∂μ =
        activeMass ν R * ∫ ω, Real.exp (-reinforced R X n ω) ∂μ := by
      have h3 := h.condExp_draw hc.isFiniteMeasure hθ hX n
        (G := fun z => Real.exp (-(∑ i, (R (z.1 i)).real Set.univ)) * (R z.2).real Set.univ)
        (((Finset.measurable_fun_sum _ fun i _ =>
          hrE.comp ((measurable_pi_apply i).comp measurable_fst)).neg.exp).mul
            (hrE.comp measurable_snd)) (B := 1) fun z => by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          refine (mul_le_mul (Real.exp_le_one_iff.2 (neg_nonpos.2 (sum_nonneg fun _ _ =>
            measureReal_nonneg))) (abs_kernel_real_le hc _ _) (abs_nonneg _)
              zero_le_one).trans (one_mul (1 : ℝ)).le
      have h4 (ω : Ω) : ∑ i, (R (firstObservations X n ω i)).real Set.univ =
          reinforced R X n ω :=
        Fin.sum_univ_eq_sum_range (fun i => (R (X i ω)).real Set.univ) n
      simp only [h4, integral_const_mul] at h3
      rw [← integral_condExp ((observedFiltration X hX).le n), integral_congr_ae h3,
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [h.ae_integral_mass hc hθ hX hex] with ω hω
      rw [hω n, mul_comm]
    simp only [h1]
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul, h2, ih, pow_succ]
    ring

 
theorem IsMeasureValuedUrn.exists_fourth_moment_clock_le (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hp : 0 < activeMass ν R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∫ ω, clock θ R X n ω ^ 4 ∂μ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_weighted_power_le hp (activeMass_le_one ν R)
  refine ⟨(2 / activeMass ν R) ^ 4 + C, by positivity, fun n => ?_⟩
  have hem : Measurable fun ω => Real.exp (-reinforced R X n ω) :=
    (measurable_reinforced R hX n).neg.exp
  have i1 : Integrable (fun ω => Real.exp (-reinforced R X n ω)) μ :=
    integrable_of_abs_le hem (exp_neg_reinforced_mem n)
  have h1 (ω : Ω) : clock θ R X n ω ^ 4 ≤ (2 / activeMass ν R) ^ 4 + ((n : ℝ) + 1) ^ 4 *
      Real.exp (activeMass ν R / 2 * ((n : ℝ) + 1)) * Real.exp (-reinforced R X n ω) := by
    rw [clock, urnMass_eq_add_reinforced]
    exact fourth_power_ratio_le hp (by positivity) (reinforced_nonneg R X n ω) (by linarith)
  have i2 : Integrable (fun ω => ((n : ℝ) + 1) ^ 4 *
      Real.exp (activeMass ν R / 2 * ((n : ℝ) + 1)) * Real.exp (-reinforced R X n ω)) μ :=
    i1.const_mul _
  have i3 : Integrable (fun ω => (2 / activeMass ν R) ^ 4 + ((n : ℝ) + 1) ^ 4 *
      Real.exp (activeMass ν R / 2 * ((n : ℝ) + 1)) * Real.exp (-reinforced R X n ω)) μ :=
    (integrable_const _).add i2
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => pow_nonneg (clock_pos hθ n ω).le 4)
    i3 (ae_of_all _ h1)).trans ?_
  rw [integral_add (integrable_const _) i2, integral_const, probReal_univ, one_smul,
    integral_const_mul, h.integral_exp_neg_reinforced hc hθ hX hex n]
  exact add_le_add_right (hC n) _

 
theorem IsMeasureValuedUrn.ae_tendsto_clock (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hp : 0 < activeMass ν R) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => clock θ R X n ω) atTop (𝓝 (activeMass ν R)⁻¹) := by
  have hrE := measurable_kernel_real R MeasurableSet.univ
  have hlast (k : ℕ) : Measurable[observedFiltration X hX (k + 1)] (X k) :=
    (measurable_pi_apply (Fin.last k)).comp (comap_measurable (firstObservations X (k + 1)))
  have hY (k : ℕ) : StronglyMeasurable[observedFiltration X hX (k + 1)]
      fun ω => (R (X k ω)).real Set.univ := (hrE.comp (hlast k)).stronglyMeasurable
  have h2 (k : ℕ) : MemLp (fun ω => (R (X k ω)).real Set.univ) 2 μ :=
    MemLp.of_bound (hrE.comp (hX k)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => abs_kernel_real_le hc _ _)
  have hs : Summable fun k : ℕ => (∫ ω, (R (X k ω)).real Set.univ ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => div_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (sq_nonneg _)) (fun k => ?_) FixedKernel.summable_one_div_succ_sq
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h3 : ∫ ω, (R (X k ω)).real Set.univ ^ 2 ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (integrable_const _)
        (ae_of_all _ fun ω => pow_le_one₀ measureReal_nonneg (hc.mass_le_one _))
    rwa [integral_const, probReal_univ, one_smul] at h3
  have hV : ∀ᵐ ω ∂μ, Tendsto (fun k => (μ[fun ω => (R (X k ω)).real Set.univ |
      observedFiltration X hX k]) ω) atTop (𝓝 (activeMass ν R)) := by
    filter_upwards [h.ae_integral_mass hc hθ hX hex, ae_all_iff.2 fun k =>
      h.condExp_next hc.isFiniteMeasure hθ hX k hrE (abs_kernel_real_le hc _)] with ω h3 h4
    refine tendsto_const_nhds.congr fun k => ?_
    rw [h4 k, h3 k]
  filter_upwards [GeneralGains.ae_tendsto_tail_and_average_succ hY h2 hs hV] with ω hω
  have h3 : Tendsto (fun n : ℕ => (θ + 1) / ((n : ℝ) + 1) +
      (n : ℝ) / ((n : ℝ) + 1) * ((n : ℝ)⁻¹ * reinforced R X n ω)) atTop
        (𝓝 (0 + 1 * activeMass ν R)) := by
    refine Tendsto.add ?_ ((tendsto_natCast_div_add_atTop (1 : ℝ)).mul hω.2.2)
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  rw [zero_add, one_mul] at h3
  refine (h3.inv₀ hp.ne').congr fun n => ?_
  have h4 : (n : ℝ) / ((n : ℝ) + 1) * ((n : ℝ)⁻¹ * reinforced R X n ω) =
      reinforced R X n ω / ((n : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [reinforced]
    · have h5 : (n : ℝ) ≠ 0 := by positivity
      field_simp
  rw [h4, ← add_div, inv_div, clock, urnMass_eq_add_reinforced]
  congr 1
  ring

end Mass

end CovarianceLoss.MeasureValuedUrn
