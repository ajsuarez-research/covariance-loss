import CovarianceLoss.GaussianInterval.LawQuantile
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Order.Monotone








namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section Convergence

variable {ι : Type*} {l : Filter ι} {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}

theorem eventually_lt_lawQuantile (h : Tendsto νs l (𝓝 ν)) {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx : x < lawQuantile (ν : Measure ℝ) p) :
    ∀ᶠ i in l, x < lawQuantile (νs i : Measure ℝ) p := by
  have h1 : (ν : Measure ℝ).real (Iic x) < p := by
    by_contra hc
    exact absurd ((lawQuantile_le_iff _ hp0 hp1).mpr (not_lt.mp hc)) (not_le.mpr hx)
  have h2 : (ν : Measure ℝ) (Iic x) < ENNReal.ofReal p := by
    rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr h1
  have h3 := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h
    (isClosed_Iic (a := x))).trans_lt h2
  filter_upwards [eventually_lt_of_limsup_lt h3] with i hi
  by_contra hc
  have h4 := (lawQuantile_le_iff (νs i : Measure ℝ) hp0 hp1).mp (not_lt.mp hc)
  rw [← ofReal_measureReal] at hi
  exact absurd ((ENNReal.ofReal_lt_ofReal_iff hp0).mp hi) (not_lt.mpr h4)

theorem eventually_lawQuantile_le (h : Tendsto νs l (𝓝 ν)) {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx : p < (ν : Measure ℝ).real (Iio x)) :
    ∀ᶠ i in l, lawQuantile (νs i : Measure ℝ) p ≤ x := by
  have h2 : ENNReal.ofReal p < (ν : Measure ℝ) (Iio x) := by
    rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_lt_ofReal_iff (hp0.trans hx)).mpr hx
  have h3 := h2.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
    (isOpen_Iio (a := x)))
  filter_upwards [eventually_lt_of_lt_liminf h3] with i hi
  rw [lawQuantile_le_iff _ hp0 hp1]
  rw [← ofReal_measureReal] at hi
  exact (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.ofReal_ne_top |>.mp hi |>.le |>
    (ENNReal.toReal_ofReal hp0.le).symm.le.trans).trans (measureReal_mono Iio_subset_Iic_self)



theorem tendsto_lawQuantile_of_continuousAt (h : Tendsto νs l (𝓝 ν)) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hc : ContinuousAt (lawQuantile (ν : Measure ℝ)) p) :
    Tendsto (fun i => lawQuantile (νs i : Measure ℝ) p) l
      (𝓝 (lawQuantile (ν : Measure ℝ) p)) := by
  refine tendsto_order.2 ⟨fun x hx => eventually_lt_lawQuantile h hp.1 hp.2 hx, fun x hx => ?_⟩
  obtain ⟨y, hy1, hy2⟩ := exists_between hx
  have hev : ∀ᶠ q in 𝓝[>] p, lawQuantile (ν : Measure ℝ) q < y :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hy1
  have hev1 : ∀ᶠ q in 𝓝[>] p, q < 1 := nhdsWithin_le_nhds (Iio_mem_nhds hp.2)
  obtain ⟨q, ⟨hq, hq1⟩, hpq⟩ := ((hev.and hev1).and self_mem_nhdsWithin).exists
  have hpq' : p < q := hpq
  have h1 : p < (ν : Measure ℝ).real (Iio y) :=
    hpq'.trans_le (((lawQuantile_le_iff _ (hp.1.trans hpq') hq1).mp le_rfl).trans
      (measureReal_mono (Iic_subset_Iio.mpr hq)))
  exact (eventually_lawQuantile_le h hp.1 hp.2 h1).mono fun i hi => hi.trans_lt hy2

end Convergence

 
theorem ae_continuousAt_lawQuantile (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) 1)), ContinuousAt (lawQuantile ν) p := by
  have hmono : MonotoneOn (lawQuantile ν) (Ioo (0 : ℝ) 1) := fun a ha b hb hab =>
    lawQuantile_mono ν ha.1 hab hb.2
  have hc := hmono.countable_not_continuousWithinAt
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hc.ae_notMem volume] with p hp hp01
  by_contra hn
  exact hp ⟨hp01, fun hw => hn (hw.continuousAt (Ioo_mem_nhds hp01.1 hp01.2))⟩

 
theorem ae_tendsto_lawQuantile {ι : Type*} {l : Filter ι} {νs : ι → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (h : Tendsto νs l (𝓝 ν)) :
    ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun i => lawQuantile (νs i : Measure ℝ) p) l
        (𝓝 (lawQuantile (ν : Measure ℝ) p)) := by
  filter_upwards [ae_continuousAt_lawQuantile (ν : Measure ℝ), ae_restrict_mem measurableSet_Ioo]
    with p hc hp
  exact tendsto_lawQuantile_of_continuousAt h hp hc



theorem tendsto_lintegral_sq_of_fourth_moment {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {d : ℕ → α → ℝ} (hd : ∀ n, Measurable (d n))
    (h0 : ∀ᵐ x ∂μ, Tendsto (fun n => d n x) atTop (𝓝 0)) {C : ℝ≥0}
    (hC : ∀ n, ∫⁻ x, ENNReal.ofReal (d n x ^ 4) ∂μ ≤ C) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (d n x ^ 2) ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ0, hδε⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ≥0∞) + δ ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | hne
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨ε.toNNReal / 2, half_pos (ENNReal.toNNReal_pos hε.ne' hne), ?_⟩
      rw [← ENNReal.coe_add, add_halves, ENNReal.coe_toNNReal hne]
  set M : ℝ := (C + 1) / δ with hM
  have hM0 : 0 < M := by positivity
  have hpt : ∀ n x, ENNReal.ofReal (d n x ^ 2) ≤
      ENNReal.ofReal (min (d n x ^ 2) M) + ENNReal.ofReal M⁻¹ * ENNReal.ofReal (d n x ^ 4) := by
    intro n x
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (d n x ^ 2) M with h | h
    · rw [min_eq_left h]
      have : 0 ≤ M⁻¹ * d n x ^ 4 := by positivity
      linarith
    · have h4 : d n x ^ 4 = d n x ^ 2 * d n x ^ 2 := by ring
      have h5 : d n x ^ 2 ≤ M⁻¹ * d n x ^ 4 := by
        rw [h4, ← mul_assoc]
        have : 1 ≤ M⁻¹ * d n x ^ 2 := by
          rw [inv_mul_eq_div, one_le_div hM0]
          exact h
        nlinarith [sq_nonneg (d n x)]
      have h6 : 0 ≤ min (d n x ^ 2) M := le_min (sq_nonneg _) hM0.le
      linarith
  have hmin : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (min (d n x ^ 2) M) ∂μ) atTop (𝓝 0) := by
    have hlim := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun n x => ENNReal.ofReal (min (d n x ^ 2) M)) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal M)
      (fun n => (((hd n).pow_const 2).min measurable_const).ennreal_ofReal)
      (fun n => Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (min_le_right _ _))
      (by simp [ENNReal.mul_eq_top]) ?_
    · simpa using hlim
    · filter_upwards [h0] with x hx
      have h1 : Tendsto (fun n => min (d n x ^ 2) M) atTop (𝓝 (min ((0 : ℝ) ^ 2) M)) :=
        (hx.pow 2).min tendsto_const_nhds
      have h2 := ENNReal.tendsto_ofReal h1
      rwa [show min ((0 : ℝ) ^ 2) M = 0 by simp [hM0.le], ENNReal.ofReal_zero] at h2
  have hsmall := (ENNReal.tendsto_nhds_zero.mp hmin) δ (by exact_mod_cast hδ0)
  filter_upwards [hsmall] with n hn
  have hm1 : Measurable fun x => ENNReal.ofReal (min (d n x ^ 2) M) :=
    (((hd n).pow_const 2).min measurable_const).ennreal_ofReal
  have hm2 : Measurable fun x => ENNReal.ofReal (d n x ^ 4) := ((hd n).pow_const 4).ennreal_ofReal
  have hbig : ENNReal.ofReal M⁻¹ * ∫⁻ x, ENNReal.ofReal (d n x ^ 4) ∂μ ≤ δ := by
    refine (mul_le_mul_right (hC n) (ENNReal.ofReal M⁻¹)).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hδ0' : (0 : ℝ) < δ := hδ0
    rw [hM, inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [C.coe_nonneg]
  calc ∫⁻ x, ENNReal.ofReal (d n x ^ 2) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (min (d n x ^ 2) M) +
          ENNReal.ofReal M⁻¹ * ENNReal.ofReal (d n x ^ 4)) ∂μ := lintegral_mono (hpt n)
    _ = ∫⁻ x, ENNReal.ofReal (min (d n x ^ 2) M) ∂μ +
          ENNReal.ofReal M⁻¹ * ∫⁻ x, ENNReal.ofReal (d n x ^ 4) ∂μ := by
        rw [lintegral_add_left hm1, lintegral_const_mul _ hm2]
    _ ≤ δ + δ := add_le_add hn hbig
    _ ≤ ε := hδε

end CovarianceLoss.GaussianInterval
