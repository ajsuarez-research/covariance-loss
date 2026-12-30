import CovarianceLoss.GaussianInterval.ExitEvents
import CovarianceLoss.GaussianInterval.ExitMoment
import CovarianceLoss.GaussianInterval.SingleLevelCoverage
import CovarianceLoss.GaussianInterval.SingleLevelExample










namespace CovarianceLoss.GaussianInterval.SingleLevel

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

variable {α₀ a : ℝ} {Ω : Type*} [MeasurableSpace Ω] {W : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem barrier_pos (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1) : 0 < barrier α₀ :=
  (gaussianReal_Icc_normalQuantile hα₀).2

theorem stdCDF_barrier (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1) : stdCDF (barrier α₀) = 1 - α₀ / 2 :=
  stdCDF_normalQuantile (by linarith [hα₀.2]) (by linarith [hα₀.1])

 
noncomputable def exit (α₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  exitTime (barrier α₀) fun t => B t ω

 
noncomputable def stopped (α₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  B (stopTime (barrier α₀) fun t => B t ω) ω



theorem law_stopped (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1) (hB : IsBrownianReal B W) :
    (∀ᵐ x ∂(W.map (stopped α₀ B)), |x| ≤ barrier α₀) ∧
    (W.map (stopped α₀ B)).real {-barrier α₀} = W.real {ω | exit α₀ B ω ≤ 1} / 2 ∧
    (W.map (stopped α₀ B)).real {barrier α₀} = W.real {ω | exit α₀ B ω ≤ 1} / 2 ∧
    (W.map (stopped α₀ B)).restrict (Ioo (-barrier α₀) (barrier α₀)) =
      (volume.restrict (Ioo (-barrier α₀) (barrier α₀))).withDensity
        (fun x => ENNReal.ofReal (exitDensity (barrier α₀) x)) ∧
    Continuous (exitDensity (barrier α₀)) ∧
    ∀ x ∈ Ioo (-barrier α₀) (barrier α₀), 0 < exitDensity (barrier α₀) x := by
  have hz := barrier_pos hα₀
  have hν : IsExitLaw (barrier α₀) (W.map (stopped α₀ B)) := isExitLaw_stopLaw hB hz
  obtain ⟨h1, h2⟩ := hν.real_singleton hz
  have h3 : W.real {ω | exit α₀ B ω ≤ 1} = 1 - interiorMass (barrier α₀) :=
    real_exitTime_le_one hB hz
  exact ⟨hν.abs_le, by rw [h2, h3, atomMass], by rw [h1, h3, atomMass], hν.restrict_eq hz,
    continuous_exitDensity hz, fun x hx => exitDensity_pos hx⟩



theorem prob_one_lt_exit (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1) (hB : IsBrownianReal B W) :
    W.real {ω | 1 < exit α₀ B ω} = 1 - 2 * α₀ +
      4 * ∑' j : ℕ, (-1) ^ j * (1 - stdCDF ((2 * (j + 1 : ℕ) + 1) * barrier α₀)) ∧
    0 < ∑' j : ℕ, (-1 : ℝ) ^ j * (1 - stdCDF ((2 * (j + 1 : ℕ) + 1) * barrier α₀)) ∧
    ∑' j : ℕ, (-1 : ℝ) ^ j * (1 - stdCDF ((2 * (j + 1 : ℕ) + 1) * barrier α₀)) ≤
      1 - stdCDF (3 * barrier α₀) := by
  have hz := barrier_pos hα₀
  have h1 : W.real {ω | 1 < exit α₀ B ω} = interiorMass (barrier α₀) := real_one_lt_exitTime hB hz
  have h2 := interiorMass_eq hz
  rw [stdCDF_barrier hα₀] at h2
  refine ⟨?_, (hitCorrection_mem_Ioc hz).1, (hitCorrection_mem_Ioc hz).2⟩
  rw [h1, h2, hitCorrection]
  ring

 
theorem prob_exit_lt (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1) (hB : IsBrownianReal B W) :
    W.real {ω | 1 < exit α₀ B ω} < 1 - α₀ ∧ α₀ / 2 < W.real {ω | exit α₀ B ω ≤ 1} / 2 := by
  have hz := barrier_pos hα₀
  have h1 : W.real {ω | 1 < exit α₀ B ω} = interiorMass (barrier α₀) := real_one_lt_exitTime hB hz
  have h2 : W.real {ω | exit α₀ B ω ≤ 1} = 1 - interiorMass (barrier α₀) :=
    real_exitTime_le_one hB hz
  have h3 := (interiorMass_mem_Ioo hz).2
  rw [stdCDF_barrier hα₀] at h3
  rw [h1, h2]
  constructor <;> linarith

 
theorem prob_exit_and_abs_le (hB : IsBrownianReal B W) {r : ℝ} (hr : r ∈ Ioo 0 (barrier α₀)) :
    W.real {ω | 1 < exit α₀ B ω ∧ |B 1 ω| ≤ r} = ∫ x in -r..r, exitDensity (barrier α₀) x ∧
      ∫ x in -r..r, exitDensity (barrier α₀) x < 2 * stdCDF r - 1 := by
  refine ⟨real_one_lt_exitTime_and_abs_le hB hr.1.le hr.2, ?_⟩
  have h := (integral_exitDensity_mem_Ioo (z := barrier α₀) (s := -r) (t := r)
    (by linarith [hr.2]) (by linarith [hr.1]) hr.2.le).2
  rw [stdCDF_neg] at h
  linarith




theorem halfWidth_stopped (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1) (hB : IsBrownianReal B W) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    lawQuantile (W.map (stopped α₀ B)) ((1 - u) / 2) = -lawHalfWidth (W.map (stopped α₀ B)) u ∧
    lawQuantile (W.map (stopped α₀ B)) ((1 + u) / 2) = lawHalfWidth (W.map (stopped α₀ B)) u ∧
    (W.real {ω | 1 < exit α₀ B ω} ≤ u → lawHalfWidth (W.map (stopped α₀ B)) u = barrier α₀) ∧
    (u < W.real {ω | 1 < exit α₀ B ω} →
      lawHalfWidth (W.map (stopped α₀ B)) u ∈ Ioo 0 (barrier α₀) ∧
      ∫ x in -lawHalfWidth (W.map (stopped α₀ B)) u..lawHalfWidth (W.map (stopped α₀ B)) u,
        exitDensity (barrier α₀) x = u ∧
      normalQuantile ((1 + u) / 2) < lawHalfWidth (W.map (stopped α₀ B)) u) := by
  have hz := barrier_pos hα₀
  have hν : IsExitLaw (barrier α₀) (W.map (stopped α₀ B)) := isExitLaw_stopLaw hB hz
  have h1 : W.real {ω | 1 < exit α₀ B ω} = interiorMass (barrier α₀) := real_one_lt_exitTime hB hz
  rw [h1]
  rcases le_or_gt (interiorMass (barrier α₀)) u with h | h
  · obtain ⟨h2, h3⟩ := hν.lawQuantile_of_le hz hu h
    have h4 : lawHalfWidth (W.map (stopped α₀ B)) u = barrier α₀ := by
      rw [lawHalfWidth, h2, h3]
      ring
    rw [h4]
    exact ⟨h2, h3, fun _ => rfl, fun h5 => absurd h (not_le.2 h5)⟩
  · obtain ⟨r, hr, h2, h3, h4, h5⟩ := hν.exists_lawQuantile_of_lt hz hu.1 h
    have h6 : lawHalfWidth (W.map (stopped α₀ B)) u = r := by
      rw [lawHalfWidth, h2, h3]
      ring
    rw [h6]
    refine ⟨h2, h3, fun h7 => absurd h (not_lt.2 h7), fun _ => ⟨hr, h4, ?_⟩⟩
    have h7 : (1 + u) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [← strictMono_stdCDF.lt_iff_lt, stdCDF_normalQuantile h7.1 h7.2]
    linarith




theorem coverage_every_level (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) (hB : IsBrownianReal B W)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (∀ h : ℝ, Tendsto (fun n =>
      coverageProb volume halfSign ((rule α₀ ha).terminalLaw halfSign) n h α) atTop
        (𝓝 (ENNReal.ofReal
          (2 * stdCDF (lawHalfWidth (W.map (stopped α₀ B)) (1 - α)) - 1)))) ∧
    (W.real {ω | 1 < exit α₀ B ω} ≤ 1 - α →
      2 * stdCDF (lawHalfWidth (W.map (stopped α₀ B)) (1 - α)) - 1 = 1 - α₀) ∧
    (1 - α < 1 - α₀ →
      1 - α < 2 * stdCDF (lawHalfWidth (W.map (stopped α₀ B)) (1 - α)) - 1) := by
  have hz := barrier_pos hα₀
  have hν : IsExitLaw (barrier α₀) (W.map (stopped α₀ B)) := isExitLaw_stopLaw hB hz
  have := hν.isProbabilityMeasure
  have hu : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  obtain ⟨h1, h2, h3, h4⟩ := halfWidth_stopped hα₀ hB hu
  have h0 := lawHalfWidth_nonneg (W.map (stopped α₀ B)) hu
  have h5 : (1 - (1 - α)) / 2 = α / 2 := by ring
  have h6 : (1 + (1 - α)) / 2 = 1 - α / 2 := by ring
  rw [h5] at h1
  rw [h6] at h2 h4
  have h7 : W.real {ω | 1 < exit α₀ B ω} ≤ 1 - α →
      2 * stdCDF (lawHalfWidth (W.map (stopped α₀ B)) (1 - α)) - 1 = 1 - α₀ := fun h => by
    rw [h3 h, stdCDF_barrier hα₀]
    ring
  refine ⟨fun h => ?_, h7, fun h => ?_⟩
  · have h8 := HarmonicRule.tendsto_coverageProb_urnExitRule_level (P := volume) volume ha
      measurable_halfSign halfSign_sq integral_halfSign hz hν hα h
    rw [h1, h2] at h8
    have h9 := gaussianReal_real_Icc_centered 0 (v := 1) one_ne_zero h0
    rw [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, div_one] at h9
    rw [← h9, ofReal_measureReal]
    exact h8
  · rcases le_or_gt (W.real {ω | 1 < exit α₀ B ω}) (1 - α) with h8 | h8
    · rw [h7 h8]
      exact h
    · have h9 := (h4 h8).2.2
      rw [← strictMono_stdCDF.lt_iff_lt, stdCDF_normalQuantile (by linarith [hα.2])
        (by linarith [hα.1])] at h9
      linarith



theorem endpoints_every_level (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) (hB : IsBrownianReal B W)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (h : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt volume (score volume halfSign) n h)
      {x | η ≤ |lawQuantile (centredErrorLaw ((rule α₀ ha).terminalLaw halfSign) n x) (α / 2) +
        lawHalfWidth (W.map (stopped α₀ B)) (1 - α)|}) atTop (𝓝 0) ∧
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt volume (score volume halfSign) n h)
      {x | η ≤ |lawQuantile (centredErrorLaw ((rule α₀ ha).terminalLaw halfSign) n x) (1 - α / 2) -
        lawHalfWidth (W.map (stopped α₀ B)) (1 - α)|}) atTop (𝓝 0) := by
  have hz := barrier_pos hα₀
  have hν : IsExitLaw (barrier α₀) (W.map (stopped α₀ B)) := isExitLaw_stopLaw hB hz
  have hu : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  obtain ⟨h1, h2, -, -⟩ := halfWidth_stopped hα₀ hB hu
  rw [show (1 - (1 - α)) / 2 = α / 2 by ring] at h1
  rw [show (1 + (1 - α)) / 2 = 1 - α / 2 by ring] at h2
  have h3 := HarmonicRule.tendsto_localTilt_lawQuantile_urnExitRule (P := volume) volume ha
    measurable_halfSign halfSign_sq integral_halfSign hz hν h (p := α / 2)
    ⟨by linarith [hα.1], by linarith [hα.2]⟩ hη
  have h4 := HarmonicRule.tendsto_localTilt_lawQuantile_urnExitRule (P := volume) volume ha
    measurable_halfSign halfSign_sq integral_halfSign hz hν h (p := 1 - α / 2)
    ⟨by linarith [hα.2], by linarith [hα.1]⟩ hη
  rw [h1] at h3
  rw [h2] at h4
  simp only [sub_neg_eq_add] at h3
  exact ⟨h3, h4⟩

end CovarianceLoss.GaussianInterval.SingleLevel
