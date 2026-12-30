import CovarianceLoss.ContinuationLimit.WithinCellSampling
import CovarianceLoss.PersistentCoverage.OrderedLimits














namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.ContinuationLimit CovarianceLoss.Interior
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

variable {E : Type u} [MeasurableSpace E] {J : Type v} [Fintype J] {cell : E → J} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {P : Measure E} [IsProbabilityMeasure P]
  {Φ : E → H} {B c : ℝ}

section Covariance

omit [SecondCountableTopology H] in
theorem covarianceBilin_eq_inner (N : Measure H) (u v : H) :
    covarianceBilin N u v = ⟪featureCovariance N id u, v⟫ := by
  rw [featureCovariance, Measure.map_id, continuousLinearMapOfBilin_apply]

 
theorem retention_gap (hc : 1 / 2 < c) :
    c ^ 2 / (2 * c - 1) - c ^ 2 = 2 * c ^ 2 * (1 - c) / (2 * c - 1) := by
  have h0 : 2 * c - 1 ≠ 0 := by linarith
  rw [eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0]
  ring

theorem retention_gap_nonneg (hc : 1 / 2 < c) (hc1 : c ≤ 1) :
    c ^ 2 ≤ c ^ 2 / (2 * c - 1) := by
  have h1 : 0 ≤ 2 * c ^ 2 * (1 - c) / (2 * c - 1) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hc1)) (by linarith)
  linarith [retention_gap hc]

theorem retention_gap_pos (hc : 1 / 2 < c) (hc1 : c < 1) : c ^ 2 < c ^ 2 / (2 * c - 1) := by
  have h1 : 0 < 2 * c ^ 2 * (1 - c) / (2 * c - 1) :=
    div_pos (mul_pos (by positivity) (sub_pos.2 hc1)) (by linarith)
  linarith [retention_gap hc]

omit [SecondCountableTopology H] [IsProbabilityMeasure P] in
theorem inner_withinCovariance_nonneg (l : H) : 0 ≤ ⟪withinCovariance cell P Φ l, l⟫ :=
  (isPositive_withinCovariance cell P Φ).inner_nonneg_left l

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [IsProbabilityMeasure P] in
theorem inner_betweenCovariance_nonneg (l : H) : 0 ≤ ⟪betweenCovariance cell P Φ l, l⟫ :=
  (isPositive_betweenCovariance cell P Φ).inner_nonneg_left l

variable {N N' : ProbabilityMeasure H}

omit [SecondCountableTopology H] [IsProbabilityMeasure P] in
theorem covarianceBilin_of_smoothed {t : ℝ} (hN : featureCovariance (N : Measure H) id =
      betweenCovariance cell P Φ + t • withinCovariance cell P Φ) (l : H) :
    covarianceBilin (N : Measure H) l l =
      ⟪betweenCovariance cell P Φ l, l⟫ + t * ⟪withinCovariance cell P Φ l, l⟫ := by
  rw [covarianceBilin_eq_inner, hN, _root_.add_apply, inner_add_left, _root_.smul_apply,
    real_inner_smul_left]

omit [IsProbabilityMeasure P] in
 
theorem smoothed_law_eq_iff [IsGaussian (N : Measure H)] [IsGaussian (N' : Measure H)]
    (hN0 : ∫ z, z ∂(N : Measure H) = 0) (hN0' : ∫ z, z ∂(N' : Measure H) = 0) {s t : ℝ}
    (hst : s ≠ t) (hN : featureCovariance (N : Measure H) id =
      betweenCovariance cell P Φ + s • withinCovariance cell P Φ)
    (hN' : featureCovariance (N' : Measure H) id =
      betweenCovariance cell P Φ + t • withinCovariance cell P Φ) :
    (N : Measure H) = N' ↔ withinCovariance cell P Φ = 0 := by
  constructor
  · intro h
    rw [h, hN', add_right_inj, ← sub_eq_zero, ← sub_smul] at hN
    exact (smul_eq_zero.1 hN).resolve_left (sub_ne_zero.2 hst.symm)
  · intro h
    refine eq_of_covariance_diag hN0 hN0' fun u => ?_
    rw [covarianceBilin_of_smoothed hN, covarianceBilin_of_smoothed hN', h]
    simp



theorem smoothed_law_ne_dirac [MeasurableSpace J] [MeasurableSingletonClass J]
    (hcell : Measurable cell) (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (h0 : featureCovariance P Φ ≠ 0) {t : ℝ} (ht : 0 < t)
    (hN : featureCovariance (N : Measure H) id =
      betweenCovariance cell P Φ + t • withinCovariance cell P Φ) :
    (N : Measure H) ≠ Measure.dirac 0 := by
  intro hd
  refine h0 ?_
  have h1 (u : H) : ⟪featureCovariance P Φ u, u⟫ = 0 := by
    have h2 := covarianceBilin_of_smoothed hN u
    have h3 : covarianceBilin (N : Measure H) u u = 0 := by
      have h4 : MemLp id 2 (Measure.dirac (0 : H)) := IsGaussian.memLp_two_id
      rw [hd, covarianceBilin_self h4, variance_dirac]
    rw [h3] at h2
    have h5 := inner_betweenCovariance_nonneg (cell := cell) (P := P) (Φ := Φ) u
    have h6 := inner_withinCovariance_nonneg (cell := cell) (P := P) (Φ := Φ) u
    have h7 : ⟪withinCovariance cell P Φ u, u⟫ = 0 := by
      by_contra h8
      have h9 := mul_pos ht (lt_of_le_of_ne h6 (Ne.symm h8))
      linarith
    rw [featureCovariance_eq_between_add_within hcell hP hΦ hB, _root_.add_apply, inner_add_left,
      h7]
    rw [h7, mul_zero] at h2
    linarith
  exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
    (featureCovariance_positive P Φ).isSelfAdjoint).inner_map_self_eq_zero.1 h1 |>
      fun h => ContinuousLinearMap.coe_injective h)

end Covariance

section Coverage

variable [StandardBorelSpace E] [Nonempty E] [MeasurableSpace J] [MeasurableSingletonClass J]
  {a : ℝ} {R : HarmonicRule E a} (h : SmoothsWithinCells R cell c) (hcell : Measurable cell)
  (hc : 1 / 2 < c) (hc1 : c < 1) (ha : 0 < a) (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0)
  (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) {N N' : ProbabilityMeasure H}
  [IsGaussian (N : Measure H)] [IsGaussian (N' : Measure H)]
  (hN0 : ∫ z, z ∂(N : Measure H) = 0) (hN0' : ∫ z, z ∂(N' : Measure H) = 0)
  (hN : featureCovariance (N : Measure H) id =
    betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ)
  (hN' : featureCovariance (N' : Measure H) id =
    betweenCovariance cell P Φ + (c ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ)
  (hZ : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
    √(n : ℝ) • (∫ z, Φ z ∂R.opinion n (samplePrefix n ω) - ∫ z, Φ z ∂P)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => P) (N' : Measure H))
  {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
include h hcell hc hc1 ha hP hΦ hB hN0 hN0' hN hN' hZ hα





theorem within_cell_ball_coverage (hC : featureCovariance P Φ ≠ 0) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => √n * R.credibleRadius Φ α n (samplePrefix n ω)) atTop
        (fun _ => normQuantile (N : Measure H) α) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ∫ y, Φ y ∂P ∈ R.credibleBall Φ α n (samplePrefix n ω)}) atTop
        (𝓝 (normCDF (N' : Measure H) (normQuantile (N : Measure H) α))) ∧
      0 < normCDF (N' : Measure H) (normQuantile (N : Measure H) α) ∧
      normCDF (N' : Measure H) (normQuantile (N : Measure H) α) ≤ 1 - α ∧
      (normCDF (N' : Measure H) (normQuantile (N : Measure H) α) < 1 - α ↔
        withinCovariance cell P Φ ≠ 0) := by
  have hc0 : 0 < c := one_half_pos.trans hc
  have hd := smoothed_law_ne_dirac hcell hP hΦ hB hC (pow_pos hc0 2) hN
  obtain ⟨h1, h2, h3, h4, h5⟩ := credibleBall_undercoverage R hN0 hd hN0' (fun u => by
      rw [covarianceBilin_of_smoothed hN, covarianceBilin_of_smoothed hN']
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (retention_gap_nonneg hc hc1.le)
        (inner_withinCovariance_nonneg u))) hΦ hα
    (h.ae_tendsto_wassersteinTwo hcell hc0 hc1.le ha hP hΦ hB hN0 hN) hZ
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [lt_iff_le_and_ne, and_iff_right h4, Ne, h5,
    smoothed_law_eq_iff hN0 hN0' (retention_gap_pos hc hc1).ne hN hN']






theorem within_cell_interval_coverage {l : H}
    (hl : 0 < ⟪betweenCovariance cell P Φ l, l⟫ + ⟪withinCovariance cell P Φ l, l⟫) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ⟪l, ∫ y, Φ y ∂P⟫ ∈
          equalTailed (R.terminalLaw (fun y => ⟪l, Φ y⟫) n (samplePrefix n ω)) α}) atTop
        (𝓝 (limitCoverage α
          ((⟪betweenCovariance cell P Φ l, l⟫ + c ^ 2 * ⟪withinCovariance cell P Φ l, l⟫) /
            (⟪betweenCovariance cell P Φ l, l⟫ +
              c ^ 2 * ⟪withinCovariance cell P Φ l, l⟫ / (2 * c - 1))))) ∧
      0 < limitCoverage α
          ((⟪betweenCovariance cell P Φ l, l⟫ + c ^ 2 * ⟪withinCovariance cell P Φ l, l⟫) /
            (⟪betweenCovariance cell P Φ l, l⟫ +
              c ^ 2 * ⟪withinCovariance cell P Φ l, l⟫ / (2 * c - 1))) ∧
      limitCoverage α
          ((⟪betweenCovariance cell P Φ l, l⟫ + c ^ 2 * ⟪withinCovariance cell P Φ l, l⟫) /
            (⟪betweenCovariance cell P Φ l, l⟫ +
              c ^ 2 * ⟪withinCovariance cell P Φ l, l⟫ / (2 * c - 1))) ≤ 1 - α ∧
      (limitCoverage α
          ((⟪betweenCovariance cell P Φ l, l⟫ + c ^ 2 * ⟪withinCovariance cell P Φ l, l⟫) /
            (⟪betweenCovariance cell P Φ l, l⟫ +
              c ^ 2 * ⟪withinCovariance cell P Φ l, l⟫ / (2 * c - 1))) < 1 - α ↔
        0 < ⟪withinCovariance cell P Φ l, l⟫) := by
  have hc0 : 0 < c := one_half_pos.trans hc
  have hb := inner_betweenCovariance_nonneg (cell := cell) (P := P) (Φ := Φ) l
  have hw := inner_withinCovariance_nonneg (cell := cell) (P := P) (Φ := Φ) l
  have e1 := covarianceBilin_of_smoothed hN l
  have e2 := covarianceBilin_of_smoothed hN' l
  set sb := ⟪betweenCovariance cell P Φ l, l⟫ with hsb
  set sw := ⟪withinCovariance cell P Φ l, l⟫ with hsw
  have hg : 0 < covarianceBilin (N : Measure H) l l := by
    rw [e1]
    rcases hw.eq_or_lt with h0 | h0
    · rw [← h0] at hl ⊢
      linarith
    · have := mul_pos (pow_pos hc0 2) h0
      linarith
  have hgv : covarianceBilin (N : Measure H) l l ≤ covarianceBilin (N' : Measure H) l l := by
    rw [e1, e2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (retention_gap_nonneg hc hc1.le) hw)
  obtain ⟨h1, h2, h3, h4⟩ := equalTailed_undercoverage R ha hN0 hN0' hΦ hB hα
    (h.ae_tendsto_wassersteinTwo hcell hc0 hc1.le ha hP hΦ hB hN0 hN) hZ hg hgv
  rw [e1, e2, div_mul_eq_mul_div] at h1 h2 h3 h4
  refine ⟨h1, h2, h3, ?_⟩
  rw [lt_iff_le_and_ne, and_iff_right h3, Ne, h4, add_right_inj, ← div_mul_eq_mul_div]
  constructor
  · intro h5
    refine lt_of_le_of_ne hw fun h6 => h5 ?_
    rw [← h6, mul_zero, mul_zero]
  · intro h5 h6
    exact (retention_gap_pos hc hc1).ne (mul_right_cancel₀ h5.ne' h6)

end Coverage

section Proposition

variable [StandardBorelSpace E] [Nonempty E] [MeasurableSpace J] [MeasurableSingletonClass J]
  {a : ℝ}














theorem within_cell_covariance_wedge (ha : 0 < a) (q₀ : ProbabilityMeasure E)
    (hcell : Measurable cell) (h0 : ∀ j, (q₀ : Measure E) (cell ⁻¹' {j}) ≠ 0)
    (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) (hc : 1 / 2 < c) (hc1 : c < 1) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∃ N N' : ProbabilityMeasure H,
      (IsGaussian (N : Measure H) ∧ ∫ z, z ∂(N : Measure H) = 0 ∧
        featureCovariance (N : Measure H) id =
          betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ) ∧
      (IsGaussian (N' : Measure H) ∧ ∫ z, z ∂(N' : Measure H) = 0 ∧
        featureCovariance (N' : Measure H) id =
          betweenCovariance cell P Φ + (c ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ) ∧
      ((featureCovariance (N' : Measure H) id - featureCovariance P Φ).IsPositive ∧
        (featureCovariance P Φ - featureCovariance (N : Measure H) id).IsPositive) ∧
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √(n : ℝ) •
        (∫ z, Φ z ∂(withinCellRule ha q₀ hcell (one_half_pos.trans hc).le hc1.le).opinion n
          (samplePrefix n ω) - ∫ z, Φ z ∂P)) atTop id
          (fun _ => Measure.infinitePi fun _ : ℕ => P) (N' : Measure H) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => wassersteinTwo
        ((withinCellRule ha q₀ hcell (one_half_pos.trans hc).le hc1.le).scaledFeatureLaw Φ n
          (samplePrefix n ω) : Measure H) (N : Measure H)) atTop (𝓝 0)) ∧
      (featureCovariance P Φ ≠ 0 → ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => √n *
            (withinCellRule ha q₀ hcell (one_half_pos.trans hc).le hc1.le).credibleRadius Φ α n
              (samplePrefix n ω)) atTop (fun _ => normQuantile (N : Measure H) α) ∧
          Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, Φ y ∂P ∈
            (withinCellRule ha q₀ hcell (one_half_pos.trans hc).le hc1.le).credibleBall Φ α n
              (samplePrefix n ω)}) atTop
            (𝓝 (normCDF (N' : Measure H) (normQuantile (N : Measure H) α))) ∧
          0 < normCDF (N' : Measure H) (normQuantile (N : Measure H) α) ∧
          normCDF (N' : Measure H) (normQuantile (N : Measure H) α) ≤ 1 - α ∧
          (normCDF (N' : Measure H) (normQuantile (N : Measure H) α) < 1 - α ↔
            withinCovariance cell P Φ ≠ 0)) ∧
      (∀ l : H, 0 < ⟪betweenCovariance cell P Φ l, l⟫ + ⟪withinCovariance cell P Φ l, l⟫ →
        ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ r : ℝ,
          r = limitCoverage α
            ((⟪betweenCovariance cell P Φ l, l⟫ + c ^ 2 * ⟪withinCovariance cell P Φ l, l⟫) /
              (⟪betweenCovariance cell P Φ l, l⟫ +
                c ^ 2 * ⟪withinCovariance cell P Φ l, l⟫ / (2 * c - 1))) ∧
          Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real {ω | ⟪l, ∫ y, Φ y ∂P⟫ ∈
            equalTailed ((withinCellRule ha q₀ hcell (one_half_pos.trans hc).le hc1.le).terminalLaw
              (fun y => ⟪l, Φ y⟫) n (samplePrefix n ω)) α}) atTop (𝓝 r) ∧
          0 < r ∧ r ≤ 1 - α ∧ (r < 1 - α ↔ 0 < ⟪withinCovariance cell P Φ l, l⟫)) := by
  have hc0 : 0 < c := one_half_pos.trans hc
  have hR := smoothsWithinCells_withinCellRule ha q₀ hcell hc0.le hc1.le h0
  obtain ⟨N, h1, h2, h3, h4⟩ := withinCellRule_conditional_limit hcell hc0 hc1.le hP hΦ hB ha q₀ h0
  obtain ⟨N', h1', h2', h3', h4'⟩ := withinCellRule_sampling_limit hcell hc hc1.le hP hΦ hB ha q₀ h0
  refine ⟨N, N', ⟨h1, h2, h3⟩, ⟨h1', h2', h3'⟩, ?_, h4', h4, fun hC α hα => ?_, fun l hl α hα => ?_⟩
  · rw [h3, h3']
    exact (covariance_order hcell hP hΦ hB hc hc1.le).2.2
  · exact within_cell_ball_coverage hR hcell hc hc1 ha hP hΦ hB h2 h2' h3 h3' h4' hα hC
  · exact ⟨_, rfl, within_cell_interval_coverage hR hcell hc hc1 ha hP hΦ hB h2 h2' h3 h3' h4' hα hl⟩

end Proposition

end CovarianceLoss.PersistentCoverage
