import CovarianceLoss.CellStreams.ContinuationAlmostSure
import CovarianceLoss.PersistentCoverage.AlmostSureRadius
import CovarianceLoss.PersistentCoverage.WithinCellCoverage

















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Interior
  CovarianceLoss.PersistentCoverage CovarianceLoss.ContinuationLimit
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {J : Type v}
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {a c : ℝ} {R : HarmonicRule E a}
  {cell : E → J} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {P : Measure E}
  [IsProbabilityMeasure P] {Φ : E → H} {B : ℝ}

section Transfer

variable (h : SmoothsWithinCells R cell c) (hcell : Measurable cell) (ha : 0 < a)
  (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
  {N N' : ProbabilityMeasure H} [IsGaussian (N : Measure H)] [IsGaussian (N' : Measure H)]
  (hN0 : ∫ z, z ∂(N : Measure H) = 0) (hN0' : ∫ z, z ∂(N' : Measure H) = 0)
  (hN : featureCovariance (N : Measure H) id =
    betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ)
  (hN' : featureCovariance (N' : Measure H) id =
    betweenCovariance cell P Φ + (c ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ)
  (hW : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n =>
    wassersteinTwo (R.scaledFeatureLaw Φ n (samplePrefix n x) : Measure H) (N : Measure H)) atTop
      (𝓝 0))
  (hZ : TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
    √(n : ℝ) • (∫ z, Φ z ∂R.opinion n (samplePrefix n ω) - ∫ z, Φ z ∂P)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => P) (N' : Measure H))
  {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)

omit [IsProbabilityMeasure P] [StandardBorelSpace E] [Nonempty E] [MeasurableSpace J]
  [MeasurableSingletonClass J] in
include hN0 hN0' hN hN' in
 
theorem limit_laws_eq_iff (hc : 1 / 2 < c) (hc1 : c ≤ 1) :
    (N : Measure H) = N' ↔ c = 1 ∨ withinCovariance cell P Φ = 0 := by
  rcases hc1.eq_or_lt with h1 | h1
  · refine iff_of_true (eq_of_covariance_diag hN0 hN0' fun u => ?_) (Or.inl h1)
    rw [covarianceBilin_of_smoothed hN, covarianceBilin_of_smoothed hN', h1]
    norm_num
  · rw [smoothed_law_eq_iff hN0 hN0' (retention_gap_pos hc h1).ne hN hN', or_iff_right h1.ne]

omit [StandardBorelSpace E] [Nonempty E] in
include hcell hP hΦ hB hN0 hN hW hα in


theorem ae_tendsto_radius_within (hc0 : 0 < c) (hC : featureCovariance P Φ ≠ 0) :
    0 < normQuantile (N : Measure H) α ∧
      ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
        √n * R.credibleRadius Φ α n (samplePrefix n x)) atTop
          (𝓝 (normQuantile (N : Measure H) α)) :=
  ae_tendsto_credibleRadius R hN0
    (smoothed_law_ne_dirac hcell hP hΦ hB hC (pow_pos hc0 2) hN) hΦ hα hW

include hcell hP hΦ hB hN0 hN0' hN hN' hW hZ hα in



theorem ball_coverage_closed (hc : 1 / 2 < c) (hc1 : c ≤ 1) (hC : featureCovariance P Φ ≠ 0) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ∫ y, Φ y ∂P ∈ R.credibleBall Φ α n (samplePrefix n ω)}) atTop
        (𝓝 (normCDF (N' : Measure H) (normQuantile (N : Measure H) α))) ∧
      0 < normCDF (N' : Measure H) (normQuantile (N : Measure H) α) ∧
      normCDF (N' : Measure H) (normQuantile (N : Measure H) α) ≤ 1 - α ∧
      (normCDF (N' : Measure H) (normQuantile (N : Measure H) α) = 1 - α ↔
        c = 1 ∨ withinCovariance cell P Φ = 0) := by
  have hc0 : 0 < c := one_half_pos.trans hc
  have hd := smoothed_law_ne_dirac hcell hP hΦ hB hC (pow_pos hc0 2) hN
  obtain ⟨-, h2, h3, h4, h5⟩ := credibleBall_undercoverage R hN0 hd hN0' (fun u => by
      rw [covarianceBilin_of_smoothed hN, covarianceBilin_of_smoothed hN']
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (retention_gap_nonneg hc hc1)
        (inner_withinCovariance_nonneg u))) hΦ hα hW hZ
  exact ⟨h2, h3, h4, h5.trans (limit_laws_eq_iff hN0 hN0' hN hN' hc hc1)⟩

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
include ha hΦ hB hN0 hN0' hN hN' hW hZ hα in



theorem interval_coverage_closed (hc : 1 / 2 < c) (hc1 : c ≤ 1) {l : H}
    (hl : 0 < ⟪betweenCovariance cell P Φ l, l⟫ + ⟪withinCovariance cell P Φ l, l⟫) :
    ∃ r : ℝ, r = limitCoverage α
        ((⟪betweenCovariance cell P Φ l, l⟫ + c ^ 2 * ⟪withinCovariance cell P Φ l, l⟫) /
          (⟪betweenCovariance cell P Φ l, l⟫ +
            c ^ 2 * ⟪withinCovariance cell P Φ l, l⟫ / (2 * c - 1))) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ⟪l, ∫ y, Φ y ∂P⟫ ∈
          equalTailed (R.terminalLaw (fun y => ⟪l, Φ y⟫) n (samplePrefix n ω)) α}) atTop (𝓝 r) ∧
      0 < r ∧ r ≤ 1 - α ∧ (r = 1 - α ↔ c = 1 ∨ ⟪withinCovariance cell P Φ l, l⟫ = 0) := by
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
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (retention_gap_nonneg hc hc1) hw)
  obtain ⟨h1, h2, h3, h4⟩ := equalTailed_undercoverage R ha hN0 hN0' hΦ hB hα hW hZ hg hgv
  rw [e1, e2, div_mul_eq_mul_div] at h1 h2 h3 h4
  refine ⟨_, rfl, h1, h2, h3, h4.trans ?_⟩
  rw [add_right_inj, ← div_mul_eq_mul_div, ← sub_eq_zero, ← sub_mul, mul_eq_zero, ← neg_eq_zero,
    neg_sub, retention_gap hc]
  have h5 : 2 * c - 1 ≠ 0 := by linarith
  have h6 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0.ne'
  refine or_congr_left' fun _ => ?_
  rw [div_eq_zero_iff, or_iff_left h5, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero h6),
    sub_eq_zero, eq_comm]

end Transfer











theorem within_cell_limits (h : SmoothsWithinCells R cell c) (hcell : Measurable cell) (hc0 : 0 < c)
    (hc1 : c ≤ 1) (ha : 0 < a) (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∃ N : ProbabilityMeasure H, (IsGaussian (N : Measure H) ∧ ∫ z, z ∂(N : Measure H) = 0 ∧
        featureCovariance (N : Measure H) id =
          betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ) ∧
      (∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => wassersteinTwo
        (R.scaledFeatureLaw Φ n (samplePrefix n x) : Measure H) (N : Measure H)) atTop (𝓝 0)) ∧
      (featureCovariance P Φ ≠ 0 → ∀ α ∈ Set.Ioo (0 : ℝ) 1, 0 < normQuantile (N : Measure H) α ∧
        ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n : ℕ =>
          √n * R.credibleRadius Φ α n (samplePrefix n x)) atTop
            (𝓝 (normQuantile (N : Measure H) α))) ∧
      (1 / 2 < c → ∃ N' : ProbabilityMeasure H,
        (IsGaussian (N' : Measure H) ∧ ∫ z, z ∂(N' : Measure H) = 0 ∧
          featureCovariance (N' : Measure H) id =
            betweenCovariance cell P Φ + (c ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ) ∧
        TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
          √(n : ℝ) • (∫ z, Φ z ∂R.opinion n (samplePrefix n ω) - ∫ z, Φ z ∂P)) atTop id
            (fun _ => Measure.infinitePi fun _ : ℕ => P) (N' : Measure H) ∧
        (featureCovariance P Φ ≠ 0 → ∀ α ∈ Set.Ioo (0 : ℝ) 1,
          Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
              {ω | ∫ y, Φ y ∂P ∈ R.credibleBall Φ α n (samplePrefix n ω)}) atTop
              (𝓝 (normCDF (N' : Measure H) (normQuantile (N : Measure H) α))) ∧
            0 < normCDF (N' : Measure H) (normQuantile (N : Measure H) α) ∧
            normCDF (N' : Measure H) (normQuantile (N : Measure H) α) ≤ 1 - α ∧
            (normCDF (N' : Measure H) (normQuantile (N : Measure H) α) = 1 - α ↔
              c = 1 ∨ withinCovariance cell P Φ = 0)) ∧
        ∀ l : H, 0 < ⟪betweenCovariance cell P Φ l, l⟫ + ⟪withinCovariance cell P Φ l, l⟫ →
          ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ r : ℝ, r = limitCoverage α
              ((⟪betweenCovariance cell P Φ l, l⟫ + c ^ 2 * ⟪withinCovariance cell P Φ l, l⟫) /
                (⟪betweenCovariance cell P Φ l, l⟫ +
                  c ^ 2 * ⟪withinCovariance cell P Φ l, l⟫ / (2 * c - 1))) ∧
            Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P).real
              {ω | ⟪l, ∫ y, Φ y ∂P⟫ ∈
                equalTailed (R.terminalLaw (fun y => ⟪l, Φ y⟫) n (samplePrefix n ω)) α}) atTop
              (𝓝 r) ∧
            0 < r ∧ r ≤ 1 - α ∧ (r = 1 - α ↔ c = 1 ∨ ⟪withinCovariance cell P Φ l, l⟫ = 0)) := by
  classical
  obtain ⟨N, h1, h2, h3, h4⟩ := exists_continuation_limit_ae hcell hP h hc0 hc1 ha hΦ hB
  refine ⟨N, ⟨h1, h2, h3⟩, h4, fun hC α hα =>
    ae_tendsto_radius_within hcell hP hΦ hB h2 h3 h4 hα hc0 hC, fun hc => ?_⟩
  obtain ⟨N', h1', h2', h3', h4'⟩ := exists_sampling_limit_of_streams h hcell hc hc1 ha hP hΦ hB
  exact ⟨N', ⟨h1', h2', h3'⟩, h4', fun hC α hα =>
    ball_coverage_closed hcell hP hΦ hB h2 h2' h3 h3' h4 h4' hα hc hc1 hC, fun l hl α hα =>
    interval_coverage_closed ha hΦ hB h2 h2' h3 h3' h4 h4' hα hc hc1 hl⟩

end CovarianceLoss.CellStreams
