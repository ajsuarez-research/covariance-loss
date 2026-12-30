import CovarianceLoss.Intervention.GaussianKernel
import CovarianceLoss.Intervention.GridSharpness















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath
open scoped ENNReal Topology RealInnerProductSpace



structure DensityValued {a : ℝ} (R : HarmonicRule ℝ a) (ha : 0 < a) : Prop where
  

  continuation : ∀ (n : ℕ) (x : Fin n → ℝ), ∀ᵐ ω ∂(continuation (R.future n) x),
    let Q := (R.occupation (joinedPath x ω) : Measure ℝ)
    Q ≪ volume ∧
      Tendsto (fun k => tvDist (R.future n k (withStart x k ω)) Q / 2) atTop (𝓝 0)
  

  sampling : ∀ (P : Measure ℝ) [IsProbabilityMeasure P], P ≪ volume →
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => tvDist (R.opinion n (samplePrefix n ω)) P / 2) atTop (𝓝 0)

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ} {a γ c C : ℝ}

 
theorem PowerLaw.densityValued (hp : PowerLaw J γ c C) (ha : 0 < a) (hQ : volume ≪ Q₀)
    (hQ' : Q₀ ≪ volume) (hJ : Monotone J) (hc : 0 < c) (hγ : 0 < γ) (hγ' : γ < 1) :
    DensityValued ((dyadicGrid hQ hJ).rule ha) ha where
  continuation n x := by
    filter_upwards [refining_grid_terminal_density ha hQ hQ' hJ (hp.summable_cellWidth hc hγ' ha)
      n x] with ω hω
    simp only [hω.1]
    exact ⟨hω.2.2.1, hω.2.2.2⟩
  sampling P _ hP := refining_grid_tv_consistency ha hQ hJ
    (tendsto_exponent (hp.tendsto_cellWidth hγ)) (hp.summable_cellWidth hc hγ' ha) P hP

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : ℝ → H} {B L : ℝ}




theorem refining_grid_powerLaw (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) (hp : PowerLaw J γ c C) (hc : 0 < c) (hγ : 1 / 2 < γ) (hγ' : γ < 1)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) :
    DensityValued ((dyadicGrid hQ hJ).rule ha) ha ∧
      ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
        Calibrated ((dyadicGrid hQ hJ).rule ha) P Φ :=
  ⟨hp.densityValued ha hQ hQ' hJ hc (by linarith) hγ', fun P _ =>
    (refining_grid_calibration ha hQ hJ hB hL (hp.tendsto_sum_cellWidth hγ) P).2.2.2⟩

 
theorem refining_grid_three_quarters (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) :
    let R := (dyadicGrid hQ (monotone_powerSchedule (γ := 3 / 4) (by norm_num))).rule ha
    DensityValued R ha ∧ ∀ (P : Measure ℝ) [IsProbabilityMeasure P], Calibrated R P Φ :=
  refining_grid_powerLaw ha hQ hQ' _ (powerLaw_powerSchedule (by norm_num)) one_pos (by norm_num)
    (by norm_num) hB hL





theorem refining_grid_powerLaw_of_smooth_ratio (ha : 0 < a) (hQ : volume ≪ Q₀)
    (hQ' : Q₀ ≪ volume) (hJ : Monotone J) (hp : PowerLaw J γ c C) (hc : 0 < c) (hγ : 1 / 4 < γ)
    (hγ' : γ < 1) (hB : ∀ y, ‖Φ y‖ ≤ B) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y)))
    (hM : Integrable (unitEnvelope (deriv ψ)) P) :
    DensityValued ((dyadicGrid hQ hJ).rule ha) ha ∧
      Calibrated ((dyadicGrid hQ hJ).rule ha) P Φ := by
  have hγ0 : 0 < γ := by linarith
  exact ⟨hp.densityValued ha hQ hQ' hJ hc hγ0 hγ',
    (refining_grid_calibration_of_smooth_ratio ha hQ hJ hB hL (hp.tendsto_cellWidth hγ0)
      (hp.tendsto_sum_cellWidth_sq hγ) hψ hP hM).2.2.2⟩

 
theorem refining_grid_one_third (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y)))
    (hM : Integrable (unitEnvelope (deriv ψ)) P) :
    let R := (dyadicGrid hQ (monotone_powerSchedule (γ := 1 / 3) (by norm_num))).rule ha
    DensityValued R ha ∧ Calibrated R P Φ :=
  refining_grid_powerLaw_of_smooth_ratio ha hQ hQ' _ (powerLaw_powerSchedule (by norm_num)) one_pos
    (by norm_num) (by norm_num) hB hL hψ hP hM

end Hilbert




theorem refining_grid_gaussianKernel (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i) / √n) atTop (𝓝 0)) {σ : ℝ}
    (hσ : σ ≠ 0) (P : Measure ℝ) [IsProbabilityMeasure P] :
    Calibrated ((dyadicGrid hQ hJ).rule ha) P (gaussianFeature σ) ∧
      ((∀ x, P ≠ Measure.dirac x) → ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ∫ y, gaussianFeature σ y ∂P ∈
          ((dyadicGrid hQ hJ).rule ha).credibleBall (gaussianFeature σ) α n (samplePrefix n ω)})
            atTop (𝓝 (ENNReal.ofReal (1 - α)))) := by
  have h := (refining_grid_calibration ha hQ hJ (fun y => (norm_gaussianFeature σ y).le)
    (norm_gaussianFeature_sub_le σ) hs P).2.2.2
  exact ⟨h, fun hP => h.ball (featureCovariance_gaussianFeature_ne_zero hσ hP)⟩

end CovarianceLoss.Intervention
