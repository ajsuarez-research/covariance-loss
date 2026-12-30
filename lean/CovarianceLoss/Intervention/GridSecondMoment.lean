import CovarianceLoss.Intervention.RefiningGrid
import CovarianceLoss.TraceClass.StrongLaw



















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.TraceClass.Operator
open scoped NNReal Topology

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ} {a B L : ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : ℝ → H}

 
theorem ae_dist_le_cellWidth (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J) (i : ℕ)
    (x : Fin i → ℝ) (y : ℝ) :
    ∀ᵐ z ∂((dyadicGrid hQ hJ).rule ha).smoothing i (x, y), dist z y ≤ cellWidth J i := by
  have h : ∀ᵐ z ∂((dyadicGrid hQ hJ).rule ha).smoothing i (x, y),
      dyadicIndex (J i) z = dyadicIndex (J i) y := ae_cellKernel ((dyadicGrid hQ hJ).charges i) y
  filter_upwards [h] with z hz
  rw [Real.dist_eq]
  exact abs_sub_le_cellWidth hQ hJ i y z hz.symm

 
theorem norm_secondMoment_bounds (hB : ∀ y, ‖Φ y‖ ≤ B) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|)
    (x y : ℝ) : ‖tensor (Φ x) (Φ x)‖ ≤ B ^ 2 ∧
      ‖tensor (Φ x) (Φ x) - tensor (Φ y) (Φ y)‖ ≤ 2 * B * L * |x - y| := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  constructor
  · rw [norm_tensor, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  · refine (TraceClass.norm_tensor_sub_tensor_le _ _).trans ?_
    rw [mul_assoc (2 * B)]
    exact mul_le_mul (by linarith [hB x, hB y]) (hL y x) (norm_nonneg _) (by positivity)

omit [InnerProductSpace ℝ H] in
 
theorem lipschitzWith_of_abs (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) :
    LipschitzWith ⟨L, lipschitz_nonneg hL⟩ Φ :=
  LipschitzWith.of_dist_le_mul fun y z => by
    rw [dist_eq_norm, Real.dist_eq]
    exact hL z y

variable [CompleteSpace H]



theorem grid_secondMoment_centering_le (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) (n : ℕ) (ω : ℕ → ℝ) :
    ‖∫ y, tensor (Φ y) (Φ y) ∂(((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)) -
        (n : ℝ)⁻¹ • ∑ i ∈ range n, tensor (Φ (ω i)) (Φ (ω i))‖ ≤
      (2 * a * B ^ 2 + 2 * B * L * ∑ i ∈ range n, cellWidth J i) / (a + n) :=
  TraceClass.norm_secondMoment_centering_le_of_lipschitz _ ha.le
    (lipschitzWith_of_abs hL).continuous.stronglyMeasurable hB (lipschitzWith_of_abs hL)
    (ae_dist_le_cellWidth ha hQ hJ) (by positivity) ω





theorem grid_ae_tendsto_covariance (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hw : Tendsto (cellWidth J) atTop (𝓝 0)) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n =>
      ‖TraceClass.covariance (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)) Φ -
        TraceClass.covariance P Φ‖) atTop (𝓝 0) := by
  filter_upwards [TraceClass.ae_tendsto_covariance_opinion_of_lipschitz (P := P)
    ((dyadicGrid hQ hJ).rule ha) ha.le (lipschitzWith_of_abs hL).continuous.stronglyMeasurable hB
    (lipschitzWith_of_abs hL) (ae_dist_le_cellWidth ha hQ hJ) hw.cesaro] with ω hω
  exact tendsto_iff_norm_sub_tendsto_zero.1 hω

end CovarianceLoss.Intervention
