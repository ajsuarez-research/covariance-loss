import CovarianceLoss.GaussianInterval.PrefixMartingale
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution











namespace CovarianceLoss.BergerCorollary

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

section Markov

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup H]

 
theorem measureReal_norm_ge_le {X : Ω → H} (hX : MemLp X 2 μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ‖X ω‖} ≤ (∫ ω, ‖X ω‖ ^ 2 ∂μ) / ε ^ 2 := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω => ‖X ω‖ ^ 2)
    (.of_forall fun ω => sq_nonneg _) (hX.integrable_norm_pow two_ne_zero) (ε ^ 2)
  have h2 : {ω | ε ^ 2 ≤ ‖X ω‖ ^ 2} = {ω | ε ≤ ‖X ω‖} := by
    ext ω
    exact pow_le_pow_iff_left₀ hε.le (norm_nonneg _) two_ne_zero
  rw [h2] at h1
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h1

 
theorem measureReal_norm_ge_le_integral_norm {X : Ω → H} (hX : Integrable X μ) {ε : ℝ}
    (hε : 0 < ε) : μ.real {ω | ε ≤ ‖X ω‖} ≤ (∫ ω, ‖X ω‖ ∂μ) / ε := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω => ‖X ω‖)
    (.of_forall fun ω => norm_nonneg _) hX.norm ε
  rw [le_div_iff₀ hε, mul_comm]
  exact h1

end Markov

variable {Ω Ω' E : Type*} {m₀ : MeasurableSpace Ω} {m₁ : MeasurableSpace Ω'} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {P : Measure Ω'} [IsProbabilityMeasure P] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem abs_le_of_dist_le {f : E → ℝ} {C : ℝ} (hC : ∀ x y, dist (f x) (f y) ≤ C) (x : E) :
    |f x| ≤ |f 0| + C := by
  have h := hC x 0
  rw [Real.dist_eq] at h
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

omit [SecondCountableTopology E] in
theorem integrable_comp_of_lipschitz {f : E → ℝ} {C : ℝ} {L : ℝ≥0}
    (hC : ∀ x y, dist (f x) (f y) ≤ C) (hL : LipschitzWith L f) {X : Ω → E}
    (hX : AEMeasurable X μ) : Integrable (fun ω => f (X ω)) μ :=
  Integrable.of_bound (hL.continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable
    (|f 0| + C) (ae_of_all _ fun ω => abs_le_of_dist_le hC (X ω))



theorem abs_integral_sub_integral_le {f : E → ℝ} {C : ℝ} {L : ℝ≥0}
    (hC : ∀ x y, dist (f x) (f y) ≤ C) (hL : LipschitzWith L f) {X Y : Ω → E}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) {ε : ℝ} (hε : 0 ≤ ε) :
    |∫ ω, f (X ω) ∂μ - ∫ ω, f (Y ω) ∂μ| ≤ L * ε + C * μ.real {ω | ε ≤ ‖X ω - Y ω‖} := by
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC 0 0)
  have hs : NullMeasurableSet {ω | ε ≤ ‖X ω - Y ω‖} μ :=
    nullMeasurableSet_le aemeasurable_const (hX.sub hY).norm
  have h4 : Integrable (fun ω => L * ε + {ω | ε ≤ ‖X ω - Y ω‖}.indicator (fun _ => C) ω) μ :=
    (integrable_const _).add ((integrable_const C).indicator₀ hs)
  rw [← integral_sub (integrable_comp_of_lipschitz hC hL hX)
    (integrable_comp_of_lipschitz hC hL hY), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h4 (ae_of_all _ fun ω => ?_)).trans (le_of_eq ?_)
  · rw [← dist_eq_norm]
    by_cases hω : ε ≤ ‖X ω - Y ω‖
    · rw [Set.indicator_of_mem (by exact hω)]
      have := mul_nonneg L.coe_nonneg hε
      linarith [hC (X ω) (Y ω)]
    · rw [Set.indicator_of_notMem (by exact hω), add_zero]
      refine (hL.dist_le_mul _ _).trans ?_
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (not_le.1 hω).le L.coe_nonneg
  · rw [integral_add (integrable_const _) ((integrable_const C).indicator₀ hs),
      integral_indicator₀ hs, integral_const, setIntegral_const]
    simp only [probReal_univ, smul_eq_mul]
    ring




theorem tendstoInDistribution_of_forall_approx {X : ℕ → Ω → E} {Z : Ω' → E}
    (hX : ∀ n, AEMeasurable (X n) μ) (hZ : AEMeasurable Z P)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (Y : ℕ → Ω → E) (Z' : Ω' → E),
      TendstoInDistribution Y atTop Z' (fun _ => μ) P ∧
        (∀ᶠ n in atTop, μ.real {ω | ε ≤ ‖X n ω - Y n ω‖} ≤ ε) ∧
          P.real {ω | ε ≤ ‖Z' ω - Z ω‖} ≤ ε) :
    TendstoInDistribution X atTop Z (fun _ => μ) P := by
  refine ⟨hX, hZ, ?_⟩
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  simp only [Measure.coe_toProbabilityMeasure]
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC 0 0)
  have hm (n : ℕ) : ∫ x, f x ∂μ.map (X n) = ∫ ω, f (X n ω) ∂μ :=
    integral_map (hX n) hL.continuous.aestronglyMeasurable
  simp only [hm, integral_map hZ hL.continuous.aestronglyMeasurable]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hK : 0 < 3 * (L + C + 1) := by positivity
  set ε := δ / (3 * (L + C + 1)) with hεdef
  have hε : 0 < ε := div_pos hδ hK
  have hε3 : L * ε + C * ε < δ / 3 := by
    have h1 : 3 * (L + C + 1) * ε = δ := mul_div_cancel₀ δ hK.ne'
    nlinarith
  obtain ⟨Y, Z', hYZ, hXY, hZZ⟩ := h ε hε
  have hY := ((tendsto_iff_forall_lipschitz_integral_tendsto.1
    hYZ.tendsto) f ⟨C, hC⟩ ⟨L, hL⟩)
  simp only [Measure.coe_toProbabilityMeasure] at hY
  have hm' (n : ℕ) : ∫ x, f x ∂μ.map (Y n) = ∫ ω, f (Y n ω) ∂μ :=
    integral_map (hYZ.forall_aemeasurable n) hL.continuous.aestronglyMeasurable
  simp only [hm', integral_map hYZ.aemeasurable_limit hL.continuous.aestronglyMeasurable] at hY
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hXY.and
    (hY.eventually (Metric.ball_mem_nhds _ (show 0 < δ / 3 by positivity))))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ n hn
  have h3 : dist (∫ ω, f (X n ω) ∂μ) (∫ ω, f (Y n ω) ∂μ) ≤ L * ε + C * ε := by
    rw [Real.dist_eq]
    refine (abs_integral_sub_integral_le hC hL (hX n) (hYZ.forall_aemeasurable n) hε.le).trans ?_
    linarith [mul_le_mul_of_nonneg_left h1 hC0]
  have h4 : dist (∫ ω, f (Z' ω) ∂P) (∫ ω, f (Z ω) ∂P) ≤ L * ε + C * ε := by
    rw [Real.dist_eq]
    refine (abs_integral_sub_integral_le hC hL hYZ.aemeasurable_limit hZ hε.le).trans ?_
    linarith [mul_le_mul_of_nonneg_left hZZ hC0]
  calc dist (∫ ω, f (X n ω) ∂μ) (∫ ω, f (Z ω) ∂P)
      ≤ dist (∫ ω, f (X n ω) ∂μ) (∫ ω, f (Y n ω) ∂μ) +
          dist (∫ ω, f (Y n ω) ∂μ) (∫ ω, f (Z' ω) ∂P) +
          dist (∫ ω, f (Z' ω) ∂P) (∫ ω, f (Z ω) ∂P) := dist_triangle4 _ _ _ _
    _ < δ := by linarith

end CovarianceLoss.BergerCorollary
