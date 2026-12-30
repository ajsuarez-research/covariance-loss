import CovarianceLoss.GaussianInterval.SkorokhodPath
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.DominatedConvergence










namespace CovarianceLoss.GaussianInterval

open MeasureTheory Set Filter unitInterval

open scoped ENNReal NNReal Topology BoundedContinuousFunction

section Approximation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem aemeasurable_gridPath {M : Ω → SkorokhodSpace}
    (hMt : ∀ t, AEMeasurable (fun ω => M ω t) μ) (k : ℕ) :
    AEMeasurable (fun ω => gridPath k (M ω)) μ :=
  (continuous_stepPath (isCadlag_blockIndex k) (blockIndex_le k)).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.2 fun _ => hMt _)



theorem abs_integral_sub_gridPath_le [IsProbabilityMeasure μ] {M : Ω → SkorokhodSpace}
    (hM : AEMeasurable M μ) (hMt : ∀ t, AEMeasurable (fun ω => M ω t) μ) {F : SkorokhodSpace → ℝ}
    {L : ℝ≥0} (hL : LipschitzWith L F) {C : ℝ} (hC : ∀ x y, dist (F x) (F y) ≤ C) {k : ℕ}
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h : μ {ω | ∃ t, ε < |M ω t - M ω (gridPoint k (blockIndex k t))|} ≤ ENNReal.ofReal η) :
    |∫ ω, F (M ω) ∂μ - ∫ ω, F (gridPath k (M ω)) ∂μ| ≤ L * ε + C * η := by
  set S := {ω | ∃ t, ε < |M ω t - M ω (gridPoint k (blockIndex k t))|} with hS
  set A := toMeasurable μ S with hA
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hAη : μ.real A ≤ η := by
    rw [measureReal_def, hA, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hη h
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC (M (Classical.choice μ.nonempty_of_neZero))
    (M (Classical.choice μ.nonempty_of_neZero)))
  have hFb (x : SkorokhodSpace) : ‖F x‖ ≤ ‖F ⟨fun _ => 0, IsCadlag.const⟩‖ + C := by
    have h1 := hC x ⟨fun _ => 0, IsCadlag.const⟩
    rw [dist_eq_norm] at h1
    linarith [norm_le_norm_add_norm_sub' (F x) (F ⟨fun _ => 0, IsCadlag.const⟩)]
  have hi {G : Ω → SkorokhodSpace} (hG : AEMeasurable G μ) : Integrable (fun ω => F (G ω)) μ :=
    Integrable.of_bound (hL.continuous.measurable.comp_aemeasurable hG).aestronglyMeasurable _
      (ae_of_all _ fun ω => hFb _)
  have hg := aemeasurable_gridPath hMt k
  have hpt (ω : Ω) : |F (M ω) - F (gridPath k (M ω))| ≤ L * ε + A.indicator (fun _ => C) ω := by
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have h2 : 0 ≤ L * ε := by positivity
      have h3 := hC (M ω) (gridPath k (M ω))
      rw [Real.dist_eq] at h3
      linarith
    · rw [indicator_of_notMem hω, add_zero]
      have h2 : ω ∉ S := fun h3 => hω (subset_toMeasurable _ _ h3)
      rw [hS, mem_ofPred_eq] at h2
      push Not at h2
      have h3 : edist (M ω) (gridPath k (M ω)) ≤ ENNReal.ofReal ε := by
        refine (SkorokhodSpace.edist_le_iSup _ _).trans (iSup_le fun t => ?_)
        rw [edist_dist, Real.dist_eq, gridPath_apply]
        exact ENNReal.ofReal_le_ofReal (h2 t)
      have h4 := (hL (M ω) (gridPath k (M ω))).trans (mul_le_mul_right h3 (L : ℝ≥0∞))
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul L.coe_nonneg] at h4
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  rw [← integral_sub (hi hM) (hi hg)]
  have hi2 : Integrable (fun ω => L * ε + A.indicator (fun _ => C) ω) μ :=
    (integrable_const _).add ((integrable_const C).indicator hAm)
  calc |∫ ω, (F (M ω) - F (gridPath k (M ω))) ∂μ|
      ≤ ∫ ω, |F (M ω) - F (gridPath k (M ω))| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (L * ε + A.indicator (fun _ => C) ω) ∂μ :=
        integral_mono (((hi hM).sub (hi hg)).abs) hi2 hpt
    _ = L * ε + C * μ.real A := by
        rw [integral_add (integrable_const _) ((integrable_const C).indicator hAm), integral_const,
          probReal_univ, one_smul, integral_indicator hAm, setIntegral_const, smul_eq_mul,
          mul_comm C]
    _ ≤ L * ε + C * η := by gcongr

end Approximation

section Criterion

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
  [IsProbabilityMeasure μ'] {M : ∀ n, Ω n → SkorokhodSpace} {Z : Ω' → SkorokhodSpace}

 
noncomputable def extendFin (k : ℕ) (x : Fin k → ℝ) (j : ℕ) : ℝ :=
  if h : j < k then x ⟨j, h⟩ else 0

theorem continuous_extendFin (k : ℕ) : Continuous (extendFin k) := by
  refine continuous_pi fun j => ?_
  by_cases h : j < k
  · simpa only [extendFin, h, dite_true] using continuous_apply (⟨j, h⟩ : Fin k)
  · simpa only [extendFin, h, dite_false] using continuous_const

 
theorem gridPath_eq {k : ℕ} (hk : 0 < k) (f : SkorokhodSpace) :
    gridPath k f = stepPath (blockIndex k) (isCadlag_blockIndex k)
      (extendFin k fun j => f (gridPoint k j)) := by
  refine SkorokhodSpace.ext (funext fun t => ?_)
  have h : blockIndex k t < k := (blockIndex_le k t).trans_lt (Nat.sub_lt hk Nat.one_pos)
  change f (gridPoint k (blockIndex k t)) = extendFin k (fun j => f (gridPoint k j)) _
  rw [extendFin, dite_eq_left h]



theorem tendstoInDistribution_of_grid (hM : ∀ n, AEMeasurable (M n) (μ n))
    (hMt : ∀ n t, AEMeasurable (fun ω => M n ω t) (μ n)) (hZ : ∀ ω, Continuous (Z ω))
    (hZt : ∀ t, Measurable fun ω => Z ω t)
    (hfd : ∀ k, 0 < k → ∀ G : (Fin k → ℝ) →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, G (fun j => M n ω (gridPoint k j)) ∂(μ n)) atTop
        (𝓝 (∫ ω, G (fun j => Z ω (gridPoint k j)) ∂μ')))
    (hosc : ∀ ε > 0, ∀ η > 0, ∃ K, ∀ k ≥ K, ∀ᶠ n in atTop,
      μ n {ω | ∃ t, ε < |M n ω t - M n ω (gridPoint k (blockIndex k t))|} ≤ ENNReal.ofReal η) :
    TendstoInDistribution M atTop Z μ μ' := by
  have hZm : Measurable Z := measurable_of_continuous_paths hZ hZt
  refine ⟨hM, hZm.aemeasurable, ?_⟩
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun F ⟨C, hC⟩ ⟨L, hL⟩ => ?_
  have hFm : Measurable F := hL.continuous.measurable
  have h1 (n : ℕ) : ∫ x, F x ∂((μ n).map (M n)) = ∫ ω, F (M n ω) ∂(μ n) :=
    integral_map (hM n) hFm.aestronglyMeasurable
  have h2 : ∫ x, F x ∂(μ'.map Z) = ∫ ω, F (Z ω) ∂μ' :=
    integral_map hZm.aemeasurable hFm.aestronglyMeasurable
  have hC0 : 0 ≤ C :=
    dist_nonneg.trans (hC ⟨fun _ => 0, IsCadlag.const⟩ ⟨fun _ => 0, IsCadlag.const⟩)
  have hFb (x : SkorokhodSpace) : ‖F x‖ ≤ ‖F ⟨fun _ => 0, IsCadlag.const⟩‖ + C := by
    have h3 := hC x ⟨fun _ => 0, IsCadlag.const⟩
    rw [dist_eq_norm] at h3
    linarith [norm_le_norm_add_norm_sub' (F x) (F ⟨fun _ => 0, IsCadlag.const⟩)]
  have h3 : Tendsto (fun k => ∫ ω, F (gridPath k (Z ω)) ∂μ') atTop (𝓝 (∫ ω, F (Z ω) ∂μ')) :=
    tendsto_integral_of_dominated_convergence _
      (fun k => (hFm.comp (measurable_gridPath hZt k)).aestronglyMeasurable)
      (integrable_const (‖F ⟨fun _ => 0, IsCadlag.const⟩‖ + C))
      (fun k => ae_of_all _ fun ω => hFb _)
      (ae_of_all _ fun ω => (hL.continuous.tendsto _).comp (tendsto_gridPath (hZ ω)))
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  have hε : 0 < δ / (8 * (L + 1)) := by positivity
  have hη : 0 < δ / (8 * (C + 1)) := by positivity
  obtain ⟨K, hK⟩ := hosc _ hε _ hη
  obtain ⟨K', hK'⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h3 (δ / 4) (by positivity))
  set k := max (max K K') 1 with hk
  have hk0 : 0 < k := Nat.one_pos.trans_le (le_max_right _ _)
  have hkK : K ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have hkK' : K' ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨G, hG⟩ : ∃ G : (Fin k → ℝ) →ᵇ ℝ, ∀ x, G x =
      F (stepPath (blockIndex k) (isCadlag_blockIndex k) (extendFin k x)) :=
    ⟨BoundedContinuousFunction.mkOfBound ⟨fun x => F (stepPath (blockIndex k)
      (isCadlag_blockIndex k) (extendFin k x)), hL.continuous.comp
        ((continuous_stepPath (isCadlag_blockIndex k) (blockIndex_le k)).comp
          (continuous_extendFin k))⟩ C fun x y => hC _ _, fun _ => rfl⟩
  have h4 := hfd k hk0 G
  simp only [hG, ← gridPath_eq hk0] at h4
  have h5 := hK' k hkK'
  have h6 : L * (δ / (8 * (L + 1))) ≤ δ / 8 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [L.coe_nonneg]
  have h7 : C * (δ / (8 * (C + 1))) ≤ δ / 8 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  filter_upwards [hK k hkK, Metric.tendsto_nhds.1 h4 (δ / 4) (by positivity)] with n h8 h9
  have h10 := abs_integral_sub_gridPath_le (hM n) (hMt n) hL hC hε.le hη.le h8
  simp only [Measure.toProbabilityMeasure, ProbabilityMeasure.coe_mk] at *
  rw [h1, h2, Real.dist_eq]
  rw [Real.dist_eq] at h5 h9
  have h11 := abs_le.1 h10
  have h12 := abs_lt.1 h5
  have h13 := abs_lt.1 h9
  rw [abs_lt]
  constructor <;> linarith [h11.1, h11.2, h12.1, h12.2, h13.1, h13.2]

end Criterion

end CovarianceLoss.GaussianInterval
