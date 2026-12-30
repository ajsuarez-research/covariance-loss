import CovarianceLoss.BoundedLipschitz
import CovarianceLoss.GaussianInterval.BridgeGrid
import CovarianceLoss.GaussianInterval.SingleLevelExample
import CovarianceLoss.GaussianInterval.StandardBrownian
import CovarianceLoss.GaussianInterval.UniformPathOscillation
import CovarianceLoss.Intervention.BridgeLimit






















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter unitInterval
open CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention

open scoped ENNReal NNReal Topology RealInnerProductSpace



theorem abs_integral_sub_le_of_measure_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX1 : ∀ ω, |X ω| ≤ 1) (hY1 : ∀ ω, |Y ω| ≤ 1) {A : Set Ω} {η p : ℝ} (hη : 0 ≤ η) (hp : 0 ≤ p)
    (hA : P A ≤ ENNReal.ofReal p) (h : ∀ ω ∉ A, |X ω - Y ω| ≤ η) :
    |∫ ω, X ω ∂P - ∫ ω, Y ω ∂P| ≤ η + 2 * p := by
  have hXi : Integrable X P := Integrable.of_bound hX.aestronglyMeasurable 1 (ae_of_all _ hX1)
  have hYi : Integrable Y P := Integrable.of_bound hY.aestronglyMeasurable 1 (ae_of_all _ hY1)
  set T := toMeasurable P A
  have hT : MeasurableSet T := measurableSet_toMeasurable P A
  have hTp : P.real T ≤ p := by
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hp hA
  have hi : Integrable (fun ω => η + T.indicator (fun _ => (2 : ℝ)) ω) P :=
    (integrable_const _).add ((integrable_const _).indicator hT)
  have h1 (ω : Ω) : |X ω - Y ω| ≤ η + T.indicator (fun _ => (2 : ℝ)) ω := by
    by_cases hω : ω ∈ T
    · rw [Set.indicator_of_mem hω]
      have h2 := abs_sub (X ω) (Y ω)
      linarith [hX1 ω, hY1 ω]
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact h ω fun h2 => hω (subset_toMeasurable P A h2)
  rw [← integral_sub hXi hYi]
  calc |∫ ω, (X ω - Y ω) ∂P| ≤ ∫ ω, |X ω - Y ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (η + T.indicator (fun _ => (2 : ℝ)) ω) ∂P :=
        integral_mono (hXi.sub hYi).abs hi h1
    _ = η + P.real T * 2 := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hT),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hT, smul_eq_mul]
    _ ≤ η + 2 * p := by linarith

section StepPath

variable {K : ℕ}

theorem blockIndex_succ_lt (K : ℕ) (t : I) : blockIndex (K + 1) t < K + 1 :=
  Nat.lt_succ_of_le (blockIndex_le (K + 1) t)

 
noncomputable def blockPath (v : EuclideanSpace ℝ (Fin (K + 1))) (t : I) : ℝ :=
  v ⟨blockIndex (K + 1) t, blockIndex_succ_lt K t⟩

theorem lipschitzWith_blockPath {H : (I → ℝ) → ℝ} (hH : IsPathTest H) :
    LipschitzWith 1 fun v : EuclideanSpace ℝ (Fin (K + 1)) => H (blockPath v) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  refine hH.lipschitz _ _ _ fun t => ?_
  exact PiLp.norm_apply_le (v - w) _

end StepPath

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : I → Ω → ℝ}





theorem bridgeLimit (hβ : IsBridge β P) : BridgeLimit β P := by
  have := hβ.isProbabilityMeasure
  intro ε hε
  set δ : ℝ := min 1 (ε / 16)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 16 := min_le_right _ _
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℕ, 4000 * (1 / ((K : ℝ) + 1)) / δ ^ 4 ≤ ε / 16 ∧
      P {ω | ∃ t, δ < |β t ω - β (gridPoint (K + 1) (blockIndex (K + 1) t)) ω|} ≤
        ENNReal.ofReal (ε / 16) := by
    have h1 : Tendsto (fun K : ℕ => 4000 * (1 / ((K : ℝ) + 1)) / δ ^ 4) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4000 |>.div_const
        (δ ^ 4)
    have h2 := tendsto_measure_bridge_oscillation hβ hδ
    exact ((h1.eventually_le_const (by positivity)).and
      (h2.eventually_le_const (ENNReal.ofReal_pos.2 (by positivity)))).exists
  let τ : Fin (K + 1) → I := fun j => gridPoint (K + 1) j
  have hs (n : ℕ) : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 n.succ_pos
  have hs1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hW := (tendsto_wassersteinTwo_bridgeVector τ hβ hs hs1).eventually_le_const
    (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 8))
  have hm1 : Tendsto (fun n : ℕ => 4000 * (1 / ((n + 1 : ℕ) : ℝ)) / δ ^ 4) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4000 |>.div_const
      (δ ^ 4)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hW.and (hm1.eventually_le_const
    (by positivity : 0 < ε / 16)))
  refine ⟨N + 1, fun m hm hNm H hH => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨hWn, hmn⟩ := hN n (by omega)
  set s : ℝ := ((n + 1 : ℕ) : ℝ)
  have hs2 : 1 ≤ s := Nat.one_le_cast.2 n.succ_pos
  set μ : Measure (ProbabilityMeasure I) := stickLaw s hm (volume : Measure I)
  let V : ProbabilityMeasure I → EuclideanSpace ℝ (Fin (K + 1)) := fun D =>
    WithLp.toLp 2 fun j => scaledPath s D (τ j)
  have hV : Measurable V := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun j => measurable_scaledPath s (τ j))
  have hG : Measurable (bridgeVector τ β) := measurable_bridgeVector τ hβ
  have hL := lipschitzWith_blockPath (K := K) hH
  have hZ : Measurable fun D : ProbabilityMeasure I => H (scaledPath s D) :=
    hH.measurable.comp (measurable_scaledPath_pi s)
  have hb : Measurable fun ω => H fun t => β t ω :=
    hH.measurable.comp (Measurable.of_eval fun t => hβ.measurable t)
  have h1 : |∫ D, H (scaledPath s D) ∂μ - ∫ D, H (blockPath (V D)) ∂μ| ≤ 2 * δ + 2 * (ε / 8) := by
    refine abs_integral_sub_le_of_measure_le hZ (hL.continuous.measurable.comp hV)
      (fun _ => hH.abs_le _) (fun _ => hH.abs_le _) (by positivity) (by positivity)
      ((stickLaw_oscillation_le hs2 hδ hδ1 K.succ_pos).trans (ENNReal.ofReal_le_ofReal ?_))
      fun D hD => hH.lipschitz _ _ _ fun t => not_lt.1 fun h => hD ⟨t, h⟩
    rw [Nat.cast_succ, mul_add, add_div]
    linarith
  have h2 : |∫ ω, H (fun t => β t ω) ∂P - ∫ ω, H (blockPath (bridgeVector τ β ω)) ∂P| ≤
      δ + 2 * (ε / 16) :=
    abs_integral_sub_le_of_measure_le hb (hL.continuous.measurable.comp hG)
      (fun _ => hH.abs_le _) (fun _ => hH.abs_le _) hδ.le (by positivity) hK2
      fun ω hω => hH.lipschitz _ _ _ fun t => not_lt.1 fun h => hω ⟨t, h⟩
  have h3 : |∫ D, H (blockPath (V D)) ∂μ - ∫ ω, H (blockPath (bridgeVector τ β ω)) ∂P| ≤
      ε / 8 := by
    rw [← integral_map hV.aemeasurable hL.continuous.aestronglyMeasurable,
      ← integral_map hG.aemeasurable hL.continuous.aestronglyMeasurable]
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    exact ((boundedLipschitz_test _ _ (fun _ => hH.abs_le _) hL).trans
      (boundedLipschitz_le_wassersteinTwo _ _)).trans hWn
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]



theorem bridgeLimit_real (hβ : IsBridge β P) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (s : ℝ) (hs : 0 < s), s₀ ≤ s → ∀ H, IsPathTest H →
      |∫ D, H (scaledPath s D) ∂(stickLaw s hs (volume : Measure I)) -
        ∫ ω, H (fun t => β t ω) ∂P| ≤ ε :=
  (bridgeLimit hβ).exists_forall_real hε

 
theorem exists_isBridge : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (β : I → Ω → ℝ),
    IsBridge β P := by
  obtain ⟨Ω, _, P, B, hB⟩ := SingleLevel.exists_isBrownianReal
  obtain ⟨C, hC, -⟩ := exists_isNormalizedBrownian hB
  exact ⟨Ω, _, P, _, isBridge_of_isNormalizedBrownian hC⟩





theorem uniform_scalar_limit {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (s : ℝ) (hs : 0 < s), s₀ ≤ s →
      ∀ {E : Type*} [MeasurableSpace E] (q : Measure E) [IsProbabilityMeasure q] (f : E → ℝ),
        Measurable f → (∀ x, |f x| ≤ b) →
        ∀ h : ℝ → ℝ, (∀ x, |h x| ≤ 1) → LipschitzWith 1 h →
          |∫ M, h (√s * (∫ x, f x ∂((M : ProbabilityMeasure E) : Measure E) - ∫ x, f x ∂q))
              ∂(stickLaw s hs q) - ∫ x, h x ∂(gaussianReal 0 Var[f; q].toNNReal)| ≤ ε := by
  obtain ⟨Ω, _, P, β, hβ⟩ := exists_isBridge
  exact uniform_scalar_limit_of_bridge hβ (bridgeLimit hβ) hb hε

end CovarianceLoss.GaussianInterval
