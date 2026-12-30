import CovarianceLoss.GaussianInterval.BrownianBridge
import CovarianceLoss.GaussianInterval.UniformBridgeLimit
import CovarianceLoss.SimultaneousBands.EmpiricalLimit
import CovarianceLoss.UniformLoss.BridgeSupremum

















namespace CovarianceLoss.UniformLoss

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.DistributionLimit CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open CovarianceLoss.UniformPredictive
open scoped ENNReal NNReal Topology unitInterval

section Bridge

variable {Ω : Type*} [MeasurableSpace Ω] {Pβ : Measure Ω} {β : I → Ω → ℝ}

theorem tent_le_one (u : I) : tent u ≤ 1 := by
  rcases le_total (u : ℝ) (1 - u) with h | h
  · rw [tent, min_eq_left h]
    linarith
  · rw [tent, min_eq_right h]
    linarith

 
def smallPaths (δ : ℝ) : Set (I → ℝ) := {x | ∀ k, |x (TopologicalSpace.denseSeq I k)| ≤ δ}

theorem measurableSet_smallPaths (δ : ℝ) : MeasurableSet (smallPaths δ) := by
  rw [smallPaths, Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_le (measurable_pi_apply _).norm measurable_const

theorem abs_le_of_mem_smallPaths {x : I → ℝ} (hx : Continuous x) {δ : ℝ} (h : x ∈ smallPaths δ)
    (u : I) : |x u| ≤ δ :=
  (TopologicalSpace.denseRange_denseSeq I).induction_on (p := fun u => |x u| ≤ δ) u
    (isClosed_le hx.abs continuous_const) h



theorem measure_pathSup_bridge_Ioo_pos (hβ : IsBridge β Pβ)
    (hsmall : ∀ δ : ℝ, 0 < δ → 0 < Pβ {ω | ∀ u, |β u ω| ≤ δ}) (g : ℝ → I) {r₀ : ℚ}
    (h0 : 0 < (g r₀ : ℝ)) (h1 : (g r₀ : ℝ) < 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    0 < Pβ {ω | pathSup (fun t => β (g t) ω) ∈ Set.Ioo s t} := by
  have := hβ.isProbabilityMeasure
  obtain ⟨H, hH⟩ : ∃ H, H = pathSup fun t => tent (g t) := ⟨_, rfl⟩
  have hb : BddAbove (Set.range fun r : ℚ => |tent (g r)|) :=
    bddAbove_range_abs_comp continuous_tent g
  have hH0 : 0 < H := by
    have h2 : |tent (g r₀)| ≤ H := hH ▸ le_ciSup (f := fun r : ℚ => |tent (g r)|) hb r₀
    have h3 : 0 < tent (g r₀) := mul_pos two_pos (lt_min h0 (sub_pos.2 h1))
    exact h3.trans_le ((le_abs_self _).trans h2)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (t - s) / 8 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    linarith
  have hm1 : Measurable fun ω u => offMidpoint β u ω := Measurable.of_eval fun u =>
    (hβ.measurable u).sub ((hβ.measurable _).const_mul _)
  have h2 : 0 < Pβ ((fun ω u => offMidpoint β u ω) ⁻¹' smallPaths δ) := by
    refine (hsmall (δ / 2) (half_pos hδ0)).trans_le (measure_mono fun ω hω k => ?_)
    have h3 := hω (TopologicalSpace.denseSeq I k)
    have h4 := hω midpoint
    have h5 : |tent (TopologicalSpace.denseSeq I k) * β midpoint ω| ≤ |β midpoint ω| := by
      rw [abs_mul, abs_of_nonneg (tent_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (tent_le_one _)
    change |β _ ω - _| ≤ δ
    exact (abs_sub _ _).trans (by linarith)
  have hab : (s + 2 * δ) / H < (t - 2 * δ) / H := by
    refine (div_lt_div_iff_of_pos_right hH0).2 ?_
    rw [hδ]
    linarith
  have h3 : 0 < Pβ (β midpoint ⁻¹' Set.Ioo ((s + 2 * δ) / H) ((t - 2 * δ) / H)) := by
    rw [← Measure.map_apply (hβ.measurable _) measurableSet_Ioo, HarmonicRule.map_bridge_eval hβ]
    refine gaussianReal_Ioo_pos 0 (Real.toNNReal_pos.2 ?_).ne' hab
    norm_num [midpoint]
  have h4 : IndepFun (fun ω u => offMidpoint β u ω) (fun ω => β midpoint ω) Pβ :=
    (indepFun_offMidpoint hβ).comp measurable_id (measurable_pi_apply ())
  have h5 := h4.measure_inter_preimage_eq_mul _ _ (measurableSet_smallPaths δ)
    (measurableSet_Ioo (a := (s + 2 * δ) / H) (b := (t - 2 * δ) / H))
  refine lt_of_lt_of_le (h5 ▸ ENNReal.mul_pos h2.ne' h3.ne') (measure_mono fun ω hω => ?_)
  obtain ⟨h6, h7⟩ := hω
  have hx : Continuous fun u => offMidpoint β u ω :=
    (hβ.continuous ω).sub (continuous_tent.mul continuous_const)
  have h8 := abs_le_of_mem_smallPaths hx h6
  have h9 : 0 < β midpoint ω := (div_pos (by linarith) hH0).trans h7.1
  have h10 : pathSup (fun t => tent (g t) * β midpoint ω) = β midpoint ω * H := by
    rw [hH, pathSup, pathSup, Real.mul_iSup_of_nonneg h9.le]
    exact iSup_congr fun r => by rw [abs_mul, abs_of_pos h9, mul_comm]
  have h11 : |pathSup (fun t => β (g t) ω) - pathSup (fun t => tent (g t) * β midpoint ω)| ≤ δ :=
    abs_pathSup_sub_le fun t => h8 (g t)
  rw [h10] at h11
  have h12 := abs_le.1 h11
  have h13 := (div_lt_iff₀ hH0).1 h7.1
  have h14 := (lt_div_iff₀ hH0).1 h7.2
  exact ⟨by linarith [h12.1], by linarith [h12.2]⟩

 
theorem exists_isBridge_small : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (β : I → Ω → ℝ), IsBridge β P ∧ ∀ δ : ℝ, 0 < δ → 0 < P {ω | ∀ u, |β u ω| ≤ δ} := by
  obtain ⟨Ω, _, P, B, hB⟩ := SingleLevel.exists_isBrownianReal
  obtain ⟨C, hC, -⟩ := exists_isNormalizedBrownian hB
  refine ⟨Ω, _, P, _, isBridge_of_isNormalizedBrownian hC, fun δ hδ => ?_⟩
  have := hC.isProbabilityMeasure
  have h1 : 0 < P (tube C δ) := pos_iff_ne_zero.2 fun h => (hC.real_tube_pos hδ).ne' (by
    rw [measureReal_def, h, ENNReal.toReal_zero])
  refine h1.trans_le (measure_mono fun ω hω u => ?_)
  exact hω ⟨unitInterval.toNNReal u, u.2.2⟩

end Bridge

section Level

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {f : E → ℝ}
  {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Pβ : Measure Ω} {Pβ' : Measure Ω'}
  {β : I → Ω → ℝ} {β' : I → Ω' → ℝ}

 
theorem map_iSup_bridge_eq (hβ : IsBridge β Pβ) (hβ' : IsBridge β' Pβ') (hf : Measurable f)
    (P : Measure E) [IsProbabilityMeasure P] :
    (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|) =
      Pβ'.map fun ω => ⨆ t : ℝ, |β' (featureLevel P f t) ω| := by
  have := hβ.isProbabilityMeasure
  have := hβ'.isProbabilityMeasure
  have h := tendsto_nhds_unique (tendsto_empiricalSupremum_law (P := P) hβ hf)
    (tendsto_empiricalSupremum_law (P := P) hβ' hf)
  exact congrArg (fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ)) h



theorem real_iSup_bridge_lt (hβ : IsBridge β Pβ) (hf : Measurable f) (P : Measure E)
    [IsProbabilityMeasure P] {t₀ : ℝ} (h0 : 0 < P.real {x | f x ≤ t₀})
    (h1 : P.real {x | f x ≤ t₀} < 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|).real (Set.Iic s) <
      (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|).real (Set.Iic t) := by
  obtain ⟨Ω₁, _, P₁, β₁, hβ₁, hsmall⟩ := exists_isBridge_small
  have := hβ₁.isProbabilityMeasure
  rw [map_iSup_bridge_eq hβ hβ₁ hf P]
  obtain ⟨u, hu, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := t₀)).1
    ((tendsto_real_le_nhdsGT hf P t₀).eventually_lt_const h1)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (Set.mem_Ioi.1 hu)
  have h3 : P.real {x | f x ≤ t₀} ≤ P.real {x | f x ≤ (r : ℝ)} :=
    measureReal_mono fun x (hx : f x ≤ t₀) => hx.trans hr1.le
  have h4 := measure_pathSup_bridge_Ioo_pos hβ₁ hsmall (featureLevel P f) (r₀ := r)
    (h0.trans_le h3) (h2 ⟨hr1, hr2⟩) hs hst
  simp only [pathSup_bridge hβ₁ hf] at h4
  have hm : Measurable fun ω => ⨆ t : ℝ, |β₁ (featureLevel P f t) ω| := by
    have h5 : Measurable fun ω => pathSup fun t => β₁ (featureLevel P f t) ω :=
      measurable_pathSup.comp (Measurable.of_eval fun t => hβ₁.measurable _)
    simpa only [pathSup_bridge hβ₁ hf] using h5
  have := (Measure.isProbabilityMeasure_map_iff (μ := P₁) hm.aemeasurable).2 inferInstance
  have h5 : 0 < (P₁.map fun ω => ⨆ t : ℝ, |β₁ (featureLevel P f t) ω|).real (Set.Ioo s t) := by
    rw [map_measureReal_apply hm measurableSet_Ioo]
    exact ENNReal.toReal_pos h4.ne' (measure_ne_top _ _)
  have h6 : Disjoint (Set.Iic s) (Set.Ioo s t) :=
    Set.disjoint_left.2 fun x hx hx' => not_lt.2 hx hx'.1
  have h7 := measureReal_union (μ := P₁.map fun ω => ⨆ t : ℝ, |β₁ (featureLevel P f t) ω|) h6
    measurableSet_Ioo
  refine lt_of_lt_of_le (by linarith) (h7.symm.trans_le (measureReal_mono ?_))
  exact Set.union_subset (Set.Iic_subset_Iic.2 hst.le) fun x hx => hx.2.le

end Level

end CovarianceLoss.UniformLoss
