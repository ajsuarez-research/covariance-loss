import CovarianceLoss.GaussianInterval.SkorokhodPath
import CovarianceLoss.QuantilePosterior.MonotoneSums














namespace CovarianceLoss.QuantilePosterior

open MeasureTheory ProbabilityTheory Filter unitInterval
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling.QuantileProcess
open scoped Topology ENNReal

section Paths

 
def clamp (v w : I) : C(I, I) := ⟨fun u => max v (min u w), by fun_prop⟩

theorem clamp_apply (v w u : I) : clamp v w u = max v (min u w) := rfl

theorem clamp_of_mem {v w u : I} (h1 : v ≤ u) (h2 : u ≤ w) : clamp v w u = u := by
  rw [clamp_apply, min_eq_left h2, max_eq_right h1]

theorem monotone_clamp (v w : I) : Monotone (clamp v w) := fun _ _ h =>
  max_le_max_left _ (min_le_min_right _ h)

theorem clamp_zero (v w : I) : clamp v w 0 = v := by
  rw [clamp_apply, min_eq_left unitInterval.nonneg', max_eq_left unitInterval.nonneg']

theorem clamp_one {v w : I} (h : v ≤ w) : clamp v w 1 = w := by
  rw [clamp_apply, min_eq_right unitInterval.le_one', max_eq_right h]

 
noncomputable def osc (v w : I) (x : Path) : ℝ :=
  ‖x.comp (clamp v w) - ContinuousMap.const I (x v)‖

theorem osc_nonneg (v w : I) (x : Path) : 0 ≤ osc v w x := norm_nonneg _

theorem continuous_osc (v w : I) : Continuous (osc v w) := by
  have h1 : Continuous fun x : Path => x.comp (clamp v w) := (clamp v w).continuous_precomp
  have h2 : Continuous fun x : Path => (ContinuousMap.const I (x v) : Path) :=
    ContinuousMap.continuous_const'.comp (continuous_eval_const v)
  exact (h1.sub h2).norm

theorem abs_clamp_sub_le_osc (v w u : I) (x : Path) : |x (clamp v w u) - x v| ≤ osc v w x :=
  (x.comp (clamp v w) - ContinuousMap.const I (x v)).norm_coe_le_norm u

theorem abs_sub_le_osc {v w u : I} (x : Path) (h1 : v ≤ u) (h2 : u ≤ w) :
    |x u - x v| ≤ osc v w x := by
  have h := abs_clamp_sub_le_osc v w u x
  rwa [clamp_of_mem h1 h2] at h

theorem osc_zero_one {x : Path} (hx : x 0 = 0) : osc 0 1 x = ‖x‖ := by
  rw [osc, hx]
  congr 1
  ext u
  change x (clamp 0 1 u) - 0 = x u
  rw [clamp_of_mem unitInterval.nonneg' unitInterval.le_one', sub_zero]

theorem osc_smul (c : ℝ) (v w : I) (x : Path) : osc v w (c • x) = |c| * osc v w x := by
  rw [osc, osc, ← Real.norm_eq_abs, ← norm_smul]
  congr 1
  ext u
  change c * x (clamp v w u) - c * x v = c * (x (clamp v w u) - x v)
  ring

theorem gridPoint_zero (m : ℕ) : gridPoint m 0 = 0 := Subtype.ext (by
  rw [coe_gridPoint (Nat.zero_le _), Nat.cast_zero, zero_div]
  rfl)

theorem gridPoint_self {m : ℕ} (hm : 0 < m) : gridPoint m m = 1 := Subtype.ext (by
  rw [coe_gridPoint le_rfl, div_self (by exact_mod_cast hm.ne')]
  rfl)

theorem monotone_gridPoint (m : ℕ) : Monotone (gridPoint m) := fun _ _ hjk =>
  Set.monotone_projIcc _ (div_le_div_of_nonneg_right (Nat.cast_le.2 hjk) (Nat.cast_nonneg m))

 
theorem tendsto_gridPoint_blockIndex (u : I) :
    Tendsto (fun m : ℕ => gridPoint (m + 1) (blockIndex (m + 1) u)) atTop (𝓝 u) := by
  rw [tendsto_subtype_rng]
  have h1 : Tendsto (fun m : ℕ => (u : ℝ) - 1 / ((m : ℝ) + 1)) atTop (𝓝 u) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (u : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun m => ?_) fun m =>
    (gridPoint_blockIndex_mem (Nat.succ_pos m) u).1
  have h2 := (gridPoint_blockIndex_mem (Nat.succ_pos m) u).2
  rw [Nat.cast_succ] at h2
  exact sub_le_iff_le_add.2 h2



theorem ofReal_osc_pow_four_le (v w : I) (x : Path) : ENNReal.ofReal (osc v w x ^ 4) ≤
    liminf (fun m : ℕ => ENNReal.ofReal
      (chainMax (fun j => clamp v w (gridPoint (m + 1) j)) (m + 1) x)) atTop := by
  set z : Path := x.comp (clamp v w) - ContinuousMap.const I (x v) with hz
  obtain ⟨u, -, hu⟩ := isCompact_univ.exists_isMaxOn (f := fun u => ‖z u‖) Set.univ_nonempty
    (by fun_prop)
  have h1 : osc v w x ≤ ‖z u‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => hu (Set.mem_univ s)
  have h2 : Tendsto (fun m : ℕ => ENNReal.ofReal
      (z (gridPoint (m + 1) (blockIndex (m + 1) u)) ^ 4)) atTop (𝓝 (ENNReal.ofReal (z u ^ 4))) :=
    ENNReal.tendsto_ofReal (((z.continuous.tendsto u).comp (tendsto_gridPoint_blockIndex u)).pow 4)
  have h3 : ENNReal.ofReal (osc v w x ^ 4) ≤ ENNReal.ofReal (z u ^ 4) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Even.pow_abs (by decide : Even 4) (z u), ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (osc_nonneg _ _ _) h1 4
  refine h3.trans (h2.liminf_eq.symm.trans_le ?_)
  refine liminf_le_liminf (Eventually.of_forall fun m => ENNReal.ofReal_le_ofReal ?_)
  have h4 : clamp v w (gridPoint (m + 1) 0) = v := by rw [gridPoint_zero, clamp_zero]
  have h6 := le_chainMax (t := fun j => clamp v w (gridPoint (m + 1) j)) (m := m + 1) (x := x)
    ((blockIndex_le (m + 1) u).trans (Nat.sub_le _ _))
  rwa [h4] at h6

end Paths

section Fatou

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}



theorem integral_osc_pow_four_le {X : Ω → Path} (hX : Measurable X) {v w : I} (hvw : v ≤ w) {C : ℝ}
    (h : ∀ (t : ℕ → I) (m : ℕ), Monotone t → t 0 = v → t m = w →
      Integrable (fun ω => chainMax t m (X ω)) P ∧ ∫ ω, chainMax t m (X ω) ∂P ≤ C) :
    Integrable (fun ω => osc v w (X ω) ^ 4) P ∧ ∫ ω, osc v w (X ω) ^ 4 ∂P ≤ C := by
  have h0 : ∀ ω, 0 ≤ osc v w (X ω) ^ 4 := fun ω => pow_nonneg (osc_nonneg _ _ _) 4
  have hm : Measurable fun ω => osc v w (X ω) ^ 4 :=
    ((continuous_osc v w).measurable.comp hX).pow_const 4
  have h' (m : ℕ) := h (fun j => clamp v w (gridPoint (m + 1) j)) (m + 1)
    ((monotone_clamp v w).comp (monotone_gridPoint (m + 1))) (by rw [gridPoint_zero, clamp_zero])
      (by rw [gridPoint_self (Nat.succ_pos m), clamp_one hvw])
  have hC : 0 ≤ C := (integral_nonneg fun _ => chainMax_nonneg).trans (h' 0).2
  have h1 : ∫⁻ ω, ENNReal.ofReal (osc v w (X ω) ^ 4) ∂P ≤ ENNReal.ofReal C := by
    refine (lintegral_mono fun ω => ofReal_osc_pow_four_le v w (X ω)).trans ?_
    refine (lintegral_liminf_le fun m =>
      ((measurable_chainMax _ _).comp hX).ennreal_ofReal).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_)
    simp only [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal (h' m).1 (ae_of_all _ fun _ => chainMax_nonneg)]
    exact ENNReal.ofReal_le_ofReal (h' m).2
  have h3 : Integrable (fun ω => osc v w (X ω) ^ 4) P := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h3, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC h1

end Fatou

section RankSums

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
  {h : Fin n → Ω → Path}

omit [IsProbabilityMeasure P] in
theorem RankPaths.measurable_rankSum (H : RankPaths h P) (w : Fin n → ℝ) :
    Measurable (rankSum w h) :=
  Finset.measurable_sum _ fun i _ => (measurable_const.sub (H.measurable i)).const_smul (w i)

omit [IsProbabilityMeasure P] in
theorem RankPaths.abs_rankSum_le (H : RankPaths h P) (w : Fin n → ℝ) (ω : Ω) (u : I) :
    |rankSum w h ω u| ≤ ∑ i, |w i| := by
  rw [rankSum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [(H.mem_Icc i ω u).1, (H.mem_Icc i ω u).2, u.2.1, u.2.2]

omit [IsProbabilityMeasure P] in
theorem RankPaths.rankSum_zero (H : RankPaths h P) (w : Fin n → ℝ) (ω : Ω) :
    rankSum w h ω 0 = 0 := by
  rw [rankSum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [H.map_zero, Set.Icc.coe_zero, sub_zero, mul_zero]

 
theorem RankPaths.integral_osc_le (H : RankPaths h P) (w : Fin n → ℝ) {v u : I} (hvu : v ≤ u) :
    Integrable (fun ω => osc v u (rankSum w h ω) ^ 4) P ∧
      ∫ ω, osc v u (rankSum w h ω) ^ 4 ∂P ≤ 19200 * ((∑ i, w i ^ 2) ^ 2 * ((u : ℝ) - v) ^ 2 +
        (∑ i, w i ^ 4) * ((u : ℝ) - v)) := by
  refine integral_osc_pow_four_le (H.measurable_rankSum w) hvu fun t m ht h0 hm => ⟨?_, ?_⟩
  · refine Integrable.of_bound ((measurable_chainMax t m).comp
      (H.measurable_rankSum w)).aestronglyMeasurable ((2 * ∑ i, |w i|) ^ 4)
        (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg chainMax_nonneg]
    exact chainMax_le_of_abs_le (H.abs_rankSum_le w ω)
  · have h1 := H.integral_chainMax_le w ht m
    rwa [h0, hm] at h1

 
theorem RankPaths.integral_norm_pow_four_le (H : RankPaths h P) (w : Fin n → ℝ) :
    Integrable (fun ω => ‖rankSum w h ω‖ ^ 4) P ∧
      ∫ ω, ‖rankSum w h ω‖ ^ 4 ∂P ≤ 38400 * (∑ i, w i ^ 2) ^ 2 := by
  have h1 := H.integral_osc_le w (show (0 : I) ≤ 1 from zero_le_one)
  simp only [osc_zero_one (H.rankSum_zero w _)] at h1
  refine ⟨h1.1, h1.2.trans ?_⟩
  have h2 : ∑ i, w i ^ 4 ≤ (∑ i, w i ^ 2) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => sq_nonneg (w i))
    exact le_of_eq (by ring)
  rw [Set.Icc.coe_zero, Set.Icc.coe_one]
  linarith

end RankSums

end CovarianceLoss.QuantilePosterior
