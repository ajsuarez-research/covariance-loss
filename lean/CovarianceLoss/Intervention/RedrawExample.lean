import CovarianceLoss.BetaRefresh
import CovarianceLoss.GaussianInterval.SingleLevelNumbers
import CovarianceLoss.Intervention.RedrawProposition










namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology unitInterval

 
noncomputable def betaTwoOne : Measure I := (betaMeasure 2 1).comap (↑)

theorem map_betaTwoOne : betaTwoOne.map ((↑) : I → ℝ) = betaMeasure 2 1 := by
  rw [betaTwoOne, unitInterval.measurableEmbedding_subtypeVal.map_comap]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  filter_upwards [Dirichlet.beta_open_interval 2 1] with w hw
  rw [Subtype.range_coe]
  exact ⟨hw.1.le, hw.2.le⟩

instance : IsProbabilityMeasure betaTwoOne := by
  have h := isProbabilityMeasureBeta (α := 2) (β := 1) two_pos one_pos
  rw [← map_betaTwoOne] at h
  exact (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).1 h

instance : NullSingletonClass betaTwoOne where
  measure_singleton x := by
    have h : NullSingletonClass (betaMeasure 2 1) := by
      unfold betaMeasure
      infer_instance
    rw [betaTwoOne, unitInterval.measurableEmbedding_subtypeVal.comap_apply,
      Set.image_singleton, measure_singleton]

theorem integral_pow_betaTwoOne (n : ℕ) :
    ∫ y : I, (y : ℝ) ^ n ∂betaTwoOne = 2 / (2 + n) := by
  rw [← Dirichlet.beta_power two_pos n, ← map_betaTwoOne,
    integral_map measurable_subtypeVal.aemeasurable (by fun_prop)]

theorem abs_coe_unitInterval_le (y : I) : |(y : ℝ)| ≤ 1 :=
  abs_le.2 ⟨by linarith [y.2.1], y.2.2⟩

 
theorem integral_betaTwoOne : ∫ y : I, (y : ℝ) ∂betaTwoOne = 2 / 3 := by
  have h := integral_pow_betaTwoOne 1
  simp only [pow_one] at h
  rw [h]
  norm_num

 
theorem variance_betaTwoOne : Var[fun y : I => (y : ℝ); betaTwoOne] = 1 / 18 := by
  rw [variance_eq_sub (memLp_two_of_abs_le measurable_subtypeVal abs_coe_unitInterval_le),
    integral_betaTwoOne]
  have h := integral_pow_betaTwoOne 2
  simp only [Pi.pow_apply, h]
  norm_num

 
theorem integral_sub_betaTwoOne :
    (∫ y : I, (y : ℝ)) - ∫ y : I, (y : ℝ) ∂betaTwoOne = -(1 / 6) := by
  have h : ∫ y : I, (y : ℝ) = 1 / 2 := by
    rw [unitInterval.volume_def, integral_subtype_comap measurableSet_Icc fun x : ℝ => x,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  rw [h, integral_betaTwoOne]
  norm_num

theorem inv_sqrt_two_mem : (√2)⁻¹ ∈ Set.Ioo (0.707106 : ℝ) 0.707107 := by
  have h0 : 0 < √(2 : ℝ) := by positivity
  constructor
  · rw [lt_inv_comm₀ (by norm_num) h0, Real.sqrt_lt' (by norm_num)]
    norm_num
  · rw [inv_lt_comm₀ h0 (by norm_num), Real.lt_sqrt (by norm_num)]
    norm_num



theorem shifted_coverage_95 :
    |stdCDF (normalQuantile (1 - 1 / 20 / 2) + (√2)⁻¹) -
      stdCDF (-normalQuantile (1 - 1 / 20 / 2) + (√2)⁻¹) - 0.8910| < 0.00005 := by
  have hz : normalQuantile (1 - 1 / 20 / 2) ∈ Set.Ioo (1.9599 : ℝ) 1.959967 :=
    SingleLevel.barrier_mem
  have hs := inv_sqrt_two_mem
  set z := normalQuantile (1 - 1 / 20 / 2)
  set s := (√2)⁻¹
  have h1 : stdCDF (-z + s) = 1 - stdCDF (z - s) := by
    rw [← stdCDF_neg]
    congr 1
    ring
  have hmono := strictMono_stdCDF.monotone
  have h2 : stdCDF (z + s) ≤ stdCDF 2.667074 := hmono (by linarith [hz.2, hs.2])
  have h3 : stdCDF (z - s) ≤ stdCDF 1.252861 := hmono (by linarith [hz.2, hs.1])
  have h4 : stdCDF 2.667006 ≤ stdCDF (z + s) := hmono (by linarith [hz.1, hs.1])
  have h5 : stdCDF 1.252793 ≤ stdCDF (z - s) := hmono (by linarith [hz.1, hs.2])
  have h6 := le_cdfPoly_odd 8 (x := 2.667074) (by norm_num)
  have h7 := le_cdfPoly_odd 6 (x := 1.252861) (by norm_num)
  have h8 := cdfPoly_even_le 8 (x := 2.667006) (by norm_num)
  have h9 := cdfPoly_even_le 6 (x := 1.252793) (by norm_num)
  have h10 : cdfPoly (2 * 8 + 1) 2.667074 < (1.2437255 : ℝ) := by
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  have h11 : cdfPoly (2 * 6 + 1) 1.252861 < (0.9897983 : ℝ) := by
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  have h12 : (1.24371 : ℝ) < cdfPoly (2 * 8) 2.667006 := by
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  have h13 : (0.98976 : ℝ) < cdfPoly (2 * 6) 1.252793 := by
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  have hc := inv_sqrt_two_pi_mem
  rw [h1, abs_lt]
  constructor <;> nlinarith [hc.1, hc.2]




theorem redraw_coverage_beta {a : ℝ} (ha : 0 < a) {u : ℕ → ℝ} (h0 : ∀ i, 0 ≤ u i)
    (h1 : ∀ i, u i ≤ 1) (hc : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / √n) atTop (𝓝 1)) :
    ∃ p : ℝ, |p - 0.8910| < 0.00005 ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => betaTwoOne) {ω | 2 / 3 ∈
        equalTailed ((redrawRule (volume : Measure I) ha.le h0 h1).terminalLaw
          (fun y : I => (y : ℝ)) n (samplePrefix n ω)) (1 / 20)}) atTop
            (𝓝 (ENNReal.ofReal p)) := by
  have h2 := ((redraw_budget_boundary (Q₀ := (volume : Measure I)) (P := betaTwoOne) ha h0 h1
    (tendsto_div_of_tendsto_div_sqrt hc) measurable_subtypeVal abs_coe_unitInterval_le
    (by rw [variance_betaTwoOne]; norm_num) (α := 1 / 20) (by norm_num)).2.2.1 1 (-(1 / 6))
      integral_sub_betaTwoOne.symm hc).2.1
  have h3 : 1 * -(1 / 6 : ℝ) / √Var[fun y : I => (y : ℝ); betaTwoOne] = -(√2)⁻¹ := by
    have h4 : √(1 / 18 : ℝ) = √2 / 6 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity), div_mul_div_comm,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h5 : √(2 : ℝ) ≠ 0 := by positivity
    rw [variance_betaTwoOne, h4]
    field_simp
  rw [h3, sub_neg_eq_add, sub_neg_eq_add, integral_betaTwoOne] at h2
  exact ⟨_, shifted_coverage_95, h2⟩

 
theorem sum_sqrt_schedule (n : ℕ) : ∑ i ∈ range n, (√((i + 1 : ℕ) : ℝ) - √i) = √n := by
  rw [sum_range_sub fun i : ℕ => √(i : ℝ)]
  simp

theorem sqrt_schedule_mem (i : ℕ) : √((i + 1 : ℕ) : ℝ) - √i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sub_nonneg.2 (Real.sqrt_le_sqrt (by push_cast; linarith)), ?_⟩
  rw [sub_le_iff_le_add, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  push_cast
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) i), Real.sqrt_nonneg (i : ℝ)]

 
theorem sum_square_schedule (n : ℕ) :
    ∑ i ∈ range n, (if IsSquare (i + 1) then 1 else 0 : ℝ) = Nat.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := Nat.eq_sqrt.1 (rfl : Nat.sqrt n = Nat.sqrt n)
    rw [sum_range_succ, ih]
    split_ifs with h
    · obtain ⟨r, hr⟩ := h
      have h3 : r = Nat.sqrt n + 1 := by
        refine le_antisymm ?_ ?_
        · by_contra hcon
          nlinarith
        · by_contra hcon
          nlinarith
      have h4 : Nat.sqrt n + 1 = Nat.sqrt (n + 1) :=
        Nat.eq_sqrt.2 ⟨by rw [hr, h3], by rw [hr, h3]; nlinarith⟩
      rw [← h4]
      push_cast
      ring
    · have h4 : Nat.sqrt n = Nat.sqrt (n + 1) :=
        Nat.eq_sqrt.2 ⟨by omega, lt_of_le_of_ne h2 fun hcon => h ⟨_, hcon⟩⟩
      rw [← h4, add_zero]

theorem tendsto_natSqrt_div_sqrt :
    Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ) / √n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 - (√(n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_sub (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (Eventually.of_forall fun n =>
      div_le_one_of_le₀ Real.nat_sqrt_le_real_sqrt (Real.sqrt_nonneg _))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h2 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [le_div_iff₀ h2, sub_mul, one_mul, inv_mul_cancel₀ h2.ne']
  linarith [Real.real_sqrt_lt_nat_sqrt_succ (a := n)]

 
theorem redraw_coverage_sqrt_schedule {a : ℝ} (ha : 0 < a) :
    ∃ p : ℝ, |p - 0.8910| < 0.00005 ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => betaTwoOne) {ω | 2 / 3 ∈
        equalTailed ((redrawRule (volume : Measure I) ha.le (fun i => (sqrt_schedule_mem i).1)
          fun i => (sqrt_schedule_mem i).2).terminalLaw (fun y : I => (y : ℝ)) n
            (samplePrefix n ω)) (1 / 20)}) atTop (𝓝 (ENNReal.ofReal p)) := by
  refine redraw_coverage_beta ha _ _ (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h2 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [sum_sqrt_schedule, div_self h2.ne']

 
theorem redraw_coverage_square_schedule {a : ℝ} (ha : 0 < a) :
    ∃ p : ℝ, |p - 0.8910| < 0.00005 ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => betaTwoOne) {ω | 2 / 3 ∈
        equalTailed ((redrawRule (volume : Measure I) ha.le
          (u := fun i => if IsSquare (i + 1) then 1 else 0)
          (fun i => by split_ifs <;> norm_num) fun i => by split_ifs <;> norm_num).terminalLaw
            (fun y : I => (y : ℝ)) n (samplePrefix n ω)) (1 / 20)}) atTop
              (𝓝 (ENNReal.ofReal p)) := by
  refine redraw_coverage_beta ha _ _ (tendsto_natSqrt_div_sqrt.congr fun n => ?_)
  rw [sum_square_schedule]



theorem tendsto_forcing :
    Tendsto (fun n : ℕ => √n * (√((n + 1 : ℕ) : ℝ) - √n) *
      ((∫ y : I, (y : ℝ)) - ∫ y : I, (y : ℝ) ∂betaTwoOne)) atTop (𝓝 (-(1 / 12))) := by
  have h1 : Tendsto (fun n : ℕ => (1 + √(1 + (n : ℝ)⁻¹))⁻¹) atTop (𝓝 (1 + √(1 + 0))⁻¹) := by
    have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    refine Tendsto.inv₀ (((h2.const_add 1).sqrt).const_add 1) ?_
    positivity
  rw [add_zero, Real.sqrt_one] at h1
  have h3 := h1.mul_const ((∫ y : I, (y : ℝ)) - ∫ y : I, (y : ℝ) ∂betaTwoOne)
  rw [integral_sub_betaTwoOne, show ((1 : ℝ) + 1)⁻¹ * -(1 / 6) = -(1 / 12) by norm_num] at h3
  rw [integral_sub_betaTwoOne]
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have h5 : √((n + 1 : ℕ) : ℝ) = √n * √(1 + (n : ℝ)⁻¹) := by
    rw [← Real.sqrt_mul hn0.le, mul_add, mul_one, mul_inv_cancel₀ hn0.ne']
    push_cast
    rfl
  have h6 : √(1 + (n : ℝ)⁻¹) * √(1 + (n : ℝ)⁻¹) = 1 + (n : ℝ)⁻¹ :=
    Real.mul_self_sqrt (by positivity)
  congr 1
  rw [h5]
  refine inv_eq_of_mul_eq_one_left ?_
  calc √(n : ℝ) * (√n * √(1 + (n : ℝ)⁻¹) - √n) * (1 + √(1 + (n : ℝ)⁻¹))
      = √n * √n * (√(1 + (n : ℝ)⁻¹) * √(1 + (n : ℝ)⁻¹) - 1) := by ring
    _ = 1 := by
      rw [h6, Real.mul_self_sqrt hn0.le, add_sub_cancel_left, mul_inv_cancel₀ hn0.ne']



theorem redraw_centred_step {E : Type*} [MeasurableSpace E] [MeasurableEq E] (Q₀ : Measure E)
    [IsProbabilityMeasure Q₀] [NullSingletonClass Q₀] {a : ℝ} (ha : 0 ≤ a) {u : ℕ → ℝ}
    (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1) {f : E → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) (r : ℝ) {n : ℕ} {x : Fin n → E} {y : E} (hy : y ∉ Set.range x) :
    ∫ z, f z ∂((redrawRule Q₀ ha h0 h1).opinion (n + 1) (Fin.snoc x y)) - r =
      (1 - (a + n + 1)⁻¹) * (∫ z, f z ∂((redrawRule Q₀ ha h0 h1).opinion n x) - r) +
        (a + n + 1)⁻¹ * ((1 - u n) * (f y - r) + u n * (∫ z, f z ∂Q₀ - r)) := by
  have hi (c : ℝ) (q : Measure E) [IsFiniteMeasure q] : Integrable f (ENNReal.ofReal c • q) :=
    (Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)).smul_measure
      ENNReal.ofReal_ne_top
  have hM := (redrawRule Q₀ ha h0 h1).markov_opinion n
  have hn : 0 < a + n + 1 := by positivity
  have h2 : (a + n + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    have := n.cast_nonneg (α := ℝ)
    linarith)
  rw [redrawRule_opinion, kernelOpinion_succ, Fin.init_snoc, Fin.snoc_last, redrawStep_apply,
    redraw_of_notMem Q₀ hy, ← redrawRule_opinion Q₀ ha h0 h1]
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_add_measure,
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
    ENNReal.toReal_ofReal (sub_nonneg.2 h2), ENNReal.toReal_ofReal (inv_nonneg.2 hn.le),
    ENNReal.toReal_ofReal (sub_nonneg.2 (h1 n)), ENNReal.toReal_ofReal (h0 n)]
  · simp only [smul_eq_mul]
    ring
  · exact hi _ _
  · exact hi _ _
  · exact hi _ _
  · exact ((hi _ _).add_measure (hi _ _)).smul_measure ENNReal.ofReal_ne_top

end CovarianceLoss.Intervention
