import CovarianceLoss.BergerCorollary.Approximation
import CovarianceLoss.QuantilePosterior.Oscillation














namespace CovarianceLoss.QuantilePosterior

open MeasureTheory Filter unitInterval
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling.QuantileProcess
open scoped Topology BoundedContinuousFunction

section Interpolation

 
noncomputable def hat (p k : ℕ) : Path := ⟨fun u => max 0 (1 - |(p : ℝ) * u - k|), by fun_prop⟩

theorem hat_apply (p k : ℕ) (u : I) : hat p k u = max 0 (1 - |(p : ℝ) * u - k|) := rfl

 
noncomputable def interpolate (p : ℕ) (y : Fin (p + 1) → ℝ) : Path := ∑ k, y k • hat p k

theorem continuous_interpolate (p : ℕ) : Continuous (interpolate p) :=
  continuous_finsetSum _ fun k _ => (continuous_apply k).smul continuous_const



theorem interpolate_apply {p : ℕ} (hp : 0 < p) (y : Fin (p + 1) → ℝ) (u : I) : ∃ j : Fin p,
    (j : ℝ) ≤ (p : ℝ) * u ∧ (p : ℝ) * u ≤ j + 1 ∧ interpolate p y u =
      (1 - ((p : ℝ) * u - j)) * y j.castSucc + ((p : ℝ) * u - j) * y j.succ := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hj : blockIndex p u < p := (blockIndex_le p u).trans_lt (Nat.sub_lt hp one_pos)
  have h0 := gridPoint_blockIndex_mem hp u
  rw [coe_gridPoint hj.le, div_le_iff₀ hp', ← add_div, le_div_iff₀ hp', mul_comm] at h0
  refine ⟨⟨blockIndex p u, hj⟩, h0.1, h0.2, ?_⟩
  set j : Fin p := ⟨blockIndex p u, hj⟩
  have h1 : (j : ℝ) ≤ (p : ℝ) * u := h0.1
  have h2 : (p : ℝ) * u ≤ (j : ℝ) + 1 := h0.2
  have h3 : interpolate p y u = ∑ k, y k * hat p k u := by
    simp only [interpolate, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
  rw [h3, Fintype.sum_eq_add j.castSucc j.succ (Fin.castSucc_lt_succ).ne fun k hk => ?_, hat_apply,
    hat_apply, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ, abs_of_nonneg (sub_nonneg.2 h1),
    abs_of_nonpos (sub_nonpos.2 h2), max_eq_right (by linarith), max_eq_right (by linarith)]
  · ring
  · have h4 : (k : ℕ) ≠ j := fun h => hk.1 (Fin.ext h)
    have h5 : (k : ℕ) ≠ j + 1 := fun h => hk.2 (Fin.ext h)
    have h6 : 1 ≤ |(p : ℝ) * u - (k : ℕ)| := by
      rcases Nat.lt_or_ge k j with h | h
      · have h7 : ((k : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
      · have h7 : ((j : ℕ) : ℝ) + 1 + 1 ≤ (k : ℕ) := by
          exact_mod_cast (show (j : ℕ) + 1 + 1 ≤ k by omega)
        exact le_trans (by linarith) (neg_le_abs _)
    rw [hat_apply, max_eq_left (by linarith), mul_zero]

theorem osc_le {v w : I} (hvw : v ≤ w) {x : Path} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u, v ≤ u → u ≤ w → |x u - x v| ≤ c) : osc v w x ≤ c :=
  (ContinuousMap.norm_le _ hc).2 fun _ =>
    h _ (le_max_left _ _) (max_le hvw (min_le_right _ _))



theorem exists_norm_sub_interpolate_le {p : ℕ} (hp : 0 < p) (x : Path) : ∃ j < p,
    ‖x - interpolate p fun k => x (gridPoint p k)‖ ≤
      2 * osc (gridPoint p j) (gridPoint p (j + 1)) x := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨u, -, hu⟩ := isCompact_univ.exists_isMaxOn
    (f := fun u => ‖(x - interpolate p fun k => x (gridPoint p k)) u‖) Set.univ_nonempty
      (by fun_prop)
  obtain ⟨j, h1, h2, h3⟩ := interpolate_apply hp (fun k => x (gridPoint p k)) u
  refine ⟨j, j.2,
    ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => hu (Set.mem_univ s)).trans ?_⟩
  have h4 : gridPoint p j ≤ u := by
    rw [← Subtype.coe_le_coe, coe_gridPoint j.2.le, div_le_iff₀ hp', mul_comm]
    exact h1
  have h5 : u ≤ gridPoint p (j + 1) := by
    rw [← Subtype.coe_le_coe, coe_gridPoint j.2, le_div_iff₀ hp', mul_comm]
    exact_mod_cast h2
  have h6 := abs_sub_le_osc x h4 h5
  have h7 := abs_sub_le_osc x (h4.trans h5) le_rfl
  set o := osc (gridPoint p j) (gridPoint p (j + 1)) x
  have h8 : (x - interpolate p fun k => x (gridPoint p k)) u =
      (x u - x (gridPoint p j)) -
        ((p : ℝ) * u - j) * (x (gridPoint p (j + 1)) - x (gridPoint p j)) := by
    rw [FunLike.coe_sub, Pi.sub_apply, h3, Fin.val_castSucc, Fin.val_succ]
    ring
  rw [h8, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
  have h9 : ((p : ℝ) * u - j) * |x (gridPoint p (j + 1)) - x (gridPoint p j)| ≤ 1 * o :=
    mul_le_mul (by linarith) h7 (abs_nonneg _) zero_le_one
  linarith

 
theorem tendsto_interpolate (x : Path) :
    Tendsto (fun p : ℕ => interpolate p fun k => x (gridPoint p k)) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous x.continuous) (ε / 4) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m + 1, fun p hp => ?_⟩
  have hp0 : 0 < p := (Nat.succ_pos m).trans_le hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  obtain ⟨j, hj, h1⟩ := exists_norm_sub_interpolate_le hp0 x
  rw [dist_comm, dist_eq_norm]
  refine h1.trans_lt ?_
  have h2 : osc (gridPoint p j) (gridPoint p (j + 1)) x ≤ ε / 4 := by
    refine osc_le (monotone_gridPoint p (Nat.le_succ j)) (by positivity) fun u hu1 hu2 => ?_
    rw [← Real.dist_eq]
    refine (h ?_).le
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hu1))]
    rw [← Subtype.coe_le_coe, coe_gridPoint hj] at hu2
    rw [coe_gridPoint hj.le]
    have h3 : 1 / (p : ℝ) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp)
    have h4 : ((j + 1 : ℕ) : ℝ) / p - j / p = 1 / p := by
      push_cast
      ring
    linarith
  linarith

end Interpolation

section Criterion

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {Q : Measure Ω'} [IsProbabilityMeasure Q] {X : ℕ → Ω → Path}
  {Z : Ω' → Path}

omit [IsProbabilityMeasure μ] in
theorem aemeasurable_values {X : Ω → Path} (hX : AEMeasurable X μ) {ι : Type*} (t : ι → I) :
    AEMeasurable (fun ω k => X ω (t k)) μ := by
  have h1 : Measurable fun (x : Path) (k : ι) => x (t k) :=
    Measurable.of_eval fun k => (continuous_eval_const (t k)).measurable
  exact h1.comp_aemeasurable hX




theorem tendstoInDistribution_of_osc (hX : ∀ n, AEMeasurable (X n) μ) (hZ : AEMeasurable Z Q)
    (hfin : ∀ (p : ℕ) (t : Fin p → I) (G : (Fin p → ℝ) →ᵇ ℝ),
      Tendsto (fun n => ∫ ω, G (fun k => X n ω (t k)) ∂μ) atTop
        (𝓝 (∫ ω, G (fun k => Z ω (t k)) ∂Q)))
    (hosc : ∀ ε : ℝ, 0 < ε → ∃ p₀, ∀ p ≥ p₀, ∀ᶠ n in atTop, μ.real {ω | ∃ j < p,
      ε ≤ osc (gridPoint p j) (gridPoint p (j + 1)) (X n ω)} ≤ ε) :
    TendstoInDistribution X atTop Z (fun _ => μ) Q := by
  refine BergerCorollary.tendstoInDistribution_of_forall_approx hX hZ fun ε hε => ?_
  obtain ⟨p₀, hp₀⟩ := hosc (ε / 2) (by positivity)
  have hZm (p : ℕ) : AEMeasurable (fun ω => interpolate p fun k => Z ω (gridPoint p k)) Q :=
    (continuous_interpolate p).measurable.comp_aemeasurable (aemeasurable_values hZ _)
  have h1 : TendstoInMeasure Q (fun p ω => interpolate p fun k => Z ω (gridPoint p k)) atTop Z :=
    tendstoInMeasure_of_tendsto_ae (fun p => (hZm p).aestronglyMeasurable)
      (ae_of_all _ fun ω => tendsto_interpolate (Z ω))
  rw [tendstoInMeasure_iff_measureReal_norm] at h1
  obtain ⟨p, ⟨hp, hp1⟩, hp0⟩ := (((h1 ε hε).eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop p₀) |>.and (eventually_gt_atTop 0)).exists
  refine ⟨fun n ω => interpolate p fun k => X n ω (gridPoint p k),
    fun ω => interpolate p fun k => Z ω (gridPoint p k), ?_, ?_, hp.le⟩
  · have h2 : TendstoInDistribution (fun n ω (k : Fin (p + 1)) => X n ω (gridPoint p k)) atTop
        (fun ω k => Z ω (gridPoint p k)) (fun _ => μ) Q :=
      (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
        (fun n => aemeasurable_values (hX n) _) (aemeasurable_values hZ _)).2
          fun G => hfin (p + 1) (fun k => gridPoint p k) G
    exact h2.continuous_comp (g := interpolate p) (continuous_interpolate p)
  · filter_upwards [hp₀ p hp1] with n hn
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans (hn.trans (by linarith))
    obtain ⟨j, hj, h2⟩ := exists_norm_sub_interpolate_le hp0 (X n ω)
    refine ⟨j, hj, ?_⟩
    have h3 : ε ≤ ‖X n ω - interpolate p fun k => X n ω (gridPoint p k)‖ := hω
    linarith



theorem measureReal_exists_osc_le {X : Ω → Path} {p : ℕ} {C ε : ℝ} (hε : 0 < ε)
    (h : ∀ j < p, Integrable (fun ω => osc (gridPoint p j) (gridPoint p (j + 1)) (X ω) ^ 4) μ ∧
      ∫ ω, osc (gridPoint p j) (gridPoint p (j + 1)) (X ω) ^ 4 ∂μ ≤ C) :
    μ.real {ω | ∃ j < p, ε ≤ osc (gridPoint p j) (gridPoint p (j + 1)) (X ω)} ≤
      p * C / ε ^ 4 := by
  have h1 : {ω | ∃ j < p, ε ≤ osc (gridPoint p j) (gridPoint p (j + 1)) (X ω)} =
      ⋃ j ∈ Finset.range p, {ω | ε ≤ osc (gridPoint p j) (gridPoint p (j + 1)) (X ω)} := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, exists_prop]
  rw [h1]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => C / ε ^ 4) fun j hj => ?_).trans (le_of_eq ?_)
  · obtain ⟨h2, h3⟩ := h j (Finset.mem_range.1 hj)
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ h3
    refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => pow_nonneg (osc_nonneg _ _ _) 4) h2 (ε ^ 4))
    refine mul_le_mul_of_nonneg_left (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _))
      (by positivity)
    exact pow_le_pow_left₀ hε.le hω 4
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc]

end Criterion

end CovarianceLoss.QuantilePosterior
