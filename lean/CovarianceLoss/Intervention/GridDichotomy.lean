import CovarianceLoss.Intervention.PowerSchedule
import CovarianceLoss.Intervention.SingularTerminal
















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open scoped ENNReal Topology

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ} {a : ℝ}

 
theorem tendsto_exponent_of_not_summable (ha : 0 < a) (hJ : Monotone J)
    (hs : ¬ Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) : Tendsto J atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone hJ fun b => ?_
  by_contra h
  push Not at h
  refine hs ?_
  have h1 : Summable fun i : ℕ => ((a + i + 1) ^ 2)⁻¹ := by
    refine summable_of_sum_range_le (c := a⁻¹) (fun i => by positivity) fun n => ?_
    exact (sum_inv_sq_le ha n).trans (sub_le_self _ (by positivity))
  refine (h1.mul_left (2 ^ b)).of_nonneg_of_le (fun i => inv_nonneg.2
    (mul_nonneg (cellWidth_pos J i).le (sq_nonneg _))) fun i => ?_
  rw [cellWidth, mul_inv, inv_inv]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (h i).le) (by positivity)

 
theorem isProbabilityMeasure_restrict_Ico (k : ℤ) :
    IsProbabilityMeasure (volume.restrict (Set.Ico (k : ℝ) (k + 1))) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩

omit [IsProbabilityMeasure Q₀] in
 
theorem restrict_Ico_cell (hQ : volume ≪ Q₀) (hJ : Monotone J) (i : ℕ) (y : ℝ) :
    (volume.restrict (Set.Ico (⌊y⌋ : ℝ) (⌊y⌋ + 1))).real ((dyadicGrid hQ hJ).cell i y) =
      cellWidth J i := by
  have hc : (dyadicGrid hQ hJ).cell i y =
      Set.Ico ((dyadicIndex (J i) y : ℝ) * (2 ^ J i)⁻¹)
        (((dyadicIndex (J i) y : ℝ) + 1) * (2 ^ J i)⁻¹) := preimage_dyadicIndex _ _
  have h0 : (dyadicGrid hQ hJ).cell i y ⊆ Set.Ico (⌊y⌋ : ℝ) (⌊y⌋ + 1) := by
    intro z hz
    have h1 : dyadicIndex 0 z = dyadicIndex 0 y := dyadicIndex_eq_of_le (Nat.zero_le (J i)) hz
    simp only [dyadicIndex, pow_zero, one_mul] at h1
    exact ⟨h1 ▸ Int.floor_le z, h1 ▸ Int.lt_floor_add_one z⟩
  rw [measureReal_restrict_apply' measurableSet_Ico, Set.inter_eq_left.2 h0, hc, Measure.real,
    Real.volume_Ico, add_mul, one_mul, add_sub_cancel_left,
    ENNReal.toReal_ofReal (by positivity), cellWidth]



theorem ae_exists_tendsto_width_div (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume) (hJ : Monotone J)
    (hJ' : Tendsto J atTop atTop) :
    ∀ᵐ y ∂Q₀, ∃ l : ℝ, 0 < l ∧ Tendsto
      (fun i => cellWidth J i / Q₀.real ((dyadicGrid hQ hJ).cell i y)) atTop (𝓝 l) := by
  set P : ℤ → Measure ℝ := fun k => volume.restrict (Set.Ico (k : ℝ) (k + 1)) with hP
  have hp (k : ℤ) : IsProbabilityMeasure (P k) := isProbabilityMeasure_restrict_Ico k
  have hac (k : ℤ) : P k ≪ Q₀ := Measure.restrict_le_self.absolutelyContinuous.trans hQ
  have h1 : ∀ᵐ y ∂Q₀, ∀ k : ℤ, Tendsto (fun i => (dyadicGrid hQ hJ).cellRatio (P k) i y) atTop
      (𝓝 ((P k).rnDeriv Q₀ y).toReal) := ae_all_iff.2 fun k =>
    (dyadicGrid hQ hJ).ae_tendsto_cellRatio (hac k) (borel_le_cellFiltration hQ hJ hJ')
  have h2 : ∀ᵐ y ∂Q₀, ∀ k : ℤ, y ∈ Set.Ico (k : ℝ) (k + 1) → 0 < (P k).rnDeriv Q₀ y :=
    hQ'.ae_le (ae_all_iff.2 fun k =>
      (ae_restrict_iff' measurableSet_Ico).1 (Measure.rnDeriv_pos (hac k)))
  have h3 : ∀ᵐ y ∂Q₀, ∀ k : ℤ, (P k).rnDeriv Q₀ y < ∞ :=
    ae_all_iff.2 fun k => Measure.rnDeriv_lt_top _ _
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  refine ⟨((P ⌊y⌋).rnDeriv Q₀ y).toReal, ENNReal.toReal_pos
    (hy2 ⌊y⌋ ⟨Int.floor_le y, Int.lt_floor_add_one y⟩).ne' (hy3 ⌊y⌋).ne, ?_⟩
  refine (hy1 ⌊y⌋).congr fun i => ?_
  rw [RefiningPartition.cellRatio, hP, restrict_Ico_cell]



theorem ae_not_summable_dyadicGrid (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) (hs : ¬ Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) :
    ∀ᵐ y ∂Q₀, ¬ Summable fun i : ℕ =>
      ((a + i + 1) ^ 2 * Q₀.real ((dyadicGrid hQ hJ).cell i y))⁻¹ := by
  filter_upwards [ae_exists_tendsto_width_div hQ hQ' hJ
    (tendsto_exponent_of_not_summable ha hJ hs)] with y ⟨l, hl, hy⟩ h
  refine hs (Summable.of_norm_bounded_eventually_nat (h.mul_left (2 / l)) ?_)
  filter_upwards [hy.eventually_const_lt (half_lt_self hl)] with i hi
  have hw := cellWidth_pos J i
  have hq := (dyadicGrid hQ hJ).cell_real_pos i y
  rw [lt_div_iff₀ hq] at hi
  rw [Real.norm_of_nonneg (inv_nonneg.2 (mul_nonneg hw.le (sq_nonneg _)))]
  have h1 : 2 / l * ((a + i + 1) ^ 2 * Q₀.real ((dyadicGrid hQ hJ).cell i y))⁻¹ =
      (l / 2 * Q₀.real ((dyadicGrid hQ hJ).cell i y) * (a + i + 1) ^ 2)⁻¹ := by
    rw [mul_inv, mul_inv, mul_inv, inv_div]
    ring
  rw [h1]
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hi.le (sq_nonneg _))




theorem refining_grid_terminal_singular (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) (hs : ¬ Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) (n : ℕ)
    (x : Fin n → ℝ) :
    ∀ᵐ ω ∂(continuation (((dyadicGrid hQ hJ).rule ha).future n) x),
      let Q := (((dyadicGrid hQ hJ).rule ha).occupation (joinedPath x ω) : Measure ℝ)
      Q ⟂ₘ volume ∧
        ∀ k, tvDist (((dyadicGrid hQ hJ).rule ha).future n k (withStart x k ω)) Q / 2 = 1 := by
  filter_upwards [((dyadicGrid hQ hJ).rule ha).occupation_eq_posteriorMean ha n x,
    (dyadicGrid hQ hJ).ae_posteriorMean_mutuallySingular ha n x
      (ae_not_summable_dyadicGrid ha hQ hQ' hJ hs)] with ω h1 h2
  simp only [h1]
  refine ⟨h2.mono_ac .rfl hQ, fun k => ?_⟩
  have h3 : ((dyadicGrid hQ hJ).rule ha).future n k (withStart x k ω) ≪ Q₀ := by
    rw [(dyadicGrid hQ hJ).future_eq_withDensity ha]
    exact withDensity_absolutelyContinuous _ _
  rw [tvDist_of_mutuallySingular (h2.symm.mono_ac h3 .rfl), probReal_univ, probReal_univ]
  norm_num




theorem refining_grid_terminal_density_iff (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) (n : ℕ) (x : Fin n → ℝ) :
    (∀ᵐ ω ∂(continuation (((dyadicGrid hQ hJ).rule ha).future n) x),
      (((dyadicGrid hQ hJ).rule ha).occupation (joinedPath x ω) : Measure ℝ) ≪ volume) ↔
        Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹ := by
  refine ⟨fun h => ?_, fun hs => ?_⟩
  · by_contra hs
    obtain ⟨ω, h1, h2⟩ := (h.and (refining_grid_terminal_singular ha hQ hQ' hJ hs n x)).exists
    exact IsProbabilityMeasure.ne_zero _
      (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular h1 h2.1)
  · filter_upwards [refining_grid_terminal_density ha hQ hQ' hJ hs n x] with ω hω
    rw [hω.1]
    exact hω.2.2.1

 
theorem PowerLaw.not_summable_cellWidth {γ c C : ℝ} (h : PowerLaw J γ c C) (hγ : 1 ≤ γ)
    (ha : 0 < a) : ¬ Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹ := by
  intro hs
  have h0 : ¬ Summable fun i : ℕ => ((i : ℝ) + 1)⁻¹ := fun h1 =>
    Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 (h1.congr fun i => by push_cast; rfl))
  have hC : 0 < C := by
    have h1 := (cellWidth_pos J 0).trans_le (h 0).2
    simpa using h1
  refine h0 ((hs.mul_left (C * (a + 1) ^ 2)).of_nonneg_of_le (fun i => by positivity) fun i => ?_)
  have hi : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hi0 : (0 : ℝ) < (i : ℝ) + 1 := by linarith
  have hw := cellWidth_pos J i
  have h1 : cellWidth J i ≤ C * ((i : ℝ) + 1)⁻¹ := by
    refine (h i).2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hi (by linarith)
  have h2 : (a + i + 1) ^ 2 ≤ ((a + 1) * ((i : ℝ) + 1)) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  rw [← div_eq_mul_inv, le_div_iff₀ (mul_pos hw (by positivity)), inv_mul_le_iff₀ hi0]
  calc cellWidth J i * (a + i + 1) ^ 2
      ≤ C * ((i : ℝ) + 1)⁻¹ * ((a + 1) * ((i : ℝ) + 1)) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ((i : ℝ) + 1) * (C * (a + 1) ^ 2) := by field_simp



theorem refining_grid_terminal_powerLaw_iff (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) {γ c C : ℝ} (hp : PowerLaw J γ c C) (hc : 0 < c) (n : ℕ) (x : Fin n → ℝ) :
    (∀ᵐ ω ∂(continuation (((dyadicGrid hQ hJ).rule ha).future n) x),
      (((dyadicGrid hQ hJ).rule ha).occupation (joinedPath x ω) : Measure ℝ) ≪ volume) ↔
        γ < 1 := by
  rw [refining_grid_terminal_density_iff ha hQ hQ' hJ]
  refine ⟨fun h => ?_, fun hγ => hp.summable_cellWidth hc hγ ha⟩
  by_contra hγ
  exact hp.not_summable_cellWidth (not_lt.1 hγ) ha h

end CovarianceLoss.Intervention
