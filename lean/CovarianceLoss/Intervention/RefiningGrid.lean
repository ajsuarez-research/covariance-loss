import CovarianceLoss.Intervention.RefiningPartition
import CovarianceLoss.Intervention.ReversibleDrift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact









namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath
open scoped ENNReal Topology RealInnerProductSpace

universe u

namespace RefiningPartition

variable {E : Type u} [MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  (𝒜 : RefiningPartition Q₀ J) {a : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Φ : E → H} {B : ℝ} {w v : ℕ → ℝ}

omit [InnerProductSpace ℝ H] in


theorem movesAtMost (ha : 0 < a)
    (hw : ∀ i y z, 𝒜.index i y = 𝒜.index i z → ‖Φ z - Φ y‖ ≤ w i) :
    MovesAtMost (𝒜.rule ha) Φ w := fun n x y => by
  rw [rule_smoothing]
  have h1 : ∀ᵐ z ∂(𝒜.kernel n y), ‖‖Φ z - Φ y‖ ^ 2‖ ≤ w n ^ 2 := by
    filter_upwards [𝒜.ae_kernel n y] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw n y z hz.symm) 2
  have h2 := norm_integral_le_of_norm_le_const h1
  rw [probReal_univ, mul_one] at h2
  exact (le_abs_self _).trans h2





theorem norm_nextMean_displacement_le [CompleteSpace H] (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hw : ∀ i y z, 𝒜.index i y = 𝒜.index i z → ‖Φ z - Φ y‖ ≤ w i)
    {ψ M : E → ℝ} (hψ : Measurable ψ) {P : Measure E} [IsProbabilityMeasure P]
    (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (hM : Measurable M)
    (hMi : Integrable M P) (hv : ∀ i y z, 𝒜.index i y = 𝒜.index i z → |ψ z - ψ y| ≤ v i * M y)
    (n : ℕ) (x : Fin n → E) :
    ‖nextMean P ((𝒜.rule ha).displacement Φ) n x‖ ≤ w n * v n * ∫ y, M y ∂P := by
  refine norm_integral_drift_le (κ := 𝒜.kernel n) (𝒜.isReversible_kernel_base n) hΦ hB hψ hP hM hMi
    (fun y => ?_) fun y => ?_
  · filter_upwards [𝒜.ae_kernel n y] with z hz using hw n y z hz.symm
  · filter_upwards [𝒜.ae_kernel n y] with z hz
    exact ⟨hv n y z hz.symm, (abs_sub_comm _ _).trans_le (hv n z y hz)⟩

end RefiningPartition

 

section Dyadic

 
noncomputable def dyadicIndex (j : ℕ) (y : ℝ) : ℤ :=
  ⌊2 ^ j * y⌋

theorem measurable_dyadicIndex (j : ℕ) : Measurable (dyadicIndex j) :=
  Int.measurable_floor.comp (measurable_id.const_mul _)

 
theorem dyadicIndex_eq_of_le {i m : ℕ} (him : i ≤ m) {y z : ℝ}
    (h : dyadicIndex m y = dyadicIndex m z) : dyadicIndex i y = dyadicIndex i z := by
  have key {y z : ℝ} (h : dyadicIndex m y = dyadicIndex m z) :
      dyadicIndex i y ≤ dyadicIndex i z := by
    have h1 : (0 : ℝ) < 2 ^ (m - i) := by positivity
    have h2 (t : ℝ) : (2 : ℝ) ^ m * t = 2 ^ (m - i) * (2 ^ i * t) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel him]
    refine Int.le_floor.2 (le_of_mul_le_mul_left ?_ h1)
    have h3 : (2 : ℤ) ^ (m - i) * dyadicIndex i y ≤ dyadicIndex m y := by
      refine Int.le_floor.2 ?_
      rw [h2]
      push_cast
      exact mul_le_mul_of_nonneg_left (Int.floor_le _) h1.le
    rw [h] at h3
    have h4 := (Int.cast_le (R := ℝ)).2 h3
    push_cast at h4
    exact h4.trans ((Int.floor_le _).trans_eq (h2 z))
  exact le_antisymm (key h) (key h.symm)

 
theorem abs_sub_le_of_dyadicIndex_eq {j : ℕ} {y z : ℝ} (h : dyadicIndex j y = dyadicIndex j z) :
    |z - y| ≤ (2 ^ j)⁻¹ := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h.symm
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)] at h1
  rw [← one_div, le_div_iff₀' (by positivity)]
  exact h1.le

 
theorem preimage_dyadicIndex (j : ℕ) (k : ℤ) :
    dyadicIndex j ⁻¹' {k} = Set.Ico ((k : ℝ) * (2 ^ j)⁻¹) (((k : ℝ) + 1) * (2 ^ j)⁻¹) := by
  ext y
  have h : (0 : ℝ) < 2 ^ j := by positivity
  rw [Set.mem_preimage, Set.mem_singleton_iff, dyadicIndex, Int.floor_eq_iff, Set.mem_Ico,
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀' h, lt_div_iff₀' h]

theorem chargesCells_dyadicIndex {Q₀ : Measure ℝ} (hQ : volume ≪ Q₀) (j : ℕ) :
    ChargesCells Q₀ (dyadicIndex j) where
  measurable := measurable_dyadicIndex j
  ne_zero y h := by
    have h1 := hQ h
    rw [preimage_dyadicIndex, Real.volume_Ico, ENNReal.ofReal_eq_zero] at h1
    have h2 : (0 : ℝ) < (2 ^ j)⁻¹ := by positivity
    linarith

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ}




noncomputable def dyadicGrid (hQ : volume ≪ Q₀) (hJ : Monotone J) : RefiningPartition Q₀ ℤ where
  index i := dyadicIndex (J i)
  charges i := chargesCells_dyadicIndex hQ (J i)
  refines _ _ him _ _ h := dyadicIndex_eq_of_le (hJ him) h

 
noncomputable def cellWidth (J : ℕ → ℕ) (i : ℕ) : ℝ :=
  (2 ^ J i)⁻¹

theorem cellWidth_pos (J : ℕ → ℕ) (i : ℕ) : 0 < cellWidth J i :=
  inv_pos.2 (by positivity)

theorem cellWidth_le_one (J : ℕ → ℕ) (i : ℕ) : cellWidth J i ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

theorem antitone_cellWidth (hJ : Monotone J) : Antitone (cellWidth J) := fun _ _ h =>
  inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (hJ h))

omit [IsProbabilityMeasure Q₀] in
theorem abs_sub_le_cellWidth (hQ : volume ≪ Q₀) (hJ : Monotone J) (i : ℕ) (y z : ℝ)
    (h : (dyadicGrid hQ hJ).index i y = (dyadicGrid hQ hJ).index i z) :
    |z - y| ≤ cellWidth J i :=
  abs_sub_le_of_dyadicIndex_eq h

 
theorem tendsto_cellWidth_of_sum (hJ : Monotone J)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i) / √n) atTop (𝓝 0)) :
    Tendsto (cellWidth J) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => (cellWidth_pos J n).le) ?_
    (Mixture.tendsto_div_of_sqrt hs)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by exact_mod_cast hn), mul_comm]
  have h := card_nsmul_le_sum (range n) (cellWidth J) (cellWidth J n)
    fun i hi => antitone_cellWidth hJ (mem_range.1 hi).le
  rwa [card_range, nsmul_eq_mul] at h

variable {a : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : ℝ → H} {B L : ℝ}

omit [InnerProductSpace ℝ H] in
theorem lipschitz_nonneg (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) : 0 ≤ L := by
  have h := (norm_nonneg _).trans (hL 0 1)
  simpa using h

omit [InnerProductSpace ℝ H] [IsProbabilityMeasure Q₀] in
theorem norm_sub_le_cellWidth (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) (i : ℕ) (y z : ℝ)
    (h : (dyadicGrid hQ hJ).index i y = (dyadicGrid hQ hJ).index i z) :
    ‖Φ z - Φ y‖ ≤ L * cellWidth J i :=
  (hL y z).trans (mul_le_mul_of_nonneg_left (abs_sub_le_cellWidth hQ hJ i y z h)
    (lipschitz_nonneg hL))

omit [InnerProductSpace ℝ H] in
 
theorem movesAtMost_dyadicGrid (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|) :
    MovesAtMost ((dyadicGrid hQ hJ).rule ha) Φ fun i => L * cellWidth J i :=
  (dyadicGrid hQ hJ).movesAtMost ha (norm_sub_le_cellWidth hQ hJ hL)

variable [CompleteSpace H]

 
theorem featureLoss_dyadicGrid_le (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|)
    (n : ℕ) (x : Fin n → ℝ) : ((dyadicGrid hQ hJ).rule ha).featureLoss Φ n x ≤
      n * (L ^ 2 * cellWidth J n ^ 2) / (a + n + 1) := by
  rw [← mul_pow]
  refine (movesAtMost_dyadicGrid ha hQ hJ hL).featureLoss_le ha.le hΦ hB (fun i hi => ?_) x
  have hL0 := lipschitz_nonneg hL
  exact pow_le_pow_left₀ (mul_nonneg hL0 (cellWidth_pos J i).le)
    (mul_le_mul_of_nonneg_left (antitone_cellWidth hJ hi) hL0) 2

theorem tendsto_loss_bound (ha : 0 < a) (hw : Tendsto (cellWidth J) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => n * (L ^ 2 * cellWidth J n ^ 2) / (a + n + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => L ^ 2 * cellWidth J n ^ 2) atTop (𝓝 0) := by
    simpa using (hw.pow 2).const_mul (L ^ 2)
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
  rw [div_le_iff₀ (by positivity)]
  have h2 : 0 ≤ L ^ 2 * cellWidth J n ^ 2 := by positivity
  nlinarith

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]







theorem refining_grid_calibration (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i) / √n) atTop (𝓝 0))
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, √n *
      ‖∫ y, Φ y ∂(((dyadicGrid hQ hJ).rule ha).opinion n x) - empiricalMean Φ n x‖ ≤ ε) ∧
    (∀ (n : ℕ) (x : Fin n → ℝ), ((dyadicGrid hQ hJ).rule ha).featureLoss Φ n x ≤
      n * (L ^ 2 * cellWidth J n ^ 2) / (a + n + 1)) ∧
    Tendsto (fun n : ℕ => n * (L ^ 2 * cellWidth J n ^ 2) / (a + n + 1)) atTop (𝓝 0) ∧
    Calibrated ((dyadicGrid hQ hJ).rule ha) P Φ := by
  have hL0 := lipschitz_nonneg hL
  have hΦ : StronglyMeasurable Φ := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL0⟩) fun y z => by
    rw [dist_eq_norm, Real.dist_eq]
    exact hL z y).continuous.stronglyMeasurable
  have hw := tendsto_cellWidth_of_sum hJ hs
  have hm := movesAtMost_dyadicGrid ha hQ hJ hL
  have hnn (n : ℕ) : 0 ≤ L * cellWidth J n := mul_nonneg hL0 (cellWidth_pos J n).le
  have hs' : Tendsto (fun n : ℕ => (∑ i ∈ range n, L * cellWidth J i) / √n) atTop (𝓝 0) := by
    simpa only [← mul_sum, mul_div_assoc, mul_zero] using hs.const_mul L
  exact ⟨fun ε hε => hm.eventually_sqrt_centering_le ha.le hΦ hB hnn hs' hε,
    featureLoss_dyadicGrid_le ha hQ hJ hΦ hB hL, tendsto_loss_bound ha hw,
    hm.calibrated P ha hΦ hB hnn (by simpa using hw.const_mul L) hs'⟩

 
noncomputable def unitEnvelope (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup ((fun t => |f (x + t)|) '' Set.Icc (-1) 1)

theorem continuous_unitEnvelope {f : ℝ → ℝ} (hf : Continuous f) : Continuous (unitEnvelope f) :=
  isCompact_Icc.continuous_sSup (f := fun x t => |f (x + t)|)
    (hf.comp (continuous_fst.add continuous_snd)).abs

theorem abs_le_unitEnvelope {f : ℝ → ℝ} (hf : Continuous f) {x y : ℝ} (h : |y - x| ≤ 1) :
    |f y| ≤ unitEnvelope f x := by
  refine le_csSup (isCompact_Icc.image
    (hf.comp (continuous_const.add continuous_id)).abs).bddAbove ⟨y - x, abs_le.1 h, ?_⟩
  simp

 
theorem abs_sub_le_mul_unitEnvelope {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {w y z : ℝ} (hw : w ≤ 1)
    (h : |z - y| ≤ w) : |ψ z - ψ y| ≤ w * unitEnvelope (deriv ψ) y := by
  have hd := hψ.continuous_deriv le_rfl
  have h1 := (convex_uIcc y z).norm_image_sub_le_of_norm_deriv_le (f := ψ)
    (C := unitEnvelope (deriv ψ) y) (fun t _ => (hψ.differentiable one_ne_zero) t)
    (fun t ht => abs_le_unitEnvelope hd ((Set.abs_sub_left_of_mem_uIcc ht).trans (h.trans hw)))
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_comm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right h
    ((abs_nonneg _).trans (abs_le_unitEnvelope hd (x := y) (y := y) (by simp))))

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem norm_nextMean_dyadicGrid_le (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y)))
    (hM : Integrable (unitEnvelope (deriv ψ)) P) (n : ℕ) (x : Fin n → ℝ) :
    ‖nextMean P (((dyadicGrid hQ hJ).rule ha).displacement Φ) n x‖ ≤
      L * cellWidth J n ^ 2 * ∫ y, unitEnvelope (deriv ψ) y ∂P := by
  have h := (dyadicGrid hQ hJ).norm_nextMean_displacement_le ha hΦ hB
    (norm_sub_le_cellWidth hQ hJ hL) hψ.continuous.measurable hP
    (continuous_unitEnvelope (hψ.continuous_deriv le_rfl)).measurable hM
    (fun i y z h => abs_sub_le_mul_unitEnvelope hψ (cellWidth_le_one J i)
      (abs_sub_le_cellWidth hQ hJ i y z h)) n x
  rwa [mul_assoc L, ← sq] at h






theorem refining_grid_calibration_of_smooth_ratio (ha : 0 < a) (hQ : volume ≪ Q₀)
    (hJ : Monotone J) (hB : ∀ y, ‖Φ y‖ ≤ B) (hL : ∀ y z, ‖Φ z - Φ y‖ ≤ L * |z - y|)
    (hw : Tendsto (cellWidth J) atTop (𝓝 0))
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i ^ 2) / √n) atTop (𝓝 0))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P = Q₀.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y)))
    (hM : Integrable (unitEnvelope (deriv ψ)) P) :
    (∀ (n : ℕ) (x : Fin n → ℝ), ((dyadicGrid hQ hJ).rule ha).featureLoss Φ n x ≤
      n * (L ^ 2 * cellWidth J n ^ 2) / (a + n + 1)) ∧
    Tendsto (fun n : ℕ => n * (L ^ 2 * cellWidth J n ^ 2) / (a + n + 1)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ ω, ‖√n •
      (∫ y, Φ y ∂(((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P))
          atTop (𝓝 0) ∧
    Calibrated ((dyadicGrid hQ hJ).rule ha) P Φ := by
  have hL0 := lipschitz_nonneg hL
  have hΦ : StronglyMeasurable Φ := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL0⟩) fun y z => by
    rw [dist_eq_norm, Real.dist_eq]
    exact hL z y).continuous.stronglyMeasurable
  have hm := movesAtMost_dyadicGrid ha hQ hJ hL
  have hnn (n : ℕ) : 0 ≤ L * cellWidth J n := mul_nonneg hL0 (cellWidth_pos J n).le
  have hw' : Tendsto (fun n => L * cellWidth J n) atTop (𝓝 0) := by simpa using hw.const_mul L
  have hb := norm_nextMean_dyadicGrid_le ha hQ hJ hΦ hB hL hψ hP hM
  have hs' : Tendsto (fun n : ℕ => (∑ i ∈ range n,
      L * cellWidth J i ^ 2 * ∫ y, unitEnvelope (deriv ψ) y ∂P) / √n) atTop (𝓝 0) := by
    have h1 := (hs.const_mul L).mul_const (∫ y, unitEnvelope (deriv ψ) y ∂P)
    rw [mul_zero, zero_mul] at h1
    refine h1.congr fun n => ?_
    rw [← sum_mul, ← mul_sum]
    ring
  exact ⟨featureLoss_dyadicGrid_le ha hQ hJ hΦ hB hL, tendsto_loss_bound ha hw,
    hm.tendsto_integral_sq_centering P ha.le hΦ hB hnn hw' hb hs',
    hm.calibrated_of_drift P ha hΦ hB hnn hw' hb hs'⟩



theorem volume_absolutelyContinuous {q₀ : ℝ → ℝ} (hq : Measurable q₀) (h0 : ∀ y, 0 < q₀ y) :
    (volume : Measure ℝ) ≪ volume.withDensity fun y => ENNReal.ofReal (q₀ y) :=
  withDensity_absolutelyContinuous' hq.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun y => (ENNReal.ofReal_pos.2 (h0 y)).ne')

end Dyadic

end CovarianceLoss.Intervention
