import CovarianceLoss.QuantilePosterior.Oscillation

















namespace CovarianceLoss.QuantilePosterior

open MeasureTheory ProbabilityTheory Filter Finset unitInterval
open CovarianceLoss.HilbertCoupling.QuantileProcess
open scoped Topology ENNReal

section Sums

variable {Ω : Type*} {h : ℕ → Ω → Path} {w : ℕ → ℝ}

 
noncomputable def partialSum (w : ℕ → ℝ) (h : ℕ → Ω → Path) (k : ℕ) (ω : Ω) : Path :=
  ∑ i ∈ range k, w i • (identityPath - h i ω)

theorem partialSum_apply (k : ℕ) (ω : Ω) (u : I) :
    partialSum w h k ω u = ∑ i ∈ range k, w i * ((u : ℝ) - h i ω u) := by
  simp only [partialSum, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rfl

theorem partialSum_eq_rankSum (k : ℕ) (ω : Ω) :
    partialSum w h k ω = rankSum (fun i : Fin k => w i) (fun i => h i) ω :=
  (Fin.sum_univ_eq_sum_range (fun i => w i • (identityPath - h i ω)) k).symm

theorem partialSum_add (a k : ℕ) (ω : Ω) : partialSum w h (a + k) ω =
    partialSum w h a ω + partialSum (fun i => w (a + i)) (fun i => h (a + i)) k ω :=
  sum_range_add _ a k

theorem summable_pow_four (hw : Summable fun i => w i ^ 2) : Summable fun i => w i ^ 4 := by
  refine Summable.of_nonneg_of_le (fun i => Even.pow_nonneg (by decide) _) (fun i => ?_)
    (hw.mul_right (∑' i, w i ^ 2))
  have h1 := mul_le_mul_of_nonneg_left (hw.le_tsum i fun j _ => sq_nonneg (w j)) (sq_nonneg (w i))
  exact le_trans (le_of_eq (by ring)) h1

end Sums

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : ℕ → Ω → Path} {w : ℕ → ℝ}
  {X : Ω → Path}

theorem RankPaths.shift (H : RankPaths h P) (a : ℕ) : RankPaths (fun i => h (a + i)) P :=
  H.precomp (add_right_injective a)

theorem RankPaths.fin (H : RankPaths h P) (k : ℕ) : RankPaths (fun i : Fin k => h i) P :=
  H.precomp Fin.val_injective

theorem RankPaths.measurable_partialSum (H : RankPaths h P) (w : ℕ → ℝ) (k : ℕ) :
    Measurable (partialSum w h k) :=
  Finset.measurable_sum _ fun i _ => (measurable_const.sub (H.measurable i)).const_smul (w i)

section Finite

variable [IsProbabilityMeasure P]

theorem RankPaths.integral_osc_partialSum_le (H : RankPaths h P) (w : ℕ → ℝ) (k : ℕ) {v u : I}
    (hvu : v ≤ u) : Integrable (fun ω => osc v u (partialSum w h k ω) ^ 4) P ∧
      ∫ ω, osc v u (partialSum w h k ω) ^ 4 ∂P ≤
        19200 * ((∑ i ∈ range k, w i ^ 2) ^ 2 * ((u : ℝ) - v) ^ 2 +
          (∑ i ∈ range k, w i ^ 4) * ((u : ℝ) - v)) := by
  have h1 := (H.fin k).integral_osc_le (fun i : Fin k => w i) hvu
  simp only [← partialSum_eq_rankSum] at h1
  rwa [Fin.sum_univ_eq_sum_range (fun i => w i ^ 2) k,
    Fin.sum_univ_eq_sum_range (fun i => w i ^ 4) k] at h1

theorem RankPaths.integral_norm_partialSum_le (H : RankPaths h P) (w : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω => ‖partialSum w h k ω‖ ^ 4) P ∧
      ∫ ω, ‖partialSum w h k ω‖ ^ 4 ∂P ≤ 38400 * (∑ i ∈ range k, w i ^ 2) ^ 2 := by
  have h1 := (H.fin k).integral_norm_pow_four_le (fun i : Fin k => w i)
  simp only [← partialSum_eq_rankSum] at h1
  rwa [Fin.sum_univ_eq_sum_range (fun i => w i ^ 2) k] at h1



theorem RankPaths.ae_exists_tendsto (H : RankPaths h P) (hw : Summable fun i => w i ^ 2) :
    ∀ᵐ ω ∂P, ∃ x, Tendsto (fun k => partialSum w h k ω) atTop (𝓝 x) := by
  have h1 (i k : ℕ) (ω : Ω) : partialSum w h (i + k) ω - partialSum w h i ω =
      partialSum (fun l => w (i + l)) (fun l => h (i + l)) k ω := by
    rw [partialSum_add, add_sub_cancel_left]
  have h2 (i j : ℕ) (hij : i ≤ j) :
      Integrable (fun ω => ‖partialSum w h j ω - partialSum w h i ω‖ ^ 4) P := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    simp only [h1]
    exact ((H.shift i).integral_norm_partialSum_le _ k).1
  have h3 := ae_cauchySeq_of_chain (μ := P) (S := partialSum w h)
    (G := fun k => ∑ i ∈ range k, w i ^ 2) (A := 38400) (V := ∑' i, w i ^ 2)
    (fun i j hij => sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hij)
      fun l _ _ => sq_nonneg (w l)) (by norm_num) (fun i j => ?_) (fun i j hij => ?_)
      hw.hasSum.tendsto_sum_nat
  · exact h3.mono fun ω hω => cauchySeq_tendsto_of_complete hω
  · rcases le_total i j with hij | hij
    · exact h2 i j hij
    · simpa only [norm_sub_rev] using h2 j i hij
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    simp only [h1, sum_range_add, add_sub_cancel_left]
    exact ((H.shift i).integral_norm_partialSum_le _ k).2

end Finite

 
def IsLimitSum (w : ℕ → ℝ) (h : ℕ → Ω → Path) (X : Ω → Path) (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun k => partialSum w h k ω) atTop (𝓝 (X ω))

theorem RankPaths.exists_isLimitSum [IsProbabilityMeasure P] (H : RankPaths h P)
    (hw : Summable fun i => w i ^ 2) : ∃ X : Ω → Path, Measurable X ∧ IsLimitSum w h X P :=
  measurable_limit_of_tendsto_metrizable_ae
    (fun k => (H.measurable_partialSum w k).aemeasurable) (H.ae_exists_tendsto hw)

namespace IsLimitSum

theorem aemeasurable (hX : IsLimitSum w h X P) (H : RankPaths h P) : AEMeasurable X P :=
  aemeasurable_of_tendsto_metrizable_ae atTop
    (fun k => (H.measurable_partialSum w k).aemeasurable) hX

 
theorem sub_partialSum (hX : IsLimitSum w h X P) (k : ℕ) :
    IsLimitSum (fun i => w (k + i)) (fun i => h (k + i)) (fun ω => X ω - partialSum w h k ω) P := by
  filter_upwards [hX] with ω hω
  have h1 : Tendsto (fun j => partialSum w h (k + j) ω) atTop (𝓝 (X ω)) := by
    simpa only [add_comm] using (tendsto_add_atTop_iff_nat k).2 hω
  refine (h1.sub_const (partialSum w h k ω)).congr fun j => ?_
  rw [partialSum_add, add_sub_cancel_left]

theorem const_smul (hX : IsLimitSum w h X P) (c : ℝ) :
    IsLimitSum (fun i => c * w i) h (fun ω => c • X ω) P := by
  filter_upwards [hX] with ω hω
  refine (hω.const_smul c).congr fun k => ?_
  rw [partialSum, partialSum, smul_sum]
  exact sum_congr rfl fun i _ => smul_smul _ _ _

variable [IsProbabilityMeasure P]

 
theorem integral_osc_le (hX : IsLimitSum w h X P) (H : RankPaths h P)
    (hw : Summable fun i => w i ^ 2) {v u : I} (hvu : v ≤ u) :
    Integrable (fun ω => osc v u (X ω) ^ 4) P ∧ ∫ ω, osc v u (X ω) ^ 4 ∂P ≤
      19200 * ((∑' i, w i ^ 2) ^ 2 * ((u : ℝ) - v) ^ 2 + (∑' i, w i ^ 4) * ((u : ℝ) - v)) := by
  refine integral_le_of_ae_tendsto (f := fun k ω => osc v u (partialSum w h k ω) ^ 4)
    (fun k ω => pow_nonneg (osc_nonneg _ _ _) 4) (fun k => (H.integral_osc_partialSum_le w k hvu).1)
    (fun k => (H.integral_osc_partialSum_le w k hvu).2) ?_ ?_
  · exact (((hw.hasSum.tendsto_sum_nat.pow 2).mul_const _).add
      ((summable_pow_four hw).hasSum.tendsto_sum_nat.mul_const _)).const_mul _
  · filter_upwards [hX] with ω hω
    exact (((continuous_osc v u).tendsto _).comp hω).pow 4

 
theorem integral_norm_le (hX : IsLimitSum w h X P) (H : RankPaths h P)
    (hw : Summable fun i => w i ^ 2) : Integrable (fun ω => ‖X ω‖ ^ 4) P ∧
      ∫ ω, ‖X ω‖ ^ 4 ∂P ≤ 38400 * (∑' i, w i ^ 2) ^ 2 := by
  refine integral_le_of_ae_tendsto (f := fun k ω => ‖partialSum w h k ω‖ ^ 4)
    (fun k ω => pow_nonneg (norm_nonneg _) 4) (fun k => (H.integral_norm_partialSum_le w k).1)
    (fun k => (H.integral_norm_partialSum_le w k).2) ?_ ?_
  · exact (hw.hasSum.tendsto_sum_nat.pow 2).const_mul _
  · filter_upwards [hX] with ω hω
    exact hω.norm.pow 4

 
theorem integral_norm_sub_partialSum_le (hX : IsLimitSum w h X P) (H : RankPaths h P)
    (hw : Summable fun i => w i ^ 2) (k : ℕ) :
    Integrable (fun ω => ‖X ω - partialSum w h k ω‖ ^ 4) P ∧
      ∫ ω, ‖X ω - partialSum w h k ω‖ ^ 4 ∂P ≤ 38400 * (∑' i, w (k + i) ^ 2) ^ 2 :=
  (hX.sub_partialSum k).integral_norm_le (H.shift k)
    (by simpa only [add_comm] using (summable_nat_add_iff k).2 hw)

end IsLimitSum

end CovarianceLoss.QuantilePosterior
