import CovarianceLoss.UniformPredictive.LevelChaining
import CovarianceLoss.UniformPredictive.WeightedFourth
















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {L : ℕ}
  {γ : ℕ → ℝ} {h q : ℕ → ℕ → Ω → ℝ}



structure LevelField (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (L : ℕ) (γ : ℕ → ℝ)
    (h q : ℕ → ℕ → Ω → ℝ) : Prop where
  predicted : ∀ m, Predicted μ ℱ (fun k => h k m) (fun k => q k m)
  hit_mono : ∀ k ω, Monotone fun m => h k m ω
  mean_mono : ∀ k ω, Monotone fun m => q k m ω
  start : ∀ m ≤ L, ∀ᵐ ω ∂μ, q 0 m ω = m / L
  update : ∀ k m, ∀ᵐ ω ∂μ, q (k + 1) m ω = q k m ω + γ k * (h k m ω - q k m ω)

theorem mass_nonneg (L : ℕ) {m m' : ℕ} (hm : m ≤ m') : 0 ≤ ((m' : ℝ) - m) / L :=
  div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hm)) (Nat.cast_nonneg L)

namespace LevelField

variable (H : LevelField μ ℱ L γ h q) {m m' : ℕ}

include H

section Cell

variable [IsProbabilityMeasure μ]

 
theorem cell (hm : m ≤ m') :
    Predicted μ ℱ (fun k ω => h k m' ω - h k m ω) (fun k ω => q k m' ω - q k m ω) where
  hit_measurable k := ((H.predicted m').hit_measurable k).sub ((H.predicted m).hit_measurable k)
  mean_measurable k := ((H.predicted m').mean_measurable k).sub ((H.predicted m).mean_measurable k)
  hit_nonneg k ω := sub_nonneg.2 (H.hit_mono k ω hm)
  hit_le_one k ω := (sub_le_self _ ((H.predicted m).hit_nonneg k ω)).trans
    ((H.predicted m').hit_le_one k ω)
  mean_nonneg k ω := sub_nonneg.2 (H.mean_mono k ω hm)
  mean_le_one k ω := (sub_le_self _ ((H.predicted m).mean_nonneg k ω)).trans
    ((H.predicted m').mean_le_one k ω)
  condExp_hit k := by
    filter_upwards [condExp_sub ((H.predicted m').integrable_hit k)
      ((H.predicted m).integrable_hit k) (ℱ k), (H.predicted m').condExp_hit k,
      (H.predicted m).condExp_hit k] with ω h1 h2 h3
    refine h1.trans ?_
    rw [Pi.sub_apply, h2, h3]

omit [IsProbabilityMeasure μ] in
 
theorem ae_cell_eq (hm : m ≤ m') (hm' : m' ≤ L) (k : ℕ) : ∀ᵐ ω ∂μ, q k m' ω - q k m ω -
    ((m' : ℝ) - m) / L =
      weightedSum γ (fun k ω => h k m' ω - h k m ω) (fun k ω => q k m' ω - q k m ω) k ω := by
  induction k with
  | zero =>
    filter_upwards [H.start m' hm', H.start m (hm.trans hm')] with ω h1 h2
    rw [h1, h2, weightedSum, range_zero, sum_empty]
    ring
  | succ k ih =>
    filter_upwards [ih, H.update k m', H.update k m] with ω h1 h2 h3
    rw [weightedSum_succ, ← h1, h2, h3]
    ring

 
theorem integral_cell (hm : m ≤ m') (hm' : m' ≤ L) (k : ℕ) :
    ∫ ω, (q k m' ω - q k m ω) ∂μ = ((m' : ℝ) - m) / L := by
  have hC := H.cell hm
  induction k with
  | zero =>
    have h1 : ∫ ω, (q 0 m' ω - q 0 m ω) ∂μ = ∫ _, ((m' : ℝ) - m) / L ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [H.start m' hm', H.start m (hm.trans hm')] with ω h1 h2
      rw [h1, h2]
      ring
    rw [h1, integral_const, probReal_univ, one_smul]
  | succ k ih =>
    have h1 : ∫ ω, (h k m' ω - h k m ω) ∂μ = ∫ ω, (q k m' ω - q k m ω) ∂μ := by
      rw [← integral_condExp (ℱ.le k)]
      exact integral_congr_ae (hC.condExp_hit k)
    have h2 : ∫ ω, (q (k + 1) m' ω - q (k + 1) m ω) ∂μ = ∫ ω, ((q k m' ω - q k m ω) +
        γ k * ((h k m' ω - h k m ω) - (q k m' ω - q k m ω))) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [H.update k m', H.update k m] with ω h3 h4
      rw [h3, h4]
      ring
    have h3 := integral_add (hC.integrable_mean k)
      (((hC.integrable_hit k).sub (hC.integrable_mean k)).const_mul (γ k))
    have h4 := integral_sub (hC.integrable_hit k) (hC.integrable_mean k)
    rw [h2]
    refine h3.trans ?_
    rw [integral_const_mul]
    refine (congrArg (fun z => _ + γ k * z) h4).trans ?_
    rw [h1, sub_self, mul_zero, add_zero, ih]

end Cell

variable [IsProbabilityMeasure μ] {r : ℝ}

 
theorem integral_sq_cell_sub_le (hm : m ≤ m') (hm' : m' ≤ L)
    (hr : ∀ k, ∑ j ∈ range k, γ j ^ 2 ≤ r) (k : ℕ) :
    ∫ ω, (q k m' ω - q k m ω - ((m' : ℝ) - m) / L) ^ 2 ∂μ ≤ r * (((m' : ℝ) - m) / L) := by
  refine (integral_congr_ae ((H.ae_cell_eq hm hm' k).mono fun ω hω => ?_)).le.trans
    (((H.cell hm).integral_sq_le (H.integral_cell hm hm') γ k).trans
      (mul_le_mul_of_nonneg_right (hr k) (mass_nonneg L hm)))
  rw [hω]

 
theorem integral_pow_four_cell_le (hm : m ≤ m') (hm' : m' ≤ L) (hγ : ∀ k, 0 ≤ γ k)
    (hr : ∀ k, ∑ j ∈ range k, γ j ^ 2 ≤ r) (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ) :
    ∫ ω, (q k m' ω - q k m ω) ^ 4 ∂μ ≤
      8 * ((((m' : ℝ) - m) / L) ^ 4 + 86 * r ^ 2 * (((m' : ℝ) - m) / L)) := by
  have hC := H.cell hm
  obtain ⟨p, hp⟩ : ∃ p, p = ((m' : ℝ) - m) / L := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := hp ▸ mass_nonneg L hm
  have hp1 : p ≤ 1 := by
    rw [hp]
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg L)
    have h1 : (m' : ℝ) ≤ L := Nat.cast_le.2 hm'
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hγr (j : ℕ) : γ j ≤ √r := by
    refine Real.le_sqrt_of_sq_le ((single_le_sum (f := fun j => γ j ^ 2)
      (fun _ _ => sq_nonneg _) (self_mem_range_succ j)).trans (hr (j + 1)))
  have h1 := hC.integral_pow_four_le (H.integral_cell hm hm') (β := γ) (n := k) hr0
    (fun j _ => ⟨hγ j, hγr j⟩) (hr k) (fun j => H.integral_sq_cell_sub_le hm hm' hr j)
  rw [Real.sq_sqrt hr0.le, ← hp] at h1
  have h2 : ∫ ω, weightedSum γ (fun k ω => h k m' ω - h k m ω)
      (fun k ω => q k m' ω - q k m ω) k ω ^ 4 ∂μ ≤ 86 * r ^ 2 * p := by
    refine h1.trans ?_
    have h3 : r ^ 2 * p ^ 2 ≤ r ^ 2 * p :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg r)
    have h4 : r ^ 2 * r * p ≤ r ^ 2 * p :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg r) hr1) hp0
    nlinarith
  have hi := hC.integrable_weightedSum_pow (μ := μ) γ k 4
  calc ∫ ω, (q k m' ω - q k m ω) ^ 4 ∂μ ≤ ∫ ω, 8 * (p ^ 4 + weightedSum γ
        (fun k ω => h k m' ω - h k m ω) (fun k ω => q k m' ω - q k m ω) k ω ^ 4) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity)
          (((integrable_const _).add hi).const_mul 8)
          ((H.ae_cell_eq hm hm' k).mono fun ω hω => ?_)
        change (q k m' ω - q k m ω) ^ 4 ≤ 8 * (p ^ 4 + _ ^ 4)
        rw [← hω, ← hp]
        nlinarith [sq_nonneg (q k m' ω - q k m ω - 2 * p),
          sq_nonneg ((q k m' ω - q k m ω) ^ 2 - p ^ 2), sq_nonneg ((q k m' ω - q k m ω) - p),
          mul_nonneg (sq_nonneg (q k m' ω - q k m ω - 2 * p)) (sq_nonneg (q k m' ω - q k m ω))]
    _ = 8 * (p ^ 4 + ∫ ω, weightedSum γ (fun k ω => h k m' ω - h k m ω)
        (fun k ω => q k m' ω - q k m ω) k ω ^ 4 ∂μ) := by
        rw [integral_const_mul]
        have h3 := integral_add (integrable_const (μ := μ) (p ^ 4)) hi
        rw [integral_const, probReal_univ, one_smul] at h3
        exact congrArg _ h3
    _ ≤ 8 * (p ^ 4 + 86 * r ^ 2 * p) := by linarith
    _ = _ := by rw [hp]

end LevelField

end CovarianceLoss.UniformPredictive
