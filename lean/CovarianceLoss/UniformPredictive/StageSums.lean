import CovarianceLoss.UniformPredictive.StageMoments















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Finset

section Cells

variable {K J i : ℕ}

theorem cell_length (L l i : ℕ) :
    ((((l + 1) * 2 ^ i : ℕ) : ℝ) - ((l * 2 ^ i : ℕ) : ℝ)) / L = cellMass L i := by
  rw [cellMass]
  push_cast
  ring

theorem levels_eq (hi : i ≤ J) : K * 2 ^ (J - i) * 2 ^ i = K * 2 ^ J := by
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

theorem cell_le (hi : i ≤ J) {l : ℕ} (hl : l < K * 2 ^ (J - i)) :
    (l + 1) * 2 ^ i ≤ K * 2 ^ J :=
  (Nat.mul_le_mul_right _ hl).trans (levels_eq hi).le

theorem cells_mul_mass (hK : 0 < K) (hi : i ≤ J) :
    ((K * 2 ^ (J - i) : ℕ) : ℝ) * cellMass (K * 2 ^ J) i = 1 := by
  have h1 : ((K * 2 ^ J : ℕ) : ℝ) = ((K * 2 ^ (J - i) : ℕ) : ℝ) * 2 ^ i := by
    rw [← levels_eq (K := K) hi]
    push_cast
    ring
  have h2 : ((K * 2 ^ J : ℕ) : ℝ) ≠ 0 := by positivity
  rw [cellMass, mul_div_assoc', ← h1, div_self h2]

end Cells

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {K J N : ℕ} {γ β : ℕ → ℝ} {h q : ℕ → ℕ → Ω → ℝ} {S r : ℝ}

 
noncomputable def stagePower (K J N : ℕ) (β : ℕ → ℝ) (h q : ℕ → ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  ∑ l ∈ range (K * 2 ^ (J - i)), weightedSum (stageWeight (K * 2 ^ J) β i)
    (fun k ω => h k ((l + 1) * 2 ^ i) ω - h k (l * 2 ^ i) ω)
      (fun k ω => q k ((l + 1) * 2 ^ i) ω - q k (l * 2 ^ i) ω) N ω ^ 4

 
noncomputable def entryPower (K J N : ℕ) (β : ℕ → ℝ) (h q : ℕ → ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  ∑ l ∈ range (K * 2 ^ (J - (i + 1))), cellTerm (range N) (fun k m => h k m ω) (fun k m => q k m ω)
    (fun k => stageWeight (K * 2 ^ J) β (i + 1) k - stageWeight (K * 2 ^ J) β i k) (i + 1) l ^ 4

theorem stagePower_nonneg (i : ℕ) (ω : Ω) : 0 ≤ stagePower K J N β h q i ω :=
  sum_nonneg fun _ _ => by positivity

theorem entryPower_nonneg (i : ℕ) (ω : Ω) : 0 ≤ entryPower K J N β h q i ω :=
  sum_nonneg fun _ _ => by positivity

namespace LevelField

variable [IsProbabilityMeasure μ] (H : LevelField μ ℱ (K * 2 ^ J) γ h q)

include H

 
theorem integral_stagePower_le (hK : 0 < K) (hr : ∀ k, ∑ j ∈ range k, γ j ^ 2 ≤ r) (hS : 1 ≤ S)
    (hβ : ∀ k, 0 ≤ β k) (hβS : ∑ k ∈ range N, β k ^ 2 ≤ S) {i : ℕ} (hi : i ≤ J) :
    Integrable (stagePower K J N β h q i) μ ∧ ∫ ω, stagePower K J N β h q i ω ∂μ ≤
      S ^ 2 * (22 * cellMass (K * 2 ^ J) i + 64 * r) := by
  have hle (l : ℕ) : l * 2 ^ i ≤ (l + 1) * 2 ^ i := Nat.mul_le_mul_right _ l.le_succ
  have h1 (l : ℕ) := (H.cell (hle l)).integrable_weightedSum_pow (μ := μ)
    (stageWeight (K * 2 ^ J) β i) N 4
  refine ⟨integrable_finsetSum _ fun l _ => h1 l, ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, p = cellMass (K * 2 ^ J) i := ⟨_, rfl⟩
  have h2 (l : ℕ) (hl : l < K * 2 ^ (J - i)) := H.integral_incr_pow_four_le (hle l)
    (cell_le hi hl) hr hS (w := stageWeight (K * 2 ^ J) β i) (N := N)
    (fun k _ => ⟨stageWeight_nonneg (hβ k), by
      rw [cell_length]
      exact stageWeight_le⟩)
    ((sum_le_sum fun k _ => stageWeight_sq_le).trans hβS)
  simp only [cell_length, ← hp] at h2
  simp only [stagePower]
  rw [integral_finsetSum _ fun l _ => h1 l]
  refine (sum_le_sum fun l hl => h2 l (mem_range.1 hl)).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  have h3 := cells_mul_mass hK hi
  rw [← hp] at h3
  rw [← hp]
  calc ((K * 2 ^ (J - i) : ℕ) : ℝ) * (S ^ 2 * (22 * p ^ 2 + 64 * r * p)) =
        ((K * 2 ^ (J - i) : ℕ) : ℝ) * p * (S ^ 2 * (22 * p + 64 * r)) := by ring
    _ = _ := by rw [h3, one_mul]

 
theorem integral_cellTerm_pow_four_le (hK : 0 < K) (hγ : ∀ k, 0 ≤ γ k)
    (hr : ∀ k, ∑ j ∈ range k, γ j ^ 2 ≤ r) (hr0 : 0 < r) (hr1 : r ≤ 1) (hS : 1 ≤ S)
    (hβ : ∀ k, 0 ≤ β k) (hβS : ∑ k ∈ range N, β k ^ 2 ≤ S) {i : ℕ} (hi : i + 1 ≤ J) {l : ℕ}
    (hl : l < K * 2 ^ (J - (i + 1))) {p : ℝ} (hp : p = cellMass (K * 2 ^ J) (i + 1)) :
    Integrable (fun ω => cellTerm (range N) (fun k m => h k m ω) (fun k m => q k m ω)
      (fun k => stageWeight (K * 2 ^ J) β (i + 1) k - stageWeight (K * 2 ^ J) β i k)
        (i + 1) l ^ 4) μ ∧
    ∫ ω, cellTerm (range N) (fun k m => h k m ω) (fun k m => q k m ω)
      (fun k => stageWeight (K * 2 ^ J) β (i + 1) k - stageWeight (K * 2 ^ J) β i k)
        (i + 1) l ^ 4 ∂μ ≤
      8 * (S ^ 2 * (22 * p ^ 2 + 64 * r * p) +
        4 / p ^ 2 * (8 * S ^ 4 * (p ^ 4 + 86 * r ^ 2 * p))) := by
  have hL : 0 < K * 2 ^ J := Nat.mul_pos hK (by positivity)
  have hle : l * 2 ^ (i + 1) ≤ (l + 1) * 2 ^ (i + 1) := Nat.mul_le_mul_right _ l.le_succ
  have hC := H.cell hle
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, v = fun k => stageWeight (K * 2 ^ J) β (i + 1) k -
    stageWeight (K * 2 ^ J) β i k := ⟨_, rfl⟩
  have hvk (k : ℕ) : 0 ≤ v k ∧ v k ≤ √p ∧ v k ^ 2 ≤ β k ^ 2 ∧
      v k * √(cellMass (K * 2 ^ J) i) ≤ β k ^ 2 := by
    rw [hv, hp]
    exact stageWeight_succ_sub hL (hβ k)
  have hp0 : 0 < p := hp ▸ cellMass_pos hL _
  have hpi : cellMass (K * 2 ^ J) i = p / 2 := by
    rw [hp, cellMass_succ]
    ring
  have h1 := H.integral_incr_pow_four_le hle (cell_le hi hl) hr hS (w := v) (N := N)
    (fun k _ => ⟨(hvk k).1, by
      rw [cell_length, ← hp]
      exact (hvk k).2.1⟩)
    ((sum_le_sum fun k _ => (hvk k).2.2.1).trans hβS)
  obtain ⟨h2, h3⟩ := H.integral_drift_pow_four_le hle (cell_le hi hl) hγ hr hr0 hr1 hβS
  rw [cell_length, ← hp] at h1 h3
  have h4 := hC.integrable_weightedSum_pow (μ := μ) v N 4
  have h5 (ω : Ω) : cellTerm (range N) (fun k m => h k m ω) (fun k m => q k m ω) v (i + 1) l ^ 4 ≤
      8 * (weightedSum v (fun k ω => h k ((l + 1) * 2 ^ (i + 1)) ω - h k (l * 2 ^ (i + 1)) ω)
        (fun k ω => q k ((l + 1) * 2 ^ (i + 1)) ω - q k (l * 2 ^ (i + 1)) ω) N ω ^ 4 +
          4 / p ^ 2 * (∑ k ∈ range N, β k ^ 2 *
            (q k ((l + 1) * 2 ^ (i + 1)) ω - q k (l * 2 ^ (i + 1)) ω)) ^ 4) := by
    rw [cellTerm, levelSum_sub_eq]
    refine (add_pow_four_le _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
    · rw [← abs_pow, abs_of_nonneg (by positivity)]
    · obtain ⟨D, hD⟩ : ∃ D, D = ∑ k ∈ range N, v k *
        (q k ((l + 1) * 2 ^ (i + 1)) ω - q k (l * 2 ^ (i + 1)) ω) := ⟨_, rfl⟩
      obtain ⟨G, hG⟩ : ∃ G, G = ∑ k ∈ range N, β k ^ 2 *
        (q k ((l + 1) * 2 ^ (i + 1)) ω - q k (l * 2 ^ (i + 1)) ω) := ⟨_, rfl⟩
      rw [← hD, ← hG]
      have hD0 : 0 ≤ D := hD ▸ sum_nonneg fun k _ =>
        mul_nonneg (hvk k).1 (hC.mean_nonneg k ω)
      have h6 : D * √(p / 2) ≤ G := by
        rw [hD, hG, sum_mul]
        refine sum_le_sum fun k _ => ?_
        rw [mul_right_comm, ← hpi]
        exact mul_le_mul_of_nonneg_right (hvk k).2.2.2 (hC.mean_nonneg k ω)
      have h7 := pow_le_pow_left₀ (mul_nonneg hD0 (Real.sqrt_nonneg _)) h6 4
      have h8 : √(p / 2) ^ 4 = p ^ 2 / 4 := by
        calc √(p / 2) ^ 4 = (√(p / 2) ^ 2) ^ 2 := by ring
          _ = p ^ 2 / 4 := by
            rw [Real.sq_sqrt (by positivity)]
            ring
      rw [mul_pow, h8] at h7
      calc D ^ 4 = 4 / p ^ 2 * (D ^ 4 * (p ^ 2 / 4)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  have h6 := (h4.add (h2.const_mul (4 / p ^ 2))).const_mul 8
  have h7 (ω : Ω) : 0 ≤ cellTerm (range N) (fun k m => h k m ω) (fun k m => q k m ω) v
      (i + 1) l ^ 4 := by positivity
  have h8 : AEStronglyMeasurable (fun ω => cellTerm (range N) (fun k m => h k m ω)
      (fun k m => q k m ω) v (i + 1) l ^ 4) μ := by
    have h9 : (fun ω => cellTerm (range N) (fun k m => h k m ω) (fun k m => q k m ω) v
        (i + 1) l ^ 4) = fun ω => (|weightedSum v
          (fun k ω => h k ((l + 1) * 2 ^ (i + 1)) ω - h k (l * 2 ^ (i + 1)) ω)
            (fun k ω => q k ((l + 1) * 2 ^ (i + 1)) ω - q k (l * 2 ^ (i + 1)) ω) N ω| +
              ∑ k ∈ range N, v k *
                (q k ((l + 1) * 2 ^ (i + 1)) ω - q k (l * 2 ^ (i + 1)) ω)) ^ 4 := by
      funext ω
      rw [cellTerm, levelSum_sub_eq]
    rw [h9]
    exact ((((hC.stronglyMeasurable_weightedSum v N).mono (ℱ.le N)).norm.add
      (Finset.stronglyMeasurable_fun_sum (range N) fun k _ =>
        ((hC.mean_measurable k).mono (ℱ.le k)).const_mul (v k))).pow 4).aestronglyMeasurable
  rw [← hv]
  refine ⟨h6.mono' h8 (ae_of_all _ fun ω => ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (h7 ω)]
    exact h5 ω
  · refine (integral_mono_of_nonneg (ae_of_all _ h7) h6 (ae_of_all _ h5)).trans ?_
    have h9 := integral_add h4 (h2.const_mul (4 / p ^ 2))
    rw [integral_const_mul] at h9
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (h9.le.trans ?_) (by norm_num)
    exact add_le_add h1 (mul_le_mul_of_nonneg_left h3 (by positivity))

 
theorem integral_entryPower_le (hK : 0 < K) (hγ : ∀ k, 0 ≤ γ k)
    (hr : ∀ k, ∑ j ∈ range k, γ j ^ 2 ≤ r) (hr0 : 0 < r) (hr1 : r ≤ 1) (hS : 1 ≤ S)
    (hβ : ∀ k, 0 ≤ β k) (hβS : ∑ k ∈ range N, β k ^ 2 ≤ S) {i : ℕ} (hi : i + 1 ≤ J) :
    Integrable (entryPower K J N β h q i) μ ∧ ∫ ω, entryPower K J N β h q i ω ∂μ ≤
      S ^ 4 * (432 * cellMass (K * 2 ^ J) (i + 1) + 512 * r +
        22016 * (r ^ 2 / cellMass (K * 2 ^ J) (i + 1) ^ 2)) := by
  obtain ⟨p, hp⟩ : ∃ p, p = cellMass (K * 2 ^ J) (i + 1) := ⟨_, rfl⟩
  have hp0 : 0 < p := hp ▸ cellMass_pos (Nat.mul_pos hK (by positivity)) _
  have h1 (l : ℕ) (hl : l ∈ range (K * 2 ^ (J - (i + 1)))) :=
    H.integral_cellTerm_pow_four_le hK hγ hr hr0 hr1 hS hβ hβS hi (mem_range.1 hl) hp
  refine ⟨integrable_finsetSum _ fun l hl => (h1 l hl).1, ?_⟩
  simp only [entryPower]
  rw [integral_finsetSum _ fun l hl => (h1 l hl).1]
  refine (sum_le_sum fun l hl => (h1 l hl).2).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← hp]
  have h3 := cells_mul_mass (K := K) hK hi
  rw [← hp] at h3
  have h4 : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ hS (by norm_num)
  calc ((K * 2 ^ (J - (i + 1)) : ℕ) : ℝ) * (8 * (S ^ 2 * (22 * p ^ 2 + 64 * r * p) +
        4 / p ^ 2 * (8 * S ^ 4 * (p ^ 4 + 86 * r ^ 2 * p)))) =
        ((K * 2 ^ (J - (i + 1)) : ℕ) : ℝ) * p * (S ^ 2 * (176 * p + 512 * r) +
          S ^ 4 * (256 * p + 22016 * (r ^ 2 / p ^ 2))) := by
        field_simp
        ring
    _ = S ^ 2 * (176 * p + 512 * r) + S ^ 4 * (256 * p + 22016 * (r ^ 2 / p ^ 2)) := by
        rw [h3, one_mul]
    _ ≤ S ^ 4 * (176 * p + 512 * r) + S ^ 4 * (256 * p + 22016 * (r ^ 2 / p ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_right h4 (by positivity)) le_rfl
    _ = _ := by ring

end LevelField

end CovarianceLoss.UniformPredictive
