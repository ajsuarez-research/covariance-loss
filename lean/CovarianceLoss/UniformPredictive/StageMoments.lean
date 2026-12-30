import CovarianceLoss.UniformPredictive.LevelMoments

















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Finset

section Scalars

 
theorem sum_mul_pow_four_le {ι : Type*} (s : Finset ι) {b : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    (z : ι → ℝ) : (∑ i ∈ s, b i * z i) ^ 4 ≤ (∑ i ∈ s, b i) ^ 3 * ∑ i ∈ s, b i * z i ^ 4 := by
  have h1 := sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun i => b i * z i) (f := b)
    (g := fun i => b i * z i ^ 2) hb (fun i hi => mul_nonneg (hb i hi) (sq_nonneg _))
    fun i _ => le_of_eq (by ring)
  have h2 := sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun i => b i * z i ^ 2) (f := b)
    (g := fun i => b i * z i ^ 4) hb (fun i hi => mul_nonneg (hb i hi) (by positivity))
    fun i _ => le_of_eq (by ring)
  have hB : 0 ≤ ∑ i ∈ s, b i := sum_nonneg hb
  calc (∑ i ∈ s, b i * z i) ^ 4 = ((∑ i ∈ s, b i * z i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, b i) * ∑ i ∈ s, b i * z i ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ i ∈ s, b i) ^ 2 * (∑ i ∈ s, b i * z i ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, b i) ^ 2 * ((∑ i ∈ s, b i) * ∑ i ∈ s, b i * z i ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

theorem add_pow_four_le (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x + y),
    mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x + y)),
    mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x - y))]

end Scalars

section Weights

 
noncomputable def cellMass (L i : ℕ) : ℝ := 2 ^ i / L

theorem cellMass_pos {L : ℕ} (hL : 0 < L) (i : ℕ) : 0 < cellMass L i :=
  div_pos (by positivity) (Nat.cast_pos.2 hL)

theorem cellMass_succ (L i : ℕ) : cellMass L (i + 1) = 2 * cellMass L i := by
  rw [cellMass, cellMass, pow_succ]
  ring

 
noncomputable def stageWeight (L : ℕ) (β : ℕ → ℝ) (i k : ℕ) : ℝ :=
  if β k ^ 2 ≤ cellMass L i then β k else 0

variable {L : ℕ} {β : ℕ → ℝ} {i k : ℕ}

theorem stageWeight_nonneg (hβ : 0 ≤ β k) : 0 ≤ stageWeight L β i k := by
  unfold stageWeight
  split_ifs
  · exact hβ
  · exact le_rfl

theorem stageWeight_sq_le : stageWeight L β i k ^ 2 ≤ β k ^ 2 := by
  unfold stageWeight
  split_ifs
  · exact le_rfl
  · simpa using sq_nonneg (β k)

theorem stageWeight_le : stageWeight L β i k ≤ √(cellMass L i) := by
  unfold stageWeight
  split_ifs with h
  · exact Real.le_sqrt_of_sq_le h
  · exact Real.sqrt_nonneg _

theorem stageWeight_succ_sub (hL : 0 < L) (hβ : 0 ≤ β k) :
    0 ≤ stageWeight L β (i + 1) k - stageWeight L β i k ∧
      stageWeight L β (i + 1) k - stageWeight L β i k ≤ √(cellMass L (i + 1)) ∧
      (stageWeight L β (i + 1) k - stageWeight L β i k) ^ 2 ≤ β k ^ 2 ∧
      (stageWeight L β (i + 1) k - stageWeight L β i k) * √(cellMass L i) ≤ β k ^ 2 := by
  have h0 := cellMass_pos hL i
  have h1 : cellMass L i ≤ cellMass L (i + 1) := by
    rw [cellMass_succ]
    linarith
  by_cases h2 : β k ^ 2 ≤ cellMass L i
  · have h3 : β k ^ 2 ≤ cellMass L (i + 1) := h2.trans h1
    simp only [stageWeight, ite_eq_left h2, ite_eq_left h3, sub_self, le_refl, true_and, zero_mul]
    exact ⟨Real.sqrt_nonneg _, by simpa using sq_nonneg (β k), sq_nonneg _⟩
  · by_cases h3 : β k ^ 2 ≤ cellMass L (i + 1)
    · simp only [stageWeight, ite_eq_right h2, ite_eq_left h3, sub_zero]
      refine ⟨hβ, Real.le_sqrt_of_sq_le h3, le_rfl, ?_⟩
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨hβ, (not_le.1 h2).le⟩) hβ
    · simp only [stageWeight, ite_eq_right h2, ite_eq_right h3, sub_self, le_refl, true_and,
        zero_mul]
      exact ⟨Real.sqrt_nonneg _, by simpa using sq_nonneg (β k), sq_nonneg _⟩

theorem stageWeight_eq (h : β k ^ 2 ≤ cellMass L i) : stageWeight L β i k = β k :=
  ite_eq_left h

end Weights

namespace LevelField

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {L : ℕ} {γ : ℕ → ℝ} {h q : ℕ → ℕ → Ω → ℝ} {N : ℕ} {β : ℕ → ℝ} {S r : ℝ}
  (H : LevelField μ ℱ L γ h q) {m m' : ℕ}

omit [IsProbabilityMeasure μ] in
 
theorem levelSum_sub_eq (w : ℕ → ℝ) (m m' : ℕ) (ω : Ω) :
    levelSum (range N) (fun k m => h k m ω) (fun k m => q k m ω) w m' -
        levelSum (range N) (fun k m => h k m ω) (fun k m => q k m ω) w m =
      weightedSum w (fun k ω => h k m' ω - h k m ω) (fun k ω => q k m' ω - q k m ω) N ω := by
  simp only [levelSum, weightedSum]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

include H

 
theorem integral_incr_pow_four_le (hm : m ≤ m') (hm' : m' ≤ L)
    (hr : ∀ k, ∑ j ∈ range k, γ j ^ 2 ≤ r) (hS : 1 ≤ S) {w : ℕ → ℝ}
    (hw : ∀ k < N, 0 ≤ w k ∧ w k ≤ √(((m' : ℝ) - m) / L)) (hwS : ∑ k ∈ range N, w k ^ 2 ≤ S) :
    ∫ ω, weightedSum w (fun k ω => h k m' ω - h k m ω) (fun k ω => q k m' ω - q k m ω) N ω ^ 4 ∂μ ≤
      S ^ 2 * (22 * (((m' : ℝ) - m) / L) ^ 2 + 64 * r * (((m' : ℝ) - m) / L)) := by
  have h1 := (H.cell hm).integral_pow_four_le (H.integral_cell hm hm') (by linarith : 0 < S) hw hwS
    fun j => H.integral_sq_cell_sub_le hm hm' hr j
  have hp0 := mass_nonneg L hm
  rw [Real.sq_sqrt hp0] at h1
  refine h1.trans ?_
  have h2 : S * (((m' : ℝ) - m) / L) ^ 2 ≤ S ^ 2 * (((m' : ℝ) - m) / L) ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  nlinarith

 
theorem integral_drift_pow_four_le (hm : m ≤ m') (hm' : m' ≤ L) (hγ : ∀ k, 0 ≤ γ k)
    (hr : ∀ k, ∑ j ∈ range k, γ j ^ 2 ≤ r) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hβS : ∑ k ∈ range N, β k ^ 2 ≤ S) :
    Integrable (fun ω => (∑ k ∈ range N, β k ^ 2 * (q k m' ω - q k m ω)) ^ 4) μ ∧
    ∫ ω, (∑ k ∈ range N, β k ^ 2 * (q k m' ω - q k m ω)) ^ 4 ∂μ ≤
      8 * S ^ 4 * ((((m' : ℝ) - m) / L) ^ 4 + 86 * r ^ 2 * (((m' : ℝ) - m) / L)) := by
  have hC := H.cell hm
  have hp0 := mass_nonneg L hm
  have hS0 : 0 ≤ ∑ k ∈ range N, β k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hi (k : ℕ) : Integrable (fun ω => (q k m' ω - q k m ω) ^ 4) μ :=
    .of_bound (((hC.mean_measurable k).pow 4).mono (ℱ.le k)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hC.mean_nonneg k ω)]
        exact pow_le_one₀ (hC.mean_nonneg k ω) (hC.mean_le_one k ω))
  have h1 (ω : Ω) : (∑ k ∈ range N, β k ^ 2 * (q k m' ω - q k m ω)) ^ 4 ≤
      (∑ k ∈ range N, β k ^ 2) ^ 3 * ∑ k ∈ range N, β k ^ 2 * (q k m' ω - q k m ω) ^ 4 :=
    sum_mul_pow_four_le (range N) (fun _ _ => sq_nonneg _) _
  have h2 : Integrable (fun ω => (∑ k ∈ range N, β k ^ 2) ^ 3 *
      ∑ k ∈ range N, β k ^ 2 * (q k m' ω - q k m ω) ^ 4) μ :=
    (integrable_finsetSum _ fun k _ => (hi k).const_mul _).const_mul _
  have hm1 : AEStronglyMeasurable
      (fun ω => (∑ k ∈ range N, β k ^ 2 * (q k m' ω - q k m ω)) ^ 4) μ :=
    ((Finset.stronglyMeasurable_fun_sum _ fun k _ =>
      ((hC.mean_measurable k).mono (ℱ.le k)).const_mul (β k ^ 2)).pow 4).aestronglyMeasurable
  refine ⟨h2.mono' hm1 (ae_of_all _ fun ω => ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact h1 ω
  · obtain ⟨B, hB⟩ : ∃ B, B = 8 * ((((m' : ℝ) - m) / L) ^ 4 + 86 * r ^ 2 *
        (((m' : ℝ) - m) / L)) := ⟨_, rfl⟩
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity) h2
      (ae_of_all _ h1)).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (hi k).const_mul _]
    have h3 : ∑ k ∈ range N, ∫ ω, β k ^ 2 * (q k m' ω - q k m ω) ^ 4 ∂μ ≤
        (∑ k ∈ range N, β k ^ 2) * B := by
      rw [sum_mul]
      refine sum_le_sum fun k _ => ?_
      rw [integral_const_mul, hB]
      exact mul_le_mul_of_nonneg_left (H.integral_pow_four_cell_le hm hm' hγ hr hr0 hr1 k)
        (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left h3 (pow_nonneg hS0 3)).trans ?_
    calc (∑ k ∈ range N, β k ^ 2) ^ 3 * ((∑ k ∈ range N, β k ^ 2) * B) =
          (∑ k ∈ range N, β k ^ 2) ^ 4 * B := by ring
      _ ≤ S ^ 4 * B := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS0 hβS 4) hB0
      _ = _ := by rw [hB]; ring

end LevelField

end CovarianceLoss.UniformPredictive
