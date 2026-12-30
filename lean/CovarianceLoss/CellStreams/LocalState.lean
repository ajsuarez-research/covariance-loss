import CovarianceLoss.CellStreams.Realization
import CovarianceLoss.ContinuationLimit.RefreshSums
import CovarianceLoss.ContinuationLimit.WithinCellConsistency




















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit
open CovarianceLoss.SpectralCollapse
open scoped Topology ENNReal NNReal

universe u v

section Local

variable {E : Type u} [MeasurableSpace E]



noncomputable def localState (b c : ℝ) (S₀ : Measure E) (z : ℕ → E) : ℕ → Measure E
  | 0 => S₀
  | m + 1 => ENNReal.ofReal (1 - c / (b + m + 1)) • localState b c S₀ z m +
      ENNReal.ofReal (c / (b + m + 1)) • Measure.dirac (z m)

variable {b c : ℝ} {S₀ : Measure E} {z : ℕ → E}

theorem localState_succ (m : ℕ) : localState b c S₀ z (m + 1) =
    ENNReal.ofReal (1 - c / (b + m + 1)) • localState b c S₀ z m +
      ENNReal.ofReal (c / (b + m + 1)) • Measure.dirac (z m) := rfl

 
theorem gain_mem (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (m : ℕ) :
    0 ≤ c / (b + m + 1) ∧ c / (b + m + 1) ≤ 1 := by
  have h1 : (0 : ℝ) < b + m + 1 := by positivity
  exact ⟨by positivity, (div_le_one₀ h1).2 (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩

theorem isProbabilityMeasure_localState [IsProbabilityMeasure S₀] (hb : 0 < b) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (m : ℕ) : IsProbabilityMeasure (localState b c S₀ z m) := by
  induction m with
  | zero => assumption
  | succ m ih =>
    obtain ⟨h1, h2⟩ := gain_mem hb hc0 hc1 m
    refine ⟨?_⟩
    rw [localState_succ, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.2 h2) h1, sub_add_cancel,
      ENNReal.ofReal_one]

end Local

section Path

variable {E : Type u} [MeasurableSpace E] {J : Type v} [DecidableEq J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {cell : E → J} {a c : ℝ} {R : HarmonicRule E a}
  {l : ℕ → J} {y : J → ℕ → E} (hy : ∀ j m, cell (y j m) = j)

include hy

omit [MeasurableSpace E] [MeasurableSpace J] [MeasurableSingletonClass J] in
 
theorem cell_realize (i : ℕ) : cell (realize l y i) = l i := hy _ _

omit [MeasurableSpace E] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem sum_indicator_realize (j : J) (n : ℕ) :
    ∑ i ∈ Finset.range n, (cell ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) (realize l y i) =
      visits l j n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, visits_succ, Nat.cast_add]
    congr 1
    have h1 := cell_realize (l := l) hy n
    by_cases h : l n = j
    · rw [ite_eq_left h, Set.indicator_of_mem (by rw [Set.mem_preimage, h1]; exact h), Nat.cast_one]
    · rw [ite_eq_right h, Set.indicator_of_notMem (by rw [Set.mem_preimage, h1]; exact h),
        Nat.cast_zero]

variable (h : SmoothsWithinCells R cell c) (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
  (ha : 0 < a)

include h hcell hc0 hc1 ha

 
theorem cellMass_realize (j : J) (n : ℕ) :
    (a + n) * (R.opinion n (samplePrefix n (realize l y))).real (cell ⁻¹' {j}) =
      a * (R.opinion 0 (Fin.elim0 : Fin 0 → E)).real (cell ⁻¹' {j}) + visits l j n := by
  rw [h.measureReal_opinion_prefix hcell hc0 hc1 ha, sum_indicator_realize hy]
  congr 3
  exact congrArg _ (Subsingleton.elim _ _)

 
theorem cond_opinion_realize (j : J) (n : ℕ) :
    (R.opinion n (samplePrefix n (realize l y)))[|cell ⁻¹' {j}] =
      localState (a * (R.opinion 0 (Fin.elim0 : Fin 0 → E)).real (cell ⁻¹' {j})) c
        ((R.opinion 0 (Fin.elim0 : Fin 0 → E))[|cell ⁻¹' {j}]) (y j) (visits l j n) := by
  induction n with
  | zero =>
    rw [visits_zero, localState, Subsingleton.elim (samplePrefix 0 (realize l y)) Fin.elim0]
  | succ n ih =>
    rw [samplePrefix_succ]
    by_cases hj : l n = j
    · have h1 : cell (realize l y n) = j := (cell_realize hy n).trans hj
      have h2 : realize l y n = y j (visits l j n) := by rw [realize, hj]
      rw [h.cond_opinion_snoc hcell hc0 hc1 ha n _ h1, cellMass_realize hy h hcell hc0 hc1 ha, ih,
        visits_succ, ite_eq_left hj, localState_succ, h2]
    · have h1 : cell (realize l y n) ≠ j := by rwa [cell_realize hy n]
      rw [h.cond_opinion_snoc_of_ne hcell hc0 hc1 ha n _ h1, ih, visits_succ, ite_eq_right hj,
        add_zero]

end Path

section Weights

variable {b c : ℝ}



noncomputable def streamWeight (b c : ℝ) (m i : ℕ) : ℝ := decay b c m * refreshWeight b c i

 
theorem streamWeight_eq_prod (hb : 0 < b) (hc1 : c ≤ 1) {m i : ℕ} (h : i < m) :
    streamWeight b c m i =
      c / (b + i + 1) * ∏ r ∈ Finset.Ico (i + 1) m, (1 - c / (b + r + 1)) := by
  have h1 : decay b c m = decay b c (i + 1) * ∏ r ∈ Finset.Ico (i + 1) m, (1 - c / (b + r + 1)) :=
    (Finset.prod_range_mul_prod_Ico _ h).symm
  have h2 := (decay_pos hb hc1 (i + 1)).ne'
  have h3 : (b + i + 1 : ℝ) ≠ 0 := by positivity
  rw [streamWeight, h1, refreshWeight]
  field_simp

theorem streamWeight_succ_self (hb : 0 < b) (hc1 : c ≤ 1) (m : ℕ) :
    streamWeight b c (m + 1) m = c / (b + m + 1) := by
  rw [streamWeight_eq_prod hb hc1 m.lt_succ_self, Finset.Ico_self, Finset.prod_empty, mul_one]

theorem streamWeight_succ (m i : ℕ) :
    streamWeight b c (m + 1) i = (1 - c / (b + m + 1)) * streamWeight b c m i := by
  rw [streamWeight, streamWeight, decay_succ, mul_assoc]

theorem streamWeight_nonneg (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (m i : ℕ) :
    0 ≤ streamWeight b c m i :=
  mul_nonneg (decay_pos hb hc1 m).le (refreshWeight_nonneg hb hc0 hc1 i)

 
theorem exists_decay_le (hb : 0 < b) (hc1 : c ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ m : ℕ, 0 < m → decay b c m ≤ C * (m : ℝ) ^ (-c) := by
  obtain ⟨M, hM⟩ := (tendsto_rpow_mul_decay hb hc1).norm.bddAbove_range
  have h1 (m : ℕ) : ‖(m : ℝ) ^ c * decay b c m‖ ≤ M := hM ⟨m, rfl⟩
  refine ⟨M, (norm_nonneg _).trans (h1 0), fun m hm => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (0 : ℝ) < (m : ℝ) ^ c := Real.rpow_pos_of_pos hm' _
  have h3 := (Real.le_norm_self _).trans (h1 m)
  rw [Real.rpow_neg hm'.le, ← div_eq_mul_inv, le_div_iff₀ h2, mul_comm]
  exact h3

 
theorem exists_streamWeight_le (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ m i : ℕ, 0 < m →
      streamWeight b c m i ≤ C * (m : ℝ) ^ (-c) * ((i : ℝ) + 1) ^ (c - 1) := by
  obtain ⟨C, hC, h1⟩ := exists_decay_le hb hc1
  obtain ⟨M, hM⟩ := (tendsto_rpow_mul_refreshWeight hb hc1).norm.bddAbove_range
  have h2 (i : ℕ) : ‖((i + 1 : ℕ) : ℝ) ^ (1 - c) * refreshWeight b c i‖ ≤ M := hM ⟨i, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (h2 0)
  refine ⟨C * M, mul_nonneg hC hM0, fun m i hm => ?_⟩
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h3 : refreshWeight b c i ≤ M * ((i : ℝ) + 1) ^ (c - 1) := by
    have h4 : (0 : ℝ) < ((i : ℝ) + 1) ^ (1 - c) := Real.rpow_pos_of_pos hi _
    have h5 := (Real.le_norm_self _).trans (h2 i)
    push_cast at h5
    rw [show c - 1 = -(1 - c) by ring, Real.rpow_neg hi.le, ← div_eq_mul_inv, le_div_iff₀ h4,
      mul_comm]
    exact h5
  calc streamWeight b c m i ≤ (C * (m : ℝ) ^ (-c)) * (M * ((i : ℝ) + 1) ^ (c - 1)) :=
        mul_le_mul (h1 m hm) h3 (refreshWeight_nonneg hb hc0 hc1 i) (by positivity)
    _ = _ := by ring

 
noncomputable def sumSq (b c : ℝ) (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, streamWeight b c m i ^ 2

@[simp] theorem sumSq_zero : sumSq b c 0 = 0 := by simp [sumSq]

 
theorem sumSq_succ (hb : 0 < b) (hc1 : c ≤ 1) (m : ℕ) :
    sumSq b c (m + 1) = (1 - c / (b + m + 1)) ^ 2 * sumSq b c m + (c / (b + m + 1)) ^ 2 := by
  rw [sumSq, Finset.sum_range_succ, streamWeight_succ_self hb hc1, sumSq, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [streamWeight_succ, mul_pow]

theorem sumSq_nonneg (m : ℕ) : 0 ≤ sumSq b c m := Finset.sum_nonneg fun _ _ => sq_nonneg _

 
theorem tendsto_mul_sumSq (hb : 0 < b) (hc : 1 / 2 < c) (hc1 : c ≤ 1) :
    Tendsto (fun m : ℕ => m * sumSq b c m) atTop (𝓝 (c ^ 2 / (2 * c - 1))) := by
  have h1 := tendsto_mul_decay_sq_mul_sum hb hc hc1 (ε := fun _ => 1) (L := 1) tendsto_const_nhds
  rw [mul_one] at h1
  refine h1.congr fun m => ?_
  rw [sumSq, mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [streamWeight, mul_pow, mul_one]

 
theorem exists_sqrt_mul_streamWeight_le (hb : 0 < b) (hc : 1 / 2 < c) (hc1 : c ≤ 1) :
    ∃ β : ℕ → ℝ, Tendsto β atTop (𝓝 0) ∧ ∀ m i : ℕ, √(m : ℝ) * streamWeight b c m i ≤ β m := by
  obtain ⟨W, hW0, hW⟩ := exists_refreshWeight_bound hb hc1
  refine ⟨fun m => √(m : ℝ) * decay b c m * W, ?_, fun m i => ?_⟩
  · simpa using (tendsto_sqrt_mul_decay hb hc hc1).mul_const W
  · rw [streamWeight, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hW i))
      (mul_nonneg (Real.sqrt_nonneg _) (decay_pos hb hc1 m).le)

end Weights

section Feature

variable {E : Type u} [MeasurableSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {b c : ℝ} {S₀ : Measure E} [IsProbabilityMeasure S₀] {z : ℕ → E} {Φ : E → F}
  {B : ℝ}

 
theorem integral_localState_succ (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (m : ℕ) :
    ∫ x, Φ x ∂localState b c S₀ z (m + 1) =
      (1 - c / (b + m + 1)) • ∫ x, Φ x ∂localState b c S₀ z m + (c / (b + m + 1)) • Φ (z m) := by
  have hp := isProbabilityMeasure_localState (z := z) (S₀ := S₀) hb hc0 hc1 m
  obtain ⟨h1, h2⟩ := gain_mem hb hc0 hc1 m
  have hi (μ : Measure E) [IsFiniteMeasure μ] : Integrable Φ μ :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  rw [localState_succ, integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hΦ, ENNReal.toReal_ofReal (sub_nonneg.2 h2), ENNReal.toReal_ofReal h1]



theorem integral_localState_sub (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (μ : F) (m : ℕ) :
    ∫ x, Φ x ∂localState b c S₀ z m - μ = decay b c m • (∫ x, Φ x ∂S₀ - μ) +
      ∑ i ∈ Finset.range m, streamWeight b c m i • (Φ (z i) - μ) := by
  have h1 := eq_decay_smul_of_recursion (a := b) (c := c) hb hc1
    (y := fun m => ∫ x, Φ x ∂localState b c S₀ z m - μ) (z := fun i => Φ (z i) - μ) (fun m => by
      rw [integral_localState_succ hb hc0 hc1 hΦ hB]
      module) m
  rw [h1, smul_add, Finset.smul_sum]
  simp only [streamWeight, mul_smul]
  rfl

end Feature

end CovarianceLoss.CellStreams
