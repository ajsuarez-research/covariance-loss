import CovarianceLoss.GaussianInterval.ExitLimit
import CovarianceLoss.GaussianInterval.PartitionKernel
import Mathlib.RingTheory.Polynomial.Pochhammer












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

universe u v

section Rising

theorem rising_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (ascPochhammer ℝ m).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by positivity)

theorem rising_mono (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (ascPochhammer ℝ m).eval x ≤ (ascPochhammer ℝ m).eval y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity) (rising_nonneg m (hx.trans hxy))

theorem rising_mul_le (m n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (ascPochhammer ℝ m).eval x * (ascPochhammer ℝ n).eval x ≤ (ascPochhammer ℝ (m + n)).eval x := by
  have h : (ascPochhammer ℝ (m + n)).eval x =
      (ascPochhammer ℝ m).eval x * (ascPochhammer ℝ n).eval (x + m) := by
    rw [← ascPochhammer_mul, Polynomial.eval_mul, Polynomial.eval_comp]
    simp
  rw [h]
  exact mul_le_mul_of_nonneg_left (rising_mono n hx (by simp)) (rising_nonneg m hx)

theorem prod_rising_le {J : Type*} (t : Finset J) (m : J → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∏ j ∈ t, (ascPochhammer ℝ (m j)).eval x ≤ (ascPochhammer ℝ (∑ j ∈ t, m j)).eval x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (mul_le_mul_of_nonneg_left ih (rising_nonneg _ hx)).trans (rising_mul_le _ _ hx)

 
theorem tendsto_rising_div_pow {ι : Type*} {l : Filter ι} {S w : ι → ℝ} {w₀ : ℝ}
    (hS : Tendsto S l atTop) (hw : Tendsto w l (𝓝 w₀)) (m : ℕ) :
    Tendsto (fun i => (ascPochhammer ℝ m).eval (S i * w i) / S i ^ m) l (𝓝 (w₀ ^ m)) := by
  induction m with
  | zero => simpa using tendsto_const_nhds
  | succ m ih =>
    have h1 : Tendsto (fun i => w i + m / S i) l (𝓝 (w₀ + 0)) :=
      hw.add (tendsto_const_nhds.div_atTop hS)
    rw [add_zero] at h1
    have h2 := ih.mul h1
    rw [← pow_succ] at h2
    refine h2.congr' ?_
    filter_upwards [hS.eventually_gt_atTop 0] with i hi
    rw [ascPochhammer_succ_eval]
    field_simp
    ring

end Rising

section Cells

variable {H E : Type u} [MeasurableSpace H] [MeasurableSpace E] {J : Type v}

 
def KeepsCells (r : (k : ℕ) → Kernel (History H E k × E) E) (c : E → J) : Prop :=
  ∀ k p, ∀ᵐ y ∂(r k p), c y = c p.2

variable [Fintype J]

 
noncomputable def cellScore (q : (k : ℕ) → Kernel (History H E k) E) (s : ℝ) (c : E → J)
    (m : J → ℕ) (k : ℕ) (w : History H E k) : ℝ :=
  (∏ j, (ascPochhammer ℝ (m j)).eval ((s + k) * (q k w).real (c ⁻¹' {j}))) /
    (ascPochhammer ℝ (∑ j, m j)).eval (s + k)

variable {q : (k : ℕ) → Kernel (History H E k) E} [∀ k, IsMarkovKernel (q k)]
  {r : (k : ℕ) → Kernel (History H E k × E) E} [∀ k, IsMarkovKernel (r k)] {s : ℝ}
  [MeasurableSpace J] [MeasurableSingletonClass J] {c : E → J}

omit [Fintype J] [∀ k, IsMarkovKernel (q k)] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem KeepsCells.real_cell [DecidableEq J] (hr : KeepsCells r c) (k : ℕ) (p : History H E k × E)
    (j : J) : (r k p).real (c ⁻¹' {j}) = if c p.2 = j then 1 else 0 := by
  split_ifs with h
  · rw [← probReal_univ (μ := r k p)]
    refine measureReal_congr ?_
    filter_upwards [hr k p] with y hy
    exact iff_of_true (hy.trans h) trivial
  · rw [← measureReal_empty (μ := r k p)]
    refine measureReal_congr ?_
    filter_upwards [hr k p] with y hy
    exact iff_of_false (fun h2 => h (hy.symm.trans h2)) id

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
 
theorem scaled_cell_append [DecidableEq J] (hq : HarmonicSteps q r s) (hs : 0 < s)
    (hr : KeepsCells r c) (k : ℕ) (w : History H E k) (y : E) (j : J) :
    (s + (k + 1 : ℕ)) * (q (k + 1) (append (w, y))).real (c ⁻¹' {j}) =
      (s + k) * (q k w).real (c ⁻¹' {j}) + if c y = j then 1 else 0 := by
  have hk : 0 < s + k + 1 := by positivity
  have h1 : 0 ≤ 1 - (s + k + 1)⁻¹ := by
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have h2 (t : ℝ) (μ : Measure E) [IsFiniteMeasure μ] (A : Set E) :
      (ENNReal.ofReal t • μ) A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A)
  rw [hq.update k w y, measureReal_add_apply (h2 _ _ _) (h2 _ _ _), measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, hr.real_cell, ENNReal.toReal_ofReal h1,
    ENNReal.toReal_ofReal (by positivity)]
  push_cast
  field_simp
  ring

omit [∀ k, IsMarkovKernel (q k)] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem cellScore_nonneg (hs : 0 < s) (m : J → ℕ) (k : ℕ) (w : History H E k) :
    0 ≤ cellScore q s c m k w :=
  div_nonneg (Finset.prod_nonneg fun j _ => rising_nonneg _ (by positivity))
    (rising_nonneg _ (by positivity))

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem abs_cellScore_le_one (hs : 0 < s) (m : J → ℕ) (k : ℕ) (w : History H E k) :
    |cellScore q s c m k w| ≤ 1 := by
  have hk : 0 < s + k := by positivity
  rw [abs_of_nonneg (cellScore_nonneg hs m k w), cellScore,
    div_le_one (ascPochhammer_pos _ _ hk)]
  refine (Finset.prod_le_prod₀ (fun j _ => rising_nonneg _ (by positivity)) fun j _ => ?_).trans
    (prod_rising_le Finset.univ m hk.le)
  exact rising_mono _ (by positivity) (mul_le_of_le_one_right hk.le measureReal_le_one)

omit [∀ k, IsMarkovKernel (q k)] in
theorem measurable_cellScore (hc : Measurable c) (s : ℝ) (m : J → ℕ) (k : ℕ) :
    Measurable (cellScore q s c m k) := by
  refine (Finset.measurable_prod _ fun j _ => ?_).div_const _
  exact (ascPochhammer ℝ (m j)).continuous.measurable.comp
    (((q k).measurable_coe (hc (measurableSet_singleton j))).ennreal_toReal.const_mul _)



theorem integral_cellScore_succ (hq : HarmonicSteps q r s) (hs : 0 < s) (hc : Measurable c)
    (hr : KeepsCells r c) (m : J → ℕ) (k : ℕ) (w : History H E k) :
    ∫ y, cellScore q s c m (k + 1) (append (w, y)) ∂(q k w) = cellScore q s c m k w := by
  classical
  have hk : 0 < s + k := by positivity
  set S : ℝ := s + k with hS
  set M : ℕ := ∑ j, m j with hM
  set α : J → ℝ := fun j => S * (q k w).real (c ⁻¹' {j}) with hα
  set F : ℝ := ∏ j, (ascPochhammer ℝ (m j)).eval (α j) with hF
  have h1 (y : E) : cellScore q s c m (k + 1) (append (w, y)) =
      (∏ j, (ascPochhammer ℝ (m j)).eval (α j + if c y = j then 1 else 0)) /
        (ascPochhammer ℝ M).eval (S + 1) := by
    rw [cellScore]
    congr 1
    · exact Finset.prod_congr rfl fun j _ => by rw [scaled_cell_append hq hs hr]
    · rw [hS]
      push_cast
      rw [add_assoc]
  have h2 (l : J) : α l * ∏ j, (ascPochhammer ℝ (m j)).eval (α j + if l = j then 1 else 0) =
      (α l + m l) * F := by
    rw [hF, ← Finset.mul_prod_erase Finset.univ
        (fun j => (ascPochhammer ℝ (m j)).eval (α j + if l = j then 1 else 0)) (Finset.mem_univ l),
      ← Finset.mul_prod_erase Finset.univ (fun j => (ascPochhammer ℝ (m j)).eval (α j))
        (Finset.mem_univ l), ← mul_assoc, ← mul_assoc, ite_eq_left rfl, ascPochhammer_eval_succ,
      mul_comm ((ascPochhammer ℝ (m l)).eval (α l))]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm, add_zero]
  have h3 : ∑ l, α l = S := by
    have h := integral_comp_cell (q k w) hc fun _ => (1 : ℝ)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
    rw [hα, ← Finset.mul_sum, ← h, mul_one]
  have h4 : S * (ascPochhammer ℝ M).eval (S + 1) = (S + M) * (ascPochhammer ℝ M).eval S :=
    (ascPochhammer_eval_succ M S).trans (mul_comm _ _)
  have h5 : 0 < (ascPochhammer ℝ M).eval S := ascPochhammer_pos _ _ hk
  have h6 : 0 < (ascPochhammer ℝ M).eval (S + 1) := ascPochhammer_pos _ _ (by linarith)
  simp only [h1]
  rw [integral_comp_cell (q k w) hc fun l =>
    (∏ j, (ascPochhammer ℝ (m j)).eval (α j + if l = j then 1 else 0)) /
      (ascPochhammer ℝ M).eval (S + 1)]
  have h7 (l : J) : (q k w).real (c ⁻¹' {l}) *
      ((∏ j, (ascPochhammer ℝ (m j)).eval (α j + if l = j then 1 else 0)) /
        (ascPochhammer ℝ M).eval (S + 1)) =
      (α l + m l) * (F / (S * (ascPochhammer ℝ M).eval (S + 1))) := by
    have h8 : (q k w).real (c ⁻¹' {l}) = α l / S := by
      rw [hα]
      field_simp
    rw [h8, div_mul_div_comm, h2, mul_div_assoc]
  rw [Finset.sum_congr rfl fun l _ => h7 l, ← Finset.sum_mul, Finset.sum_add_distrib, h3, h4]
  have h9 : ∑ l, (m l : ℝ) = M := by rw [hM, Nat.cast_sum]
  have h10 : S + M ≠ 0 := by positivity
  rw [h9, ← mul_div_assoc, mul_div_mul_left _ _ h10]
  rfl

variable [StandardBorelSpace E] [Nonempty E]

omit [Fintype J] [∀ k, IsMarkovKernel (q k)] [StandardBorelSpace E] [Nonempty E] in
 
theorem pathMean_cell (hc : Measurable c) (h : H) (k : ℕ) (p : ℕ → E) (j : J) :
    pathMean q ((c ⁻¹' {j}).indicator 1) h k p = (q k (withStart h k p)).real (c ⁻¹' {j}) :=
  integral_indicator_one (hc (measurableSet_singleton j))

 
theorem integral_prod_pathTerminal_pow (hq : HarmonicSteps q r s) (hs : 0 < s) (hc : Measurable c)
    (hr : KeepsCells r c) (h : H) (m : J → ℕ) :
    ∫ p, ∏ j, pathTerminal q ((c ⁻¹' {j}).indicator 1) h p ^ m j ∂(continuation q h) =
      cellScore q s c m 0 (start h) := by
  have hbound (j : J) (y : E) : |(c ⁻¹' {j}).indicator (1 : E → ℝ) y| ≤ 1 := by
    by_cases hy : y ∈ c ⁻¹' {j}
    · rw [indicator_of_mem hy, Pi.one_apply, abs_one]
    · rw [indicator_of_notMem hy, abs_zero]
      exact zero_le_one
  have hmeas (j : J) : Measurable ((c ⁻¹' {j}).indicator (1 : E → ℝ)) :=
    measurable_one.indicator (hc (measurableSet_singleton j))
  have hae : ∀ᵐ p ∂(continuation q h), ∀ j, Tendsto (fun k => (q k (withStart h k p)).real
      (c ⁻¹' {j})) atTop (𝓝 (pathTerminal q ((c ⁻¹' {j}).indicator 1) h p)) := by
    rw [ae_all_iff]
    intro j
    filter_upwards [hq.ae_tendsto_pathTerminal hs.le (hmeas j) (hbound j) h] with p hp
    simpa only [pathMean_cell hc] using hp
  have hconst (K : ℕ) : ∫ p, cellScore q s c m K (withStart h K p) ∂(continuation q h) =
      cellScore q s c m 0 (start h) := by
    have h1 := abs_integral_chain_le q h (Ψ := cellScore q s c m) (measurable_cellScore hc s m)
      (abs_cellScore_le_one hs m) (b := fun _ => 0) (fun k p => by
        rw [integral_cellScore_succ hq hs hc hr, sub_self, abs_zero]) K
    rw [Finset.sum_const_zero] at h1
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  have hlim : Tendsto (fun K => ∫ p, cellScore q s c m K (withStart h K p) ∂(continuation q h))
      atTop (𝓝 (∫ p, ∏ j, pathTerminal q ((c ⁻¹' {j}).indicator 1) h p ^ m j
        ∂(continuation q h))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun K =>
      ((measurable_cellScore hc s m K).comp (measurable_withStart h K)).aestronglyMeasurable)
      (integrable_const _) (fun K => ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le
        (abs_cellScore_le_one hs m K _)) ?_
    filter_upwards [hae] with p hp
    have hS : Tendsto (fun k : ℕ => s + (k : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have h1 := tendsto_finsetProd Finset.univ fun j _ => tendsto_rising_div_pow hS (hp j) (m j)
    have h2 := tendsto_rising_div_pow hS (tendsto_const_nhds (x := (1 : ℝ))) (∑ j, m j)
    rw [one_pow] at h2
    have h3 := h1.div h2 one_ne_zero
    rw [div_one] at h3
    refine h3.congr fun k => ?_
    have hk : 0 < s + (k : ℝ) := by positivity
    rw [cellScore, Pi.div_apply, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, mul_one,
      div_div_div_cancel_right₀ (by positivity)]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun K => (hconst K).symm)

end Cells

end CovarianceLoss.GaussianInterval
