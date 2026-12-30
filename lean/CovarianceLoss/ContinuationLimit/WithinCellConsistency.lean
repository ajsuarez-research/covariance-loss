import CovarianceLoss.ContinuationLimit.WithinCellRule
import CovarianceLoss.GaussianInterval.BayesianBootstrap
















namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval
open scoped Topology ENNReal NNReal

universe u v

section Sequences



theorem tendsto_of_relaxation {u h r : ℕ → ℝ} {ρ : ℝ} (h0 : ∀ n, 0 ≤ h n) (h1 : ∀ n, h n ≤ 1)
    (hu : ∀ n, u (n + 1) = (1 - h n) * u n + h n * r n) (hr : Tendsto r atTop (𝓝 ρ))
    (hs : Tendsto (fun n => ∑ i ∈ Finset.range n, h i) atTop atTop) :
    Tendsto u atTop (𝓝 ρ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hr (ε / 2) (half_pos hε)
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, H = fun n => ∑ i ∈ Finset.range n, h i := ⟨_, rfl⟩
  rw [← hH] at hs
  have h2 (n : ℕ) (hn : N ≤ n) : |u n - ρ| ≤ ε / 2 + |u N - ρ| * Real.exp (H N - H n) := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [sub_self, Real.exp_zero, mul_one]
      linarith
    | succ n hn ih =>
      have h3 : |r n - ρ| ≤ ε / 2 := by
        have h4 := hN n hn
        rw [Real.dist_eq] at h4
        exact h4.le
      have h4 : u (n + 1) - ρ = (1 - h n) * (u n - ρ) + h n * (r n - ρ) := by
        rw [hu]
        ring
      have h5 : 1 - h n ≤ Real.exp (-h n) := by
        linarith [Real.add_one_le_exp (-h n)]
      have h6 : Real.exp (H N - H (n + 1)) = Real.exp (H N - H n) * Real.exp (-h n) := by
        rw [← Real.exp_add]
        congr 1
        simp only [hH, Finset.sum_range_succ]
        ring
      rw [h4, h6]
      calc _ ≤ (1 - h n) * |u n - ρ| + h n * |r n - ρ| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 (h1 n)), abs_of_nonneg (h0 n)]
        _ ≤ (1 - h n) * (ε / 2 + |u N - ρ| * Real.exp (H N - H n)) + h n * (ε / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (h1 n)))
              (mul_le_mul_of_nonneg_left h3 (h0 n))
        _ = ε / 2 + |u N - ρ| * (Real.exp (H N - H n) * (1 - h n)) := by ring
        _ ≤ ε / 2 + |u N - ρ| * (Real.exp (H N - H n) * Real.exp (-h n)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h5 (Real.exp_nonneg _)) (abs_nonneg _)) _
  have h7 : Tendsto (fun n => |u N - ρ| * Real.exp (H N - H n)) atTop (𝓝 (|u N - ρ| * 0)) := by
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul _
    simp only [sub_eq_add_neg]
    exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp hs)
  rw [mul_zero] at h7
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h7.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max N M, fun n hn => ?_⟩
  rw [Real.dist_eq]
  linarith [h2 n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]




theorem tendsto_of_full_update {w e g S T : ℕ → ℝ} {c τ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hw0 : 0 < w 0) (he0 : ∀ n, 0 ≤ e n) (he1 : ∀ n, e n ≤ 1) (hw : ∀ n, w (n + 1) = w n + e n)
    (hS : ∀ n, w (n + 1) * S (n + 1) = w n * S n + e n * (c * g n + (1 - c) * S n))
    (hT : ∀ n, w (n + 1) * T (n + 1) = w n * T n + e n * g n)
    (hwt : Tendsto w atTop atTop) (hTt : Tendsto T atTop (𝓝 τ)) : Tendsto S atTop (𝓝 τ) := by
  have hwm (n : ℕ) : w 0 ≤ w n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => linarith [hw n, he0 n]
  have hwp (n : ℕ) : 0 < w n := hw0.trans_le (hwm n)
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, ∀ n, h n = c * (e n / w (n + 1)) := ⟨_, fun _ => rfl⟩
  have h1 (n : ℕ) : S (n + 1) - c * T (n + 1) =
      (1 - h n) * (S n - c * T n) + h n * ((1 - c) * T n) := by
    have h2 := (hwp (n + 1)).ne'
    have h3 : S (n + 1) = (w n * S n + e n * (c * g n + (1 - c) * S n)) / w (n + 1) := by
      rw [eq_div_iff h2, mul_comm]
      exact hS n
    have h4 : T (n + 1) = (w n * T n + e n * g n) / w (n + 1) := by
      rw [eq_div_iff h2, mul_comm]
      exact hT n
    rw [h3, h4, hh]
    field_simp
    rw [hw n]
    ring
  have h5 (n : ℕ) : 0 ≤ e n / w (n + 1) ∧ e n / w (n + 1) ≤ 1 :=
    ⟨div_nonneg (he0 n) (hwp _).le, (div_le_one₀ (hwp _)).2 (by linarith [hw n, hwp n])⟩
  have h6 (n : ℕ) : w 0 / (w 0 + 1) * (Real.log (w (n + 1)) - Real.log (w n)) ≤
      e n / w (n + 1) := by
    have h7 : Real.log (w (n + 1)) - Real.log (w n) ≤ e n / w n := by
      rw [← Real.log_div (hwp _).ne' (hwp _).ne']
      refine (Real.log_le_sub_one_of_pos (div_pos (hwp _) (hwp _))).trans (le_of_eq ?_)
      rw [hw n, add_div, div_self (hwp n).ne', add_sub_cancel_left]
    refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by positivity) (hwp n)) (hwp _), hw n]
    have h8 : w 0 * e n ≤ w n := (mul_le_of_le_one_right hw0.le (he1 n)).trans (hwm n)
    nlinarith [mul_le_mul_of_nonneg_left h8 (he0 n)]
  have h9 (n : ℕ) : c * (w 0 / (w 0 + 1) * (Real.log (w n) - Real.log (w 0))) ≤
      ∑ i ∈ Finset.range n, h i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, hh n]
      have h10 := mul_le_mul_of_nonneg_left (h6 n) hc0.le
      linarith
  have h11 : Tendsto (fun n => ∑ i ∈ Finset.range n, h i) atTop atTop := by
    refine tendsto_atTop_mono h9 (Tendsto.const_mul_atTop hc0
      (Tendsto.const_mul_atTop (by positivity) ?_))
    exact tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp hwt)
  have h12 : Tendsto (fun n => S n - c * T n) atTop (𝓝 ((1 - c) * τ)) := by
    refine tendsto_of_relaxation (h := h) (r := fun n => (1 - c) * T n) (fun n => ?_) (fun n => ?_)
      h1 (hTt.const_mul _) h11
    · rw [hh]
      exact mul_nonneg hc0.le (h5 n).1
    · rw [hh]
      exact (mul_le_of_le_one_left (h5 n).1 hc1).trans (h5 n).2
  have h13 := h12.add (hTt.const_mul c)
  rw [← add_mul, sub_add_cancel, one_mul] at h13
  simpa using h13

end Sequences

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a}

 
theorem integral_opinion_snoc (R : HarmonicRule E a) (ha : 0 < a) {φ : E → ℝ} (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ y, |φ y| ≤ B) (n : ℕ) (x : Fin n → E) (y : E) :
    (a + n + 1) * ∫ z, φ z ∂R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      (a + n) * ∫ z, φ z ∂R.opinion n x + ∫ z, φ z ∂R.smoothing n (x, y) := by
  have h0 : 0 < a + n + 1 := by positivity
  have h1 : (a + n + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hi (μ : Measure E) [IsFiniteMeasure μ] : Integrable φ μ :=
    Integrable.of_bound hφ.aestronglyMeasurable B (ae_of_all _ hB)
  rw [R.update, integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal (inv_nonneg.2 h0.le),
    smul_eq_mul, smul_eq_mul]
  field_simp
  ring

section Cells

variable {J : Type v} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {cell : E → J}
  {c : ℝ}

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
 
theorem measureReal_mul_integral_cond {μ : Measure E} [IsFiniteMeasure μ] {s : Set E}
    (h : μ s ≠ 0) (g : E → ℝ) : μ.real s * ∫ z, g z ∂μ[|s] = ∫ z in s, g z ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← mul_assoc,
    Measure.real, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨h, measure_ne_top _ _⟩), one_mul]

 
theorem integral_eq_sum_cond (hcell : Measurable cell) (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : ∀ j, μ (cell ⁻¹' {j}) ≠ 0) {g : E → ℝ} (hg : Integrable g μ) :
    ∫ z, g z ∂μ = ∑ j, μ.real (cell ⁻¹' {j}) * ∫ z, g z ∂μ[|cell ⁻¹' {j}] := by
  simp only [measureReal_mul_integral_cond (hμ _)]
  rw [← integral_iUnion_fintype (fun j => hcell (measurableSet_singleton j)) (fun i j hij => ?_)
    fun j => hg.integrableOn]
  · rw [← Set.preimage_iUnion, Set.iUnion_of_singleton, Set.preimage_univ, setIntegral_univ]
  · exact Disjoint.preimage _ (Set.disjoint_singleton.2 hij)

namespace SmoothsWithinCells

variable (h : SmoothsWithinCells R cell c) (hcell : Measurable cell) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
include h hc0 hc1

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
 
theorem integral_smoothing {g : E → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) (n : ℕ)
    (x : Fin n → E) (y : E) : ∫ z, g z ∂R.smoothing n (x, y) =
      c * g y + (1 - c) * ∫ z, g z ∂(R.opinion n x)[|cell ⁻¹' {cell y}] := by
  have := cond_isProbabilityMeasure (h.cell_pos n x (cell y))
  have hi (μ : Measure E) [IsFiniteMeasure μ] : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ hB)
  rw [h.smoothing_eq, integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hg.stronglyMeasurable, ENNReal.toReal_ofReal hc0,
    ENNReal.toReal_ofReal (sub_nonneg.2 hc1), smul_eq_mul, smul_eq_mul]

include hcell

omit [Fintype J] in


theorem setIntegral_smoothing {g : E → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) (n : ℕ)
    (x : Fin n → E) (y : E) (j : J) : ∫ z in cell ⁻¹' {j}, g z ∂R.smoothing n (x, y) =
      (cell ⁻¹' {j}).indicator (fun _ => 1) y *
        (c * g y + (1 - c) * ∫ z, g z ∂(R.opinion n x)[|cell ⁻¹' {j}]) := by
  have hA (i : J) : MeasurableSet (cell ⁻¹' {i}) := hcell (measurableSet_singleton i)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y)
  have h1 (z : E) : |(cell ⁻¹' {j}).indicator g z| ≤ B := by
    by_cases hz : z ∈ cell ⁻¹' {j}
    · rw [Set.indicator_of_mem hz]
      exact hB z
    · rwa [Set.indicator_of_notMem hz, abs_zero]
  rw [← integral_indicator (hA j), h.integral_smoothing hc0 hc1 (hg.indicator (hA j)) h1]
  by_cases hy : cell y = j
  · subst hy
    have h2 : ∫ z, (cell ⁻¹' {cell y}).indicator g z ∂(R.opinion n x)[|cell ⁻¹' {cell y}] =
        ∫ z, g z ∂(R.opinion n x)[|cell ⁻¹' {cell y}] := by
      refine integral_congr_ae ?_
      filter_upwards [ae_cond_mem (hA (cell y))] with z hz
      exact Set.indicator_of_mem hz g
    have h3 : y ∈ cell ⁻¹' {cell y} := rfl
    rw [h2, Set.indicator_of_mem h3, Set.indicator_of_mem h3, one_mul]
  · have h2 : ∫ z, (cell ⁻¹' {j}).indicator g z ∂(R.opinion n x)[|cell ⁻¹' {cell y}] = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_cond_mem (hA (cell y))] with z hz
      refine Set.indicator_of_notMem (fun h4 => hy ?_) g
      have h5 : cell z = cell y := hz
      have h6 : cell z = j := h4
      rw [← h5, h6]
    have h3 : y ∉ cell ⁻¹' {j} := hy
    rw [h2, Set.indicator_of_notMem h3, Set.indicator_of_notMem h3, mul_zero, mul_zero, zero_mul,
      add_zero]

variable (ha : 0 < a)
include ha

omit [Fintype J] in
 
theorem setIntegral_opinion_snoc {g : E → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B)
    (n : ℕ) (x : Fin n → E) (y : E) (j : J) :
    (a + n + 1) * ∫ z in cell ⁻¹' {j}, g z ∂R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      (a + n) * ∫ z in cell ⁻¹' {j}, g z ∂R.opinion n x +
        (cell ⁻¹' {j}).indicator (fun _ => 1) y *
          (c * g y + (1 - c) * ∫ z, g z ∂(R.opinion n x)[|cell ⁻¹' {j}]) := by
  have hA : MeasurableSet (cell ⁻¹' {j}) := hcell (measurableSet_singleton j)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y)
  have h1 (z : E) : |(cell ⁻¹' {j}).indicator g z| ≤ B := by
    by_cases hz : z ∈ cell ⁻¹' {j}
    · rw [Set.indicator_of_mem hz]
      exact hB z
    · rwa [Set.indicator_of_notMem hz, abs_zero]
  have h2 := integral_opinion_snoc R ha (hg.indicator hA) h1 n x y
  simp only [integral_indicator hA] at h2
  rw [h2, h.setIntegral_smoothing hcell hc0 hc1 hg hB]

omit [Fintype J] in
 
theorem measureReal_opinion_snoc (n : ℕ) (x : Fin n → E) (y : E) (j : J) :
    (a + n + 1) * (R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y)).real (cell ⁻¹' {j}) =
      (a + n) * (R.opinion n x).real (cell ⁻¹' {j}) +
        (cell ⁻¹' {j}).indicator (fun _ => 1) y := by
  have := cond_isProbabilityMeasure (h.cell_pos n x j)
  have h1 := h.setIntegral_opinion_snoc hcell hc0 hc1 ha (g := fun _ => 1) measurable_const
    (B := 1) (fun _ => by simp) n x y j
  simp only [integral_const, measureReal_restrict_apply_univ, probReal_univ, smul_eq_mul,
    mul_one] at h1
  rw [h1]
  ring

omit [Fintype J] in


theorem measureReal_opinion (n : ℕ) (x : Fin n → E) (j : J) :
    (a + n) * (R.opinion n x).real (cell ⁻¹' {j}) =
      a * (R.opinion 0 (Fin.elim0 : Fin 0 → E)).real (cell ⁻¹' {j}) +
        ∑ i, (cell ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) (x i) := by
  induction n with
  | zero => simp [Subsingleton.elim x Fin.elim0]
  | succ n ih =>
    have h1 := h.measureReal_opinion_snoc hcell hc0 hc1 ha n (Fin.init x) (x (Fin.last n)) j
    rw [Fin.snoc_init_self] at h1
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, h1, ih, Fin.sum_univ_castSucc, add_assoc]
    rfl

omit [Fintype J] in
 
theorem measureReal_opinion_prefix (x : ℕ → E) (j : J) (n : ℕ) :
    (a + n) * (R.opinion n (samplePrefix n x)).real (cell ⁻¹' {j}) =
      a * (R.opinion 0 (samplePrefix 0 x)).real (cell ⁻¹' {j}) +
        ∑ i ∈ Finset.range n, (cell ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) (x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [samplePrefix_succ, Nat.cast_add, Nat.cast_one, ← add_assoc,
      h.measureReal_opinion_snoc hcell hc0 hc1 ha, ih, Finset.sum_range_succ]
    ring

omit [Fintype J] in



theorem cond_opinion_snoc (n : ℕ) (x : Fin n → E) {y : E} {j : J} (hy : cell y = j) :
    (R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y))[|cell ⁻¹' {j}] =
      ENNReal.ofReal (1 - c / ((a + n) * (R.opinion n x).real (cell ⁻¹' {j}) + 1)) •
          (R.opinion n x)[|cell ⁻¹' {j}] +
        ENNReal.ofReal (c / ((a + n) * (R.opinion n x).real (cell ⁻¹' {j}) + 1)) •
          Measure.dirac y := by
  have hp := cond_isProbabilityMeasure (h.cell_pos n x j)
  have hp' := cond_isProbabilityMeasure
    (h.cell_pos (n + 1) (Fin.snoc (α := fun _ => E) x y) j)
  have hy' : y ∈ cell ⁻¹' {j} := hy
  have hw : 0 < (a + n) * (R.opinion n x).real (cell ⁻¹' {j}) :=
    mul_pos (by positivity) (measureReal_cell_pos (h.cell_pos n x j))
  have hw1 := h.measureReal_opinion_snoc hcell hc0 hc1 ha n x y j
  rw [Set.indicator_of_mem hy'] at hw1
  have h0 : 0 ≤ c / ((a + n) * (R.opinion n x).real (cell ⁻¹' {j}) + 1) := by positivity
  have h1 : c / ((a + n) * (R.opinion n x).real (cell ⁻¹' {j}) + 1) ≤ 1 :=
    (div_le_one₀ (by positivity)).2 (by linarith)
  ext s hs
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩)]
  have hg : Measurable (s.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hs
  have hB (z : E) : |s.indicator (fun _ => (1 : ℝ)) z| ≤ 1 := by
    by_cases hz : z ∈ s
    · rw [Set.indicator_of_mem hz, abs_one]
    · rw [Set.indicator_of_notMem hz, abs_zero]
      exact zero_le_one
  have h2 := h.setIntegral_opinion_snoc hcell hc0 hc1 ha hg hB n x y j
  rw [← measureReal_mul_integral_cond (h.cell_pos n x j),
    ← measureReal_mul_integral_cond (h.cell_pos (n + 1) _ j), Set.indicator_of_mem hy', one_mul,
    ← mul_assoc, ← mul_assoc, hw1, integral_indicator_const _ hs, integral_indicator_const _ hs,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 h1), ENNReal.toReal_ofReal h0]
  have h3 : (Measure.dirac y s).toReal = s.indicator (fun _ => (1 : ℝ)) y := by
    rw [Measure.dirac_apply' _ hs]
    by_cases hz : y ∈ s
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Pi.one_apply, ENNReal.toReal_one]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, ENNReal.toReal_zero]
  rw [h3]
  change _ = (1 - _) * ((R.opinion n x)[|cell ⁻¹' {j}]).real s + _
  change ((R.opinion (n + 1) _)[|cell ⁻¹' {j}]).real s = _
  have h4 : (a + n) * (R.opinion n x).real (cell ⁻¹' {j}) + 1 ≠ 0 := by positivity
  field_simp
  linarith

omit [Fintype J] in
 
theorem cond_opinion_snoc_of_ne (n : ℕ) (x : Fin n → E) {y : E} {j : J} (hy : cell y ≠ j) :
    (R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y))[|cell ⁻¹' {j}] =
      (R.opinion n x)[|cell ⁻¹' {j}] := by
  have hp := cond_isProbabilityMeasure (h.cell_pos n x j)
  have hp' := cond_isProbabilityMeasure
    (h.cell_pos (n + 1) (Fin.snoc (α := fun _ => E) x y) j)
  have hy' : y ∉ cell ⁻¹' {j} := hy
  have hw : 0 < (a + n) * (R.opinion n x).real (cell ⁻¹' {j}) :=
    mul_pos (by positivity) (measureReal_cell_pos (h.cell_pos n x j))
  have hw1 := h.measureReal_opinion_snoc hcell hc0 hc1 ha n x y j
  rw [Set.indicator_of_notMem hy', add_zero] at hw1
  ext s hs
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  have hg : Measurable (s.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hs
  have hB (z : E) : |s.indicator (fun _ => (1 : ℝ)) z| ≤ 1 := by
    by_cases hz : z ∈ s
    · rw [Set.indicator_of_mem hz, abs_one]
    · rw [Set.indicator_of_notMem hz, abs_zero]
      exact zero_le_one
  have h2 := h.setIntegral_opinion_snoc hcell hc0 hc1 ha hg hB n x y j
  rw [← measureReal_mul_integral_cond (h.cell_pos n x j),
    ← measureReal_mul_integral_cond (h.cell_pos (n + 1) _ j), Set.indicator_of_notMem hy', zero_mul,
    add_zero, ← mul_assoc, ← mul_assoc, hw1, integral_indicator_const _ hs,
    integral_indicator_const _ hs, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
  exact mul_left_cancel₀ hw.ne' h2

omit [Fintype J] ha in
 
theorem measureReal_smoothing (n : ℕ) (x : Fin n → E) (y : E) (j : J) :
    (R.smoothing n (x, y)).real (cell ⁻¹' {j}) = (cell ⁻¹' {j}).indicator (fun _ => 1) y := by
  have := cond_isProbabilityMeasure (h.cell_pos n x j)
  have h1 := h.setIntegral_smoothing hcell hc0 hc1 (g := fun _ => 1) measurable_const
    (B := 1) (fun _ => by simp) n x y j
  simp only [integral_const, measureReal_restrict_apply_univ, probReal_univ, smul_eq_mul,
    mul_one] at h1
  rw [h1]
  ring

omit [Fintype J] h hc0 hc1 in
 
theorem cond_opinion_of_zero (h : SmoothsWithinCells R cell 0) (n : ℕ) (x : Fin n → E) (j : J) :
    (R.opinion n x)[|cell ⁻¹' {j}] =
      (R.opinion 0 (Fin.elim0 : Fin 0 → E))[|cell ⁻¹' {j}] := by
  induction n with
  | zero => rw [Subsingleton.elim x Fin.elim0]
  | succ n ih =>
    rw [← ih (Fin.init x), ← Fin.snoc_init_self x]
    by_cases hy : cell (x (Fin.last n)) = j
    · rw [h.cond_opinion_snoc hcell le_rfl zero_le_one ha n _ hy, zero_div, sub_zero,
        ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul, add_zero, Fin.init_snoc]
    · rw [h.cond_opinion_snoc_of_ne hcell le_rfl zero_le_one ha n _ hy, Fin.init_snoc]

end SmoothsWithinCells

 
theorem tendsto_shifted_average (ha : 0 < a) (b : ℝ) {s : ℕ → ℝ} {m : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * s n) atTop (𝓝 m)) :
    Tendsto (fun n : ℕ => (a + n)⁻¹ * (b + s n)) atTop (𝓝 m) := by
  have h1 : Tendsto (fun n : ℕ => (a + n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ => (a + n : ℝ)⁻¹ * b +
      (1 - a * (a + n : ℝ)⁻¹) * ((n : ℝ)⁻¹ * s n)) atTop (𝓝 (0 * b + (1 - a * 0) * m)) :=
    (h1.mul_const b).add (((h1.const_mul a).const_sub 1).mul h)
  rw [zero_mul, mul_zero, sub_zero, one_mul, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have h3 : (a + n : ℝ) ≠ 0 := by positivity
  have h4 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  field_simp
  ring

namespace SmoothsWithinCells

omit [Fintype J] in


theorem tendsto_cell (h : SmoothsWithinCells R cell c) (hcell : Measurable cell) (hc0 : 0 < c)
    (hc1 : c ≤ 1) (ha : 0 < a) {g : E → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B)
    (x : ℕ → E) (j : J) {p m : ℝ} (hp : 0 < p)
    (hv : Tendsto (fun n => empMean ((cell ⁻¹' {j}).indicator fun _ => 1) n (samplePrefix n x))
      atTop (𝓝 p))
    (hm : Tendsto (fun n => empMean ((cell ⁻¹' {j}).indicator g) n (samplePrefix n x))
      atTop (𝓝 m)) :
    Tendsto (fun n => (R.opinion n (samplePrefix n x)).real (cell ⁻¹' {j})) atTop (𝓝 p) ∧
      Tendsto (fun n => ∫ z, g z ∂(R.opinion n (samplePrefix n x))[|cell ⁻¹' {j}]) atTop
        (𝓝 (m / p)) := by
  have hav (φ : E → ℝ) (n : ℕ) : empMean φ n (samplePrefix n x) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ (x i) := by
    rw [empMean, ← Fin.sum_univ_eq_sum_range (fun i => φ (x i)) n]
    rfl
  simp only [hav] at hv hm
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ n, w n =
      (a + n) * (R.opinion n (samplePrefix n x)).real (cell ⁻¹' {j}) := ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ n, S n =
      ∫ z, g z ∂(R.opinion n (samplePrefix n x))[|cell ⁻¹' {j}] := ⟨_, fun _ => rfl⟩
  have hs (n : ℕ) : 0 < a + n := by positivity
  have hwp (n : ℕ) : 0 < w n := by
    rw [hw]
    exact mul_pos (hs n) (measureReal_cell_pos (h.cell_pos n _ j))
  have hw1 (n : ℕ) : w n =
      w 0 + ∑ i ∈ Finset.range n, (cell ⁻¹' {j}).indicator (fun _ => 1) (x i) := by
    rw [hw, hw, h.measureReal_opinion_prefix hcell hc0.le hc1 ha, Nat.cast_zero, add_zero]
  have hq : Tendsto (fun n => (R.opinion n (samplePrefix n x)).real (cell ⁻¹' {j})) atTop
      (𝓝 p) := by
    refine (tendsto_shifted_average ha (w 0) hv).congr fun n => ?_
    rw [← hw1, hw, ← mul_assoc, inv_mul_cancel₀ (hs n).ne', one_mul]
  refine ⟨hq, ?_⟩
  have hwt : Tendsto w atTop atTop := by
    refine Tendsto.congr (fun n => (hw n).symm) (Tendsto.atTop_mul_pos hp ?_ hq)
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, ∀ n, T n =
      (w 0 * S 0 + ∑ i ∈ Finset.range n, (cell ⁻¹' {j}).indicator g (x i)) / w n :=
    ⟨_, fun _ => rfl⟩
  have hwT (n : ℕ) : w n * T n =
      w 0 * S 0 + ∑ i ∈ Finset.range n, (cell ⁻¹' {j}).indicator g (x i) := by
    rw [hT, mul_div_cancel₀ _ (hwp n).ne']
  have hTt : Tendsto T atTop (𝓝 (m / p)) := by
    refine ((tendsto_shifted_average ha (w 0 * S 0) hm).div hq hp.ne').congr fun n => ?_
    have h1 := (hs n).ne'
    have h2 := (measureReal_cell_pos (h.cell_pos n (samplePrefix n x) j)).ne'
    simp only [Pi.div_apply]
    rw [hT, hw n]
    field_simp
  have hwS (n : ℕ) : w n * S n =
      (a + n) * ∫ z in cell ⁻¹' {j}, g z ∂R.opinion n (samplePrefix n x) := by
    rw [hw, hS, mul_assoc, measureReal_mul_integral_cond (h.cell_pos n _ j)]
  refine Tendsto.congr hS (tendsto_of_full_update (w := w) (T := T) (g := fun n => g (x n))
    (e := fun n => (cell ⁻¹' {j}).indicator (fun _ => 1) (x n)) hc0 hc1 (hwp 0)
    (fun n => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (fun n => Set.indicator_le_self' (fun _ _ => zero_le_one) _) (fun n => ?_) (fun n => ?_)
    (fun n => ?_) hwt hTt)
  · rw [hw1, hw1 n, Finset.sum_range_succ, add_assoc]
  · rw [hwS, hwS, samplePrefix_succ, Nat.cast_add, Nat.cast_one, ← add_assoc,
      h.setIntegral_opinion_snoc hcell hc0.le hc1 ha hg hB, hS]
  · rw [hwT, hwT, Finset.sum_range_succ, ← add_assoc]
    congr 1
    by_cases hx : x n ∈ cell ⁻¹' {j}
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]

section Sampling

variable (h : SmoothsWithinCells R cell c) (hcell : Measurable cell) (hc0 : 0 < c) (hc1 : c ≤ 1)
  (ha : 0 < a) {P : Measure E} [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0)
  {g : E → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B)
include h hcell hc0 hc1 ha hP hg hB

omit [Fintype J] in


theorem ae_tendsto_cell (j : J) : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P),
    Tendsto (fun n => (R.opinion n (samplePrefix n x)).real (cell ⁻¹' {j})) atTop
        (𝓝 (P.real (cell ⁻¹' {j}))) ∧
      Tendsto (fun n => ∫ z, g z ∂(R.opinion n (samplePrefix n x))[|cell ⁻¹' {j}]) atTop
        (𝓝 (∫ z, g z ∂P[|cell ⁻¹' {j}])) := by
  have hA : MeasurableSet (cell ⁻¹' {j}) := hcell (measurableSet_singleton j)
  have hi : Integrable g P := Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 := measureReal_cell_pos (hP j)
  filter_upwards [ae_tendsto_empMean (P := P) (measurable_const.indicator hA)
      ((integrable_const (1 : ℝ)).indicator hA),
    ae_tendsto_empMean (P := P) (hg.indicator hA) (hi.indicator hA)] with x h2 h3
  rw [integral_indicator_const _ hA, smul_eq_mul, mul_one] at h2
  rw [integral_indicator hA, ← measureReal_mul_integral_cond (hP j)] at h3
  have h4 := h.tendsto_cell hcell hc0 hc1 ha hg hB x j h1 h2 h3
  rwa [mul_div_cancel_left₀ _ h1.ne'] at h4

 
theorem ae_tendsto_integral : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P),
    Tendsto (fun n => ∫ z, g z ∂R.opinion n (samplePrefix n x)) atTop (𝓝 (∫ z, g z ∂P)) := by
  have hi (μ : Measure E) [IsFiniteMeasure μ] : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ hB)
  filter_upwards [ae_all_iff.2 fun j => h.ae_tendsto_cell hcell hc0 hc1 ha hP hg hB j] with x hx
  rw [integral_eq_sum_cond hcell P hP (hi P)]
  refine (tendsto_finsetSum Finset.univ fun j _ => (hx j).1.mul (hx j).2).congr fun n => ?_
  rw [integral_eq_sum_cond hcell _ (h.cell_pos n _) (hi _)]

end Sampling

end SmoothsWithinCells

end Cells

end CovarianceLoss.ContinuationLimit
