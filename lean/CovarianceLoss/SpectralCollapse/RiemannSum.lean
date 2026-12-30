import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import CovarianceLoss.SpectralCollapse.WindowProduct









namespace CovarianceLoss.SpectralCollapse

open Finset Filter MeasureTheory
open scoped Topology Interval

variable {L : ℝ} {g : ℝ → ℝ}

 
theorem abs_integral_cell_sub_le {x y v ε : ℝ} (hxy : x ≤ y)
    (hg : ContinuousOn g (Set.Icc x y)) (h : ∀ t ∈ Set.Icc x y, |g t - v| ≤ ε) :
    |(∫ t in x..y, g t) - (y - x) * v| ≤ ε * (y - x) := by
  have hi : IntervalIntegrable g volume x y := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hxy]
  have h1 : (∫ t in x..y, g t) - (y - x) * v = ∫ t in x..y, (g t - v) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul]
  rw [h1, ← Real.norm_eq_abs]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := ε)
    (f := fun t => g t - v) fun t ht => by
      rw [Set.uIoc_of_le hxy] at ht
      exact h t (Set.Ioc_subset_Icc_self ht)
  rwa [abs_of_nonneg (by linarith)] at h2

 
theorem tendsto_window_average (hL : 1 ≤ L) (hg : ContinuousOn g (Set.Ioc 0 1)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Ico ⌊(n : ℝ) / L⌋₊ n, g (((i : ℝ) + 1) / n)) atTop
      (𝓝 (∫ x in L⁻¹..1, g x)) := by
  have hL0 : 0 < L := by linarith
  set c := (2 * L)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hcL : c ≤ L⁻¹ := inv_anti₀ hL0 (by linarith)
  have hL1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hgc : ContinuousOn g (Set.Icc c 1) := hg.mono fun x hx => ⟨hc0.trans_le hx.1, hx.2⟩
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hgc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 ⟨hcL.trans hL1, le_rfl⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδg⟩ := huc (ε / 3) (by positivity)
  have hev1 : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ < δ :=
    tendsto_inv_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hδ)
  have hev2 : ∀ᶠ n : ℕ in atTop, M * (n : ℝ)⁻¹ < ε / 3 := by
    have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul M
    rw [mul_zero] at h
    exact h.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hev1.and hev2).and (eventually_window L))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN n hn
  set k := ⌊(n : ℝ) / L⌋₊ with hk
  have hn0 : (0 : ℝ) < n := by linarith
  have hkn : k ≤ n := floor_le_self hL n
  have hck : c ≤ (k : ℝ) / n := by
    rw [le_div_iff₀ hn0]
    calc c * n = (n : ℝ) / (2 * L) := by rw [hc, inv_mul_eq_div]
      _ ≤ k := half_div_le_floor hL h3
  have hkL : (k : ℝ) / n ≤ L⁻¹ := by
    rw [div_le_iff₀ hn0, inv_mul_eq_div]
    exact Nat.floor_le (by positivity)
  have hkL' : L⁻¹ - (k : ℝ) / n ≤ (n : ℝ)⁻¹ := by
    have h := (Nat.lt_floor_add_one ((n : ℝ) / L)).le
    rw [← hk] at h
    have h' : L⁻¹ ≤ ((k : ℝ) + 1) / n := by
      rw [le_div_iff₀ hn0, inv_mul_eq_div]
      exact h
    rw [add_div, one_div] at h'
    linarith
  have hcell (i : ℕ) (hi : i ∈ Ico k n) :
      Set.Icc ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n) ⊆ Set.Icc c 1 := by
    rw [mem_Ico] at hi
    refine Set.Icc_subset_Icc (hck.trans (div_le_div_of_nonneg_right ?_ hn0.le)) ?_
    · exact_mod_cast hi.1
    · rw [div_le_one hn0]
      exact_mod_cast hi.2
  have hle (i : ℕ) : (i : ℝ) / n ≤ ((i + 1 : ℕ) : ℝ) / n :=
    div_le_div_of_nonneg_right (by push_cast; linarith) hn0.le
  have hwidth (i : ℕ) : ((i + 1 : ℕ) : ℝ) / n - (i : ℝ) / n = (n : ℝ)⁻¹ := by
    push_cast
    field_simp
    ring
  have hsum : ∑ i ∈ Ico k n, ∫ x in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), g x =
      ∫ x in ((k : ℝ) / n)..1, g x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals_Ico (f := g) (μ := volume)
      (a := fun i : ℕ => (i : ℝ) / n) hkn fun i hi => by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (hle i)]
        exact hgc.mono (hcell i (mem_Ico.2 hi))
    rw [h, div_self hn0.ne']
  have hsplit : (∫ x in ((k : ℝ) / n)..1, g x) =
      (∫ x in ((k : ℝ) / n)..L⁻¹, g x) + ∫ x in L⁻¹..1, g x := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hkL]
      exact hgc.mono (Set.Icc_subset_Icc hck hL1)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hL1]
      exact hgc.mono (Set.Icc_subset_Icc hcL le_rfl)
  have hend : |∫ x in ((k : ℝ) / n)..L⁻¹, g x| ≤ M * (n : ℝ)⁻¹ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k : ℝ) / n) (b := L⁻¹)
      (C := M) (f := g) fun x hx => by
        rw [Set.uIoc_of_le hkL] at hx
        exact hM x ⟨hck.trans hx.1.le, hx.2.trans hL1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (a := L⁻¹ - (k : ℝ) / n) (by linarith)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hkL' hM0)
  have hcells : |(∑ i ∈ Ico k n, ∫ x in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), g x) -
      (n : ℝ)⁻¹ * ∑ i ∈ Ico k n, g (((i : ℝ) + 1) / n)| ≤ ε / 3 := by
    rw [mul_sum, ← sum_sub_distrib]
    calc |∑ i ∈ Ico k n, ((∫ x in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), g x) -
          (n : ℝ)⁻¹ * g (((i : ℝ) + 1) / n))|
        ≤ ∑ i ∈ Ico k n, |(∫ x in ((i : ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), g x) -
          (n : ℝ)⁻¹ * g (((i : ℝ) + 1) / n)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Ico k n, ε / 3 * (n : ℝ)⁻¹ := by
          refine sum_le_sum fun i hi => ?_
          have h := abs_integral_cell_sub_le (g := g) (v := g (((i : ℝ) + 1) / n)) (ε := ε / 3)
            (hle i) (hgc.mono (hcell i hi)) fun t ht => by
              have ht1 := hcell i hi ht
              have ht2 : ((i : ℝ) + 1) / n ∈ Set.Icc c 1 := by
                refine hcell i hi ⟨?_, ?_⟩
                · have := hle i
                  push_cast at this
                  exact this
                · push_cast
                  exact le_rfl
              refine (le_of_lt ?_)
              rw [← Real.dist_eq]
              refine hδg t ht1 _ ht2 ?_
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg]
              · have h5 := hwidth i
                have h6 := ht.1
                push_cast at h5
                linarith
              · have h6 := ht.2
                push_cast at h6
                linarith
          rwa [hwidth] at h
      _ = ((n - k : ℕ) : ℝ) * (ε / 3 * (n : ℝ)⁻¹) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (ε / 3 * (n : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.sub_le n k
      _ = ε / 3 := by field_simp
  rw [hsum, hsplit] at hcells
  rw [Real.dist_eq]
  have h7 : (n : ℝ)⁻¹ * ∑ i ∈ Ico k n, g (((i : ℝ) + 1) / n) - ∫ x in L⁻¹..1, g x =
      -(((∫ x in ((k : ℝ) / n)..L⁻¹, g x) + ∫ x in L⁻¹..1, g x) -
        (n : ℝ)⁻¹ * ∑ i ∈ Ico k n, g (((i : ℝ) + 1) / n)) + ∫ x in ((k : ℝ) / n)..L⁻¹, g x := by
    ring
  rw [h7]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_neg]
  linarith

 
theorem tendsto_window_average_of_uniform (hL : 1 ≤ L) (hg : ContinuousOn g (Set.Ioc 0 1))
    {u : ℕ → ℕ → ℝ} (hu : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i ∈ Ico ⌊(n : ℝ) / L⌋₊ n,
      |u n i - g (((i : ℝ) + 1) / n)| ≤ ε) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Ico ⌊(n : ℝ) / L⌋₊ n, u n i) atTop
      (𝓝 (∫ x in L⁻¹..1, g x)) := by
  have h1 := tendsto_window_average hL hg
  have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Ico ⌊(n : ℝ) / L⌋₊ n, u n i -
      (n : ℝ)⁻¹ * ∑ i ∈ Ico ⌊(n : ℝ) / L⌋₊ n, g (((i : ℝ) + 1) / n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hu (ε / 2) (by positivity)).and (eventually_gt_atTop 0))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h3, h4⟩ := hN n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h4
    rw [Real.dist_eq, sub_zero, ← mul_sub, ← sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.2 hn0.le)]
    calc (n : ℝ)⁻¹ * |∑ i ∈ Ico ⌊(n : ℝ) / L⌋₊ n, (u n i - g (((i : ℝ) + 1) / n))|
        ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Ico ⌊(n : ℝ) / L⌋₊ n, ε / 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn0.le)
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h3)
      _ = (n : ℝ)⁻¹ * (((n - ⌊(n : ℝ) / L⌋₊ : ℕ) : ℝ) * (ε / 2)) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (ε / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn0.le)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.sub_le _ _
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have h3 := h2.add h1
  simpa using h3

end CovarianceLoss.SpectralCollapse
