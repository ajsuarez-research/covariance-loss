import CovarianceLoss.GaussianInterval.TriggerSeries
import CovarianceLoss.GaussianInterval.TriggerStates
import Mathlib.Analysis.Complex.ExponentialBounds











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Real

 
theorem one_sub_stdCDF_five_le : 1 - stdCDF 5 ≤ 1 / 10 ^ 6 := by
  have h1 := one_sub_stdCDF_lt (x := 5) (by norm_num)
  have h2 : Real.exp (-5 ^ 2 / 2) ≤ Real.exp (-1) ^ 12 := by
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by norm_num)
  have h3 : Real.exp (-1) ^ 12 ≤ (0.3678794412 : ℝ) ^ 12 :=
    pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le 12
  have h4 := inv_sqrt_two_pi_mem.2
  refine h1.le.trans ?_
  rw [stdPDF_eq]
  calc (√(2 * π))⁻¹ * Real.exp (-5 ^ 2 / 2) / 5
      ≤ 0.39894228041 * (0.3678794412 : ℝ) ^ 12 / 5 := by
        refine div_le_div_of_nonneg_right (mul_le_mul h4.le (h2.trans h3) (Real.exp_pos _).le
          (by norm_num)) (by norm_num)
    _ ≤ 1 / 10 ^ 6 := by norm_num




abbrev CutoffCheck (e κ₁ κ₂ : ℚ) (m₁ m₂ : ℕ) (lo hi : ℚ) : Prop :=
  (0 ≤ ((m₁ : ℚ) - e) * tailCoeff e κ₁ m₁ ∧ 0 ≤ ((m₁ : ℚ) + 1 - e) * tailCoeff e κ₁ (m₁ + 1) ∧
    tailValue e κ₁ (m₁ + 2) 5 ≤ 0 ∧ 1 / 40 < tailValue e κ₁ (m₁ + 2) lo) ∧
  (((m₂ : ℚ) - e) * tailCoeff e κ₂ m₂ ≤ 0 ∧ ((m₂ : ℚ) + 1 - e) * tailCoeff e κ₂ (m₂ + 1) ≤ 0 ∧
    1 / 10 ^ 6 ≤ tailValue e κ₂ (m₂ + 2) 5 ∧ tailValue e κ₂ (m₂ + 2) hi < 1 / 40)

theorem cutoff_mem_of_check {η : ℝ} (hη : 0 < η) {e κ₁ κ₂ : ℚ} {m₁ m₂ : ℕ} {lo hi : ℚ}
    (he : (e : ℝ) = 2 * η) (hlo : lo ∈ Icc (0 : ℚ) 5) (hhi : hi ∈ Icc (0 : ℚ) 5)
    (h : CutoffCheck e κ₁ κ₂ m₁ m₂ lo hi) {c : ℝ}
    (hc : (triggerLaw 1 η 1).real (Iic c) = 1 - 1 / 20 / 2) : c ∈ Ioo (lo : ℝ) hi := by
  have := isProbabilityMeasureBeta one_pos hη
  have := isProbabilityMeasure_triggerLaw one_pos hη 1
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h
  have h40 : ((1 / 40 : ℚ) : ℝ) = 1 / 40 := by norm_num
  have hlo' : (lo : ℝ) ∈ Icc (0 : ℝ) 5 := ⟨by exact_mod_cast hlo.1, by exact_mod_cast hlo.2⟩
  have hhi' : (hi : ℝ) ∈ Icc (0 : ℝ) 5 := ⟨by exact_mod_cast hhi.1, by exact_mod_cast hhi.2⟩
  have h3' : tailPoly e κ₁ (m₁ + 2) 5 ≤ 0 := by
    have h9 := cast_tailValue e κ₁ (m₁ + 2) 5
    rw [Rat.cast_ofNat] at h9
    rw [← h9]
    exact_mod_cast h3
  have h7' : 1 - stdCDF 5 ≤ tailPoly e κ₂ (m₂ + 2) 5 := by
    have h9 := cast_tailValue e κ₂ (m₂ + 2) 5
    rw [Rat.cast_ofNat] at h9
    rw [← h9]
    refine one_sub_stdCDF_five_le.trans ?_
    have h10 := (Rat.cast_le (K := ℝ)).2 h7
    rwa [show ((1 / 10 ^ 6 : ℚ) : ℝ) = 1 / 10 ^ 6 by norm_num] at h10
  have hL : (1 / 40 : ℝ) < mixtureTail η lo := by
    refine lt_of_lt_of_le ?_ (tailPoly_le_mixtureTail hη he h1 h2 h3' hlo')
    rw [← cast_tailValue, ← h40]
    exact Rat.cast_lt.2 h4
  have hU : mixtureTail η hi < 1 / 40 := by
    refine lt_of_le_of_lt (mixtureTail_le_tailPoly hη he h5 h6 (by norm_num) h7' hhi') ?_
    rw [← cast_tailValue, ← h40]
    exact Rat.cast_lt.2 h8
  rw [mixtureTail_eq hη] at hL hU
  constructor
  · by_contra hcon
    have h9 := measureReal_mono (μ := triggerLaw 1 η 1) (Iic_subset_Iic.2 (not_lt.1 hcon))
    linarith
  · by_contra hcon
    have h9 := measureReal_mono (μ := triggerLaw 1 η 1) (Iic_subset_Iic.2 (not_lt.1 hcon))
    linarith

theorem check_quarter : CutoffCheck (1 / 2) 0.52303 0.52302 74 76 1.7959 1.7962 := by
  decide +kernel

theorem check_half : CutoffCheck 1 0.626658 0.626656 77 75 1.6641 1.6642 := by
  decide +kernel

theorem check_one : CutoffCheck 2 0.797885 0.797884 72 70 1.4646 1.4648 := by
  decide +kernel

theorem check_two : CutoffCheck 4 1.063847 1.063846 62 64 1.2108 1.210855 := by
  decide +kernel

 
theorem abs_two_mul_stdCDF_sub_lt {c lo hi p : ℝ} (hc : c ∈ Ioo lo hi)
    (h1 : p - 0.00005 < 2 * stdCDF lo - 1) (h2 : 2 * stdCDF hi - 1 < p + 0.00005) :
    |2 * stdCDF c - 1 - p| < 0.00005 := by
  have h3 := strictMono_stdCDF hc.1
  have h4 := strictMono_stdCDF hc.2
  rw [abs_lt]
  constructor <;> linarith



theorem limiting_coverage_95 {η p c : ℝ}
    (h : (η = 1 / 4 ∧ p = 0.9275) ∨ (η = 1 / 2 ∧ p = 0.9039) ∨ (η = 1 ∧ p = 0.8570) ∨
      (η = 2 ∧ p = 0.7740))
    (hc : (triggerLaw 1 η 1).real (Iic c) = 1 - 1 / 20 / 2) :
    |2 * stdCDF c - 1 - p| < 0.00005 := by
  have h0 := inv_sqrt_two_pi_mem
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine abs_two_mul_stdCDF_sub_lt (cutoff_mem_of_check (by norm_num) (by norm_num)
      (by constructor <;> norm_num) (by constructor <;> norm_num) check_quarter hc) ?_ ?_
    · have h1 := cdfPoly_even_le 5 (x := ((1.7959 : ℚ) : ℝ)) (by norm_num)
      have h2 : (1.1624 : ℝ) < cdfPoly (2 * 5) ((1.7959 : ℚ) : ℝ) := by
        norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
      nlinarith [h0.1, h0.2]
    · have h1 := le_cdfPoly_odd 5 (x := ((1.7962 : ℚ) : ℝ)) (by norm_num)
      have h2 : cdfPoly (2 * 5 + 1) ((1.7962 : ℚ) : ℝ) < (1.1625 : ℝ) := by
        norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
      nlinarith [h0.1, h0.2]
  · refine abs_two_mul_stdCDF_sub_lt (cutoff_mem_of_check (by norm_num) (by norm_num)
      (by constructor <;> norm_num) (by constructor <;> norm_num) check_half hc) ?_ ?_
    · have h1 := cdfPoly_even_le 4 (x := ((1.6641 : ℚ) : ℝ)) (by norm_num)
      have h2 : (1.13285 : ℝ) < cdfPoly (2 * 4) ((1.6641 : ℚ) : ℝ) := by
        norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
      nlinarith [h0.1, h0.2]
    · have h1 := le_cdfPoly_odd 4 (x := ((1.6642 : ℚ) : ℝ)) (by norm_num)
      have h2 : cdfPoly (2 * 4 + 1) ((1.6642 : ℚ) : ℝ) < (1.13291 : ℝ) := by
        norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
      nlinarith [h0.1, h0.2]
  · refine abs_two_mul_stdCDF_sub_lt (cutoff_mem_of_check (by norm_num) (by norm_num)
      (by constructor <;> norm_num) (by constructor <;> norm_num) check_one hc) ?_ ?_
    · have h1 := cdfPoly_even_le 4 (x := ((1.4646 : ℚ) : ℝ)) (by norm_num)
      have h2 : (1.07404 : ℝ) < cdfPoly (2 * 4) ((1.4646 : ℚ) : ℝ) := by
        norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
      nlinarith [h0.1, h0.2]
    · have h1 := le_cdfPoly_odd 4 (x := ((1.4648 : ℚ) : ℝ)) (by norm_num)
      have h2 : cdfPoly (2 * 4 + 1) ((1.4648 : ℚ) : ℝ) < (1.07413 : ℝ) := by
        norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
      nlinarith [h0.1, h0.2]
  · refine abs_two_mul_stdCDF_sub_lt (cutoff_mem_of_check (by norm_num) (by norm_num)
      (by constructor <;> norm_num) (by constructor <;> norm_num) check_two hc) ?_ ?_
    · have h1 := cdfPoly_even_le 4 (x := ((1.2108 : ℚ) : ℝ)) (by norm_num)
      have h2 : (0.9701 : ℝ) < cdfPoly (2 * 4) ((1.2108 : ℚ) : ℝ) := by
        norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
      nlinarith [h0.1, h0.2]
    · have h1 := le_cdfPoly_odd 4 (x := ((1.210855 : ℚ) : ℝ)) (by norm_num)
      have h2 : cdfPoly (2 * 4 + 1) ((1.210855 : ℚ) : ℝ) < (0.970127 : ℝ) := by
        norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
      nlinarith [h0.1, h0.2]



theorem ThreeState.tendsto_coverage_95 {a : ℝ} (Q₀ : Measure (Fin 3)) [IsProbabilityMeasure Q₀]
    (ha : 0 < a) {p : ℝ}
    (h : (a * Q₀.real {2} = 1 / 4 ∧ p = 0.9275) ∨ (a * Q₀.real {2} = 1 / 2 ∧ p = 0.9039) ∨
      (a * Q₀.real {2} = 1 ∧ p = 0.8570) ∨ (a * Q₀.real {2} = 2 ∧ p = 0.7740)) :
    ∃ L : ℝ, |L - p| < 0.00005 ∧ Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => law)
      {ω | ∫ y, contrast y ∂law ∈
        equalTailed ((rule Q₀ ha).terminalLaw contrast n (samplePrefix n ω)) (1 / 20)}) atTop
      (𝓝 (ENNReal.ofReal L)) := by
  have hη : 0 < a * Q₀.real {2} := by
    rcases h with h | h | h | h <;> rw [h.1] <;> norm_num
  obtain ⟨c, hc, -, h1, -⟩ := (terminal_mixture_and_strict_undercoverage Q₀ ha hη).2.2 (1 / 20)
    ⟨by norm_num, by norm_num⟩
  exact ⟨2 * stdCDF c - 1, limiting_coverage_95 h hc.2, h1⟩

end CovarianceLoss.GaussianInterval
