import Probability.Gaussian
import Probability.Integrability
import CovarianceLoss.Intervention.LevelMoments
import CovarianceLoss.Intervention.ExactMeanSquare
import CovarianceLoss.Intervention.GaussianKernel
import CovarianceLoss.Intervention.PowerSchedule

















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Finset RatPoly
open CovarianceLoss.GaussianInterval
open scoped NNReal

 

 
theorem integral_sin_gaussianReal (m : ℝ) :
    ∫ x, Real.sin x ∂(gaussianReal m 1) = Real.exp (-1 / 2) * Real.sin m := by
  have hm : (gaussianReal 0 (1 : ℝ≥0)).map (fun x : ℝ => x + m) = gaussianReal m 1 := by
    rw [gaussianReal_map_add_const, zero_add]
  have hg : Measurable (fun x : ℝ => x + m) := by fun_prop
  rw [← hm, integral_map hg.aemeasurable Real.continuous_sin.aestronglyMeasurable]
  simpa only [one_mul, one_pow, NNReal.coe_one, mul_one, neg_div] using
    (Agreement.Probability.integral_sin_gaussianReal 1 m 1)

theorem integrable_of_abs_le {P : Measure ℝ} [IsProbabilityMeasure P] {G : ℝ → ℝ}
    (hG : Measurable G) {C : ℝ} (hC : ∀ x, |G x| ≤ C) : Integrable G P :=
  Agreement.Probability.integrable_of_abs_le hG hC

 
theorem integral_sin_sq_gaussianReal_half :
    ∫ x, Real.sin x ^ 2 ∂(gaussianReal (1 / 2) 1) =
      1 / 2 - Real.exp (-2) * Real.cos 1 / 2 := by
  have h1 := integral_cos_mul_gaussianReal 2 (1 / 2)
  have h2 : Integrable (fun x : ℝ => Real.cos (2 * x)) (gaussianReal (1 / 2) 1) :=
    integrable_of_abs_le (by fun_prop) fun x => Real.abs_cos_le_one _
  have h3 : (fun x : ℝ => Real.sin x ^ 2) = fun x => 1 / 2 - Real.cos (2 * x) / 2 :=
    funext Real.sin_sq_eq_half_sub
  rw [h3, integral_sub (integrable_const _) (h2.div_const 2), integral_const, probReal_univ,
    one_smul, integral_div, h1]
  norm_num

theorem abs_integral_sin_half_sub_le :
    |∫ x, Real.sin x ∂(gaussianReal (1 / 2) 1) - 0.2907862882| ≤ 2 / 10 ^ 7 := by
  rw [integral_sin_gaussianReal]
  have hx : Real.exp (-1 / 2) * Real.exp (-1 / 2) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  have hx0 := Real.exp_pos (-1 / 2)
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hs := abs_le.1 abs_sin_half_sub_le
  norm_num at hs
  set x := Real.exp (-1 / 2)
  set c := Real.sin (1 / 2)
  have h1 : x < 0.60653067 := by
    by_contra h
    push Not at h
    have h2 : (0.60653067 : ℝ) * 0.60653067 ≤ x * x := mul_self_le_mul_self (by norm_num) h
    nlinarith
  have h2 : 0.60653065 < x := by
    by_contra h
    push Not at h
    have h2 : x * x ≤ 0.60653065 * 0.60653065 := mul_self_le_mul_self hx0.le h
    nlinarith
  rw [abs_le]
  norm_num
  constructor <;> nlinarith [hs.1, hs.2]

theorem abs_integral_sin_sq_half_sub_le :
    |∫ x, Real.sin x ^ 2 ∂(gaussianReal (1 / 2) 1) - 0.4634390172| ≤ 2 / 10 ^ 7 := by
  rw [integral_sin_sq_gaussianReal_half]
  have hx : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  have hx0 := Real.exp_pos (-2)
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hc1 := Real.sum_lt_cos (x := 1) (by norm_num) (n := 6) (by decide) (by norm_num)
  have hc2 := Real.cos_lt_sum (x := 1) (by norm_num) (n := 7) (by decide) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hc1 hc2
  have h3 : (2.7182818283 : ℝ) * 2.7182818283 ≤ Real.exp 1 * Real.exp 1 :=
    mul_self_le_mul_self (by norm_num) he1.le
  have h4 : Real.exp 1 * Real.exp 1 ≤ 2.7182818286 * 2.7182818286 :=
    mul_self_le_mul_self (Real.exp_pos 1).le he2.le
  set x := Real.exp (-2)
  set c := Real.cos 1
  set E := Real.exp 1 * Real.exp 1
  have h1 : x < 0.135335284 := by
    by_contra h
    push Not at h
    have h5 := mul_le_mul h h3 (by norm_num) hx0.le
    norm_num at h5
    linarith
  have h2 : 0.135335283 < x := by
    by_contra h
    push Not at h
    have h5 := mul_le_mul h h4 (by positivity) (by norm_num)
    norm_num at h5
    linarith
  rw [abs_le]
  norm_num
  constructor <;> nlinarith

 

 
theorem powerSchedule_fifth {i L : ℕ} (h1 : 2 ^ (5 * L) - 1 ≤ i) (h2 : i < 2 ^ (5 * (L + 1)) - 1) :
    powerSchedule (1 / 5) i = L := by
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h3 : (2 : ℝ) ^ (5 * L) ≤ (i : ℝ) + 1 := by
    have h : 2 ^ (5 * L) ≤ i + 1 := by lia
    exact_mod_cast h
  have h4 : (i : ℝ) + 1 < (2 : ℝ) ^ (5 * (L + 1)) := by
    have h : i + 1 < 2 ^ (5 * (L + 1)) := by lia
    exact_mod_cast h
  have h5 : ((5 * L : ℕ) : ℝ) ≤ Real.logb 2 ((i : ℝ) + 1) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hi, Real.rpow_natCast]
    exact h3
  have h6 : Real.logb 2 ((i : ℝ) + 1) < ((5 * (L + 1) : ℕ) : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two hi, Real.rpow_natCast]
    exact h4
  push_cast at h5 h6
  rw [powerSchedule, Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) L])]
  constructor <;> linarith

 
def levelCount (n j : ℕ) : ℕ := min n (2 ^ (5 * (j + 1)) - 1) - min n (2 ^ (5 * j) - 1)

theorem sum_powerSchedule_fifth (F : ℕ → ℝ) (n L : ℕ) :
    ∑ i ∈ range (min n (2 ^ (5 * L) - 1)), F (powerSchedule (1 / 5) i) =
      ∑ j ∈ range L, (levelCount n j : ℝ) * F j := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 : 2 ^ (5 * L) - 1 ≤ 2 ^ (5 * (L + 1)) - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (by lia)) 1
    have h2 : min n (2 ^ (5 * L) - 1) ≤ min n (2 ^ (5 * (L + 1)) - 1) := by lia
    rw [← sum_range_add_sum_Ico _ h2, ih, sum_range_succ]
    refine congrArg _ ?_
    have h3 : ∀ i ∈ Ico (min n (2 ^ (5 * L) - 1)) (min n (2 ^ (5 * (L + 1)) - 1)),
        F (powerSchedule (1 / 5) i) = F L := fun i hi => by
      rw [mem_Ico] at hi
      rw [powerSchedule_fifth (L := L) (by lia) (by lia)]
    rw [sum_congr rfl h3, sum_const, Nat.card_Ico, nsmul_eq_mul, levelCount]

theorem sum_powerSchedule_fifth_of_le (F : ℕ → ℝ) {n : ℕ} (hn : n ≤ 2 ^ 20 - 1) :
    ∑ i ∈ range n, F (powerSchedule (1 / 5) i) = ∑ j ∈ range 4, (levelCount n j : ℝ) * F j := by
  have h := sum_powerSchedule_fifth F n 4
  rwa [min_eq_left (by simpa using hn)] at h

 

section Panel



def driftValue (j : ℕ) : ℚ :=
  [-0.0209949510, -0.0054711749, -0.0013815803, -0.0003462518].getD j 0

@[inherit_doc driftValue]
def squareValue (j : ℕ) : ℚ := [0.4185408994, 0.4513810515, 0.4603673977, 0.4626674413].getD j 0

@[inherit_doc driftValue]
def crossValue (j : ℕ) : ℚ := [0.4204378852, 0.4519398721, 0.4605134466, 0.4627043708].getD j 0

 
noncomputable def levelDrift (j : ℕ) : ℝ :=
  ∫ y, (smoothedSin j y - Real.sin y) ∂(gaussianReal (1 / 2) 1)

 
theorem level_values {j : ℕ} (hj : j < 4) :
    |levelDrift j - driftValue j| ≤ 2 / 10 ^ 7 ∧
      |∫ y, smoothedSin j y ^ 2 ∂(gaussianReal (1 / 2) 1) - squareValue j| ≤ 2 / 10 ^ 7 ∧
      |∫ y, smoothedSin j y * Real.sin y ∂(gaussianReal (1 / 2) 1) - crossValue j| ≤
        2 / 10 ^ 7 := by
  have key {u N : ℕ} (hu : u * 2 ^ j = 8) (hN : N * u = 88) {b g x : ℚ}
      (h : levelOk u N b g x = true) (hb : |0.39894228 * b - driftValue j| ≤ 3 / 10 ^ 8)
      (hg : |0.39894228 * g - squareValue j| ≤ 3 / 10 ^ 8)
      (hx : |0.39894228 * x - crossValue j| ≤ 3 / 10 ^ 8) (hb1 : |b| ≤ 2) (hg1 : |g| ≤ 2)
      (hx1 : |x| ≤ 2) :
      |levelDrift j - driftValue j| ≤ 2 / 10 ^ 7 ∧
        |∫ y, smoothedSin j y ^ 2 ∂(gaussianReal (1 / 2) 1) - squareValue j| ≤ 2 / 10 ^ 7 ∧
        |∫ y, smoothedSin j y * Real.sin y ∂(gaussianReal (1 / 2) 1) - crossValue j| ≤
          2 / 10 ^ 7 := by
    have hs := normalConst_bounds
    have aux {v : ℝ} {b c : ℚ} (h1 : |v - normalConst * b| ≤ 13 / 10 ^ 8)
        (h2 : |0.39894228 * b - c| ≤ 3 / 10 ^ 8) (h3 : |b| ≤ 2) : |v - c| ≤ 2 / 10 ^ 7 := by
      have h2' : |(0.39894228 : ℝ) * b - c| ≤ 3 / 10 ^ 8 := by
        have h4 : ((|0.39894228 * b - c| : ℚ) : ℝ) ≤ ((3 / 10 ^ 8 : ℚ) : ℝ) := by
          exact_mod_cast h2
        push_cast at h4
        exact h4
      have h3' : |(b : ℝ)| ≤ 2 := by exact_mod_cast h3
      have h5 : |(normalConst - 0.39894228) * (b : ℝ)| ≤ 1 / 10 ^ 9 * 2 := by
        rw [abs_mul]
        refine mul_le_mul ?_ h3' (abs_nonneg _) (by positivity)
        rw [abs_le]
        norm_num at hs ⊢
        constructor <;> linarith [hs.1, hs.2]
      have h6 := abs_le.1 h1
      have h7 := abs_le.1 h2'
      have h8 := abs_le.1 h5
      rw [abs_le]
      constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]
    obtain ⟨m1, m2, m3⟩ := level_moments hu hN h
    exact ⟨aux m1 hb hb1, aux m2 hg hg1, aux m3 hx hx1⟩
  interval_cases j
  · exact key (by norm_num) (by norm_num) levelOk_zero (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key (by norm_num) (by norm_num) levelOk_one (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key (by norm_num) (by norm_num) levelOk_two (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key (by norm_num) (by norm_num) levelOk_three (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

 
theorem variance_level (j : ℕ) (ε : ℝ) :
    Var[fun y => smoothedSin j y - Real.sin y - ε * Real.sin y; gaussianReal (1 / 2) 1] =
      ∫ y, smoothedSin j y ^ 2 ∂(gaussianReal (1 / 2) 1) -
        2 * (1 + ε) * ∫ y, smoothedSin j y * Real.sin y ∂(gaussianReal (1 / 2) 1) +
        (1 + ε) ^ 2 * ∫ y, Real.sin y ^ 2 ∂(gaussianReal (1 / 2) 1) -
        (levelDrift j - ε * ∫ y, Real.sin y ∂(gaussianReal (1 / 2) 1)) ^ 2 := by
  have hm := measurable_smoothedSin j
  have hs : Measurable Real.sin := Real.measurable_sin
  have hle := abs_smoothedSin_le j
  have hR : MemLp (smoothedSin j) 2 (gaussianReal (1 / 2) 1) :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hle)
  have hS : MemLp Real.sin 2 (gaussianReal (1 / 2) 1) :=
    MemLp.of_bound hs.aestronglyMeasurable 1 (ae_of_all _ Real.abs_sin_le_one)
  have hX : MemLp (fun y => smoothedSin j y - Real.sin y - ε * Real.sin y) 2
      (gaussianReal (1 / 2) 1) := (hR.sub hS).sub (hS.const_mul ε)
  have h1 := variance_eq_sub hX
  have hi1 : Integrable (fun y => smoothedSin j y ^ 2) (gaussianReal (1 / 2) 1) := hR.integrable_sq
  have hi2 : Integrable (fun y => smoothedSin j y * Real.sin y) (gaussianReal (1 / 2) 1) :=
    hR.integrable_mul hS
  have hi3 : Integrable (fun y => Real.sin y ^ 2) (gaussianReal (1 / 2) 1) := hS.integrable_sq
  have h2 : ∫ y, (smoothedSin j y - Real.sin y - ε * Real.sin y) ^ 2 ∂(gaussianReal (1 / 2) 1) =
      ∫ y, smoothedSin j y ^ 2 ∂(gaussianReal (1 / 2) 1) -
        2 * (1 + ε) * ∫ y, smoothedSin j y * Real.sin y ∂(gaussianReal (1 / 2) 1) +
        (1 + ε) ^ 2 * ∫ y, Real.sin y ^ 2 ∂(gaussianReal (1 / 2) 1) := by
    have hi4 : Integrable (fun y => smoothedSin j y ^ 2 -
        2 * (1 + ε) * (smoothedSin j y * Real.sin y)) (gaussianReal (1 / 2) 1) :=
      hi1.sub (hi2.const_mul _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi1 (hi2.const_mul _),
      ← integral_add hi4 (hi3.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ring
  have h3 : ∫ y, (smoothedSin j y - Real.sin y - ε * Real.sin y) ∂(gaussianReal (1 / 2) 1) =
      levelDrift j - ε * ∫ y, Real.sin y ∂(gaussianReal (1 / 2) 1) := by
    have hi4 : Integrable (fun y => smoothedSin j y - Real.sin y) (gaussianReal (1 / 2) 1) :=
      (hR.sub hS).integrable one_le_two
    rw [integral_sub hi4 ((hS.integrable one_le_two).const_mul ε), integral_const_mul, levelDrift]
  have h4 : Var[fun y => smoothedSin j y - Real.sin y - ε * Real.sin y; gaussianReal (1 / 2) 1] =
      ∫ y, (smoothedSin j y - Real.sin y - ε * Real.sin y) ^ 2 ∂(gaussianReal (1 / 2) 1) -
        (∫ y, (smoothedSin j y - Real.sin y - ε * Real.sin y) ∂(gaussianReal (1 / 2) 1)) ^ 2 := h1
  rw [h4, h2, h3]

 
noncomputable def panelRule {γ : ℝ} (hγ : 0 ≤ γ) : HarmonicRule ℝ 2 :=
  (dyadicGrid volume_ac_gaussian (monotone_powerSchedule hγ)).rule two_pos

 
noncomputable def panelMeanSquare {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) : ℝ :=
  ∫ ω, n * (∫ y, Real.sin y ∂((panelRule hγ).opinion n (samplePrefix n ω)) -
    empiricalMean Real.sin n (samplePrefix n ω)) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => gaussianReal (1 / 2) 1)

 
theorem panelMeanSquare_eq_sum {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (hn : 0 < n) :
    panelMeanSquare hγ n = n / (2 + n) ^ 2 *
      ((-2 * ∫ y, Real.sin y ∂(gaussianReal (1 / 2) 1) +
          ∑ i ∈ range n, levelDrift (powerSchedule γ i)) ^ 2 +
        ∑ i ∈ range n, Var[fun y => smoothedSin (powerSchedule γ i) y - Real.sin y -
          2 / n * Real.sin y; gaussianReal (1 / 2) 1]) := by
  have h1 := integral_sq_centering_nestedRule (P := gaussianReal (1 / 2) 1) (a := 2) two_pos
    (dyadicGrid volume_ac_gaussian (monotone_powerSchedule hγ)).nestedKernels
    Real.measurable_sin Real.abs_sin_le_one hn
  have h2 : ∫ y, Real.sin y ∂(gaussianReal 0 1) = 0 := by
    rw [integral_sin_gaussianReal, Real.sin_zero, mul_zero]
  rw [h2, zero_sub, mul_neg, ← neg_mul] at h1
  exact h1

theorem fifth_nonneg : (0 : ℝ) ≤ 1 / 5 := by norm_num

 
theorem panelMeanSquare_fifth {n : ℕ} (hn : 0 < n) (hn' : n ≤ 2 ^ 20 - 1) :
    panelMeanSquare fifth_nonneg n = n / (2 + n) ^ 2 *
      ((-2 * ∫ y, Real.sin y ∂(gaussianReal (1 / 2) 1) +
          ∑ j ∈ range 4, (levelCount n j : ℝ) * levelDrift j) ^ 2 +
        ∑ j ∈ range 4, (levelCount n j : ℝ) *
          Var[fun y => smoothedSin j y - Real.sin y - 2 / n * Real.sin y;
            gaussianReal (1 / 2) 1]) := by
  rw [← sum_powerSchedule_fifth_of_le _ hn', ← sum_powerSchedule_fifth_of_le (fun j =>
    Var[fun y => smoothedSin j y - Real.sin y - 2 / n * Real.sin y; gaussianReal (1 / 2) 1]) hn']
  exact panelMeanSquare_eq_sum fifth_nonneg hn

 

 
def varValue (ε : ℚ) (j : ℕ) : ℚ :=
  squareValue j - 2 * (1 + ε) * crossValue j + (1 + ε) ^ 2 * 0.4634390172 -
    (driftValue j - ε * 0.2907862882) ^ 2

 
def meanSum (n : ℕ) : ℚ :=
  -2 * 0.2907862882 + sumTo (fun j => levelCount n j * driftValue j) 4

 
def varSum (n : ℕ) : ℚ :=
  sumTo (fun j => levelCount n j * varValue (2 / n) j) 4

 
def panelValue (e : ℕ) : ℚ :=
  [0.23418, 0.20419, 0.19456, 0.20407, 0.23444, 0.19767, 0.18450, 0.19335, 0.22534, 0.28448,
    0.24550].getD (e - 6) 0

 
def panelError (n : ℕ) : ℚ :=
  (n + 2) * (2 / 10 ^ 7) * (2 * |meanSum n| + (n + 2) * (2 / 10 ^ 7)) + n * (2 / 10 ^ 6)

 
def panelOk (e : ℕ) : Bool :=
  decide (0 ≤ panelValue e - 2 / 10 ^ 4 ∧
    (panelValue e - 2 / 10 ^ 4) ^ 2 ≤ ((2 ^ e : ℕ) : ℚ) / (2 + (2 ^ e : ℕ)) ^ 2 *
      (meanSum (2 ^ e) ^ 2 + varSum (2 ^ e) - panelError (2 ^ e)) ∧
    ((2 ^ e : ℕ) : ℚ) / (2 + (2 ^ e : ℕ)) ^ 2 *
      (meanSum (2 ^ e) ^ 2 + varSum (2 ^ e) + panelError (2 ^ e)) ≤
        (panelValue e + 2 / 10 ^ 4) ^ 2)

theorem panelOk_all : ((List.range 11).all fun i => panelOk (i + 6)) = true := by
  decide +kernel

theorem sum_levelCount {n : ℕ} (hn : n ≤ 2 ^ 20 - 1) :
    ∑ j ∈ range 4, (levelCount n j : ℝ) = n := by
  have h := sum_powerSchedule_fifth_of_le (fun _ => 1) hn
  simpa using h.symm

theorem abs_driftValue_le {j : ℕ} (hj : j < 4) : |(driftValue j : ℝ)| ≤ 3 / 100 := by
  have h : |driftValue j| ≤ 3 / 100 := by
    interval_cases j <;> decide +kernel
  have h1 : ((|driftValue j| : ℚ) : ℝ) ≤ ((3 / 100 : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h1
  exact h1

 
theorem abs_variance_sub_varValue_le {j : ℕ} (hj : j < 4) {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 32) :
    |Var[fun y => smoothedSin j y - Real.sin y - ε * Real.sin y; gaussianReal (1 / 2) 1] -
      varValue ε j| ≤ 2 / 10 ^ 6 := by
  obtain ⟨hD, hG, hX⟩ := level_values hj
  have hF := abs_integral_sin_half_sub_le
  have hF2 := abs_integral_sin_sq_half_sub_le
  have hd := abs_driftValue_le hj
  have h0' : (0 : ℝ) ≤ ε := by exact_mod_cast h0
  have h1' : (ε : ℝ) ≤ 1 / 32 := by
    have h : ((ε : ℚ) : ℝ) ≤ ((1 / 32 : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at h
    exact h
  rw [variance_level, varValue]
  push_cast
  set D := levelDrift j
  set G := ∫ y, smoothedSin j y ^ 2 ∂(gaussianReal (1 / 2) 1)
  set X := ∫ y, smoothedSin j y * Real.sin y ∂(gaussianReal (1 / 2) 1)
  set F := ∫ y, Real.sin y ∂(gaussianReal (1 / 2) 1)
  set F₂ := ∫ y, Real.sin y ^ 2 ∂(gaussianReal (1 / 2) 1)
  set d : ℝ := (driftValue j : ℝ)
  set g : ℝ := (squareValue j : ℝ)
  set x : ℝ := (crossValue j : ℝ)
  set t : ℝ := (ε : ℝ)
  have hA : |(D - t * F) - (d - t * 0.2907862882)| ≤ 33 / 32 * (2 / 10 ^ 7) := by
    have h2 : (D - t * F) - (d - t * 0.2907862882) = (D - d) - t * (F - 0.2907862882) := by ring
    rw [h2]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h0']
    have h3 := mul_le_mul h1' hF (abs_nonneg _) (by norm_num)
    linarith
  have hb : |d - t * 0.2907862882| ≤ 4 / 100 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h0', abs_of_pos (by norm_num : (0 : ℝ) < 0.2907862882)]
    linarith
  have hB : |(D - t * F) ^ 2 - (d - t * 0.2907862882) ^ 2| ≤ 33 / 32 * (2 / 10 ^ 7) := by
    have h2 : (D - t * F) ^ 2 - (d - t * 0.2907862882) ^ 2 =
        ((D - t * F) - (d - t * 0.2907862882)) *
          (((D - t * F) - (d - t * 0.2907862882)) + 2 * (d - t * 0.2907862882)) := by ring
    rw [h2, abs_mul]
    have h3 : |((D - t * F) - (d - t * 0.2907862882)) + 2 * (d - t * 0.2907862882)| ≤ 1 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]
      linarith
    exact (mul_le_mul hA h3 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have hC : |2 * (1 + t) * (X - x)| ≤ 33 / 16 * (2 / 10 ^ 7) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) hX (abs_nonneg _) (by norm_num)
  have hE : |(1 + t) ^ 2 * (F₂ - 0.4634390172)| ≤ 2 * (2 / 10 ^ 7) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by nlinarith) hF2 (abs_nonneg _) (by norm_num)
  have h2 := abs_le.1 hG
  have h3 := abs_le.1 hB
  have h4 := abs_le.1 hC
  have h5 := abs_le.1 hE
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]



theorem abs_panel_sub_le {e : ℕ} (h6 : 6 ≤ e) (h16 : e ≤ 16) :
    |√(panelMeanSquare fifth_nonneg (2 ^ e)) - panelValue e| ≤ 2 / 10 ^ 4 := by
  have hchk := List.all_eq_true.1 panelOk_all (e - 6) (List.mem_range.2 (by lia))
  rw [Nat.sub_add_cancel h6] at hchk
  obtain ⟨k1, k2, k3⟩ := of_decide_eq_true hchk
  set n := 2 ^ e with hn
  have hn64 : 64 ≤ n := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right two_pos h6
  have hn' : n ≤ 2 ^ 20 - 1 := by
    have h : n ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos h16
    lia
  have hn0 : 0 < n := by lia
  have hnr : (64 : ℝ) ≤ n := by exact_mod_cast hn64
  have hsum := sum_levelCount hn'
  set F := ∫ y, Real.sin y ∂(gaussianReal (1 / 2) 1) with hF
  set m : ℝ := -2 * F + ∑ j ∈ range 4, (levelCount n j : ℝ) * levelDrift j with hm
  set v : ℝ := ∑ j ∈ range 4, (levelCount n j : ℝ) *
    Var[fun y => smoothedSin j y - Real.sin y - 2 / n * Real.sin y; gaussianReal (1 / 2) 1] with hv
  have hmE : |m - (meanSum n : ℚ)| ≤ (n + 2) * (2 / 10 ^ 7) := by
    have h1 : m - (meanSum n : ℚ) = -2 * (F - 0.2907862882) +
        ∑ j ∈ range 4, (levelCount n j : ℝ) * (levelDrift j - driftValue j) := by
      rw [meanSum, Rat.cast_add, cast_sumTo]
      push_cast
      simp_rw [mul_sub]
      rw [sum_sub_distrib]
      ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    have h2 : |∑ j ∈ range 4, (levelCount n j : ℝ) * (levelDrift j - driftValue j)| ≤
        n * (2 / 10 ^ 7) := by
      rw [← hsum, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (level_values (mem_range.1 hj)).1 (Nat.cast_nonneg _)
    have h3 := abs_integral_sin_half_sub_le
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    linarith
  have hvE : |v - (varSum n : ℚ)| ≤ n * (2 / 10 ^ 6) := by
    have hε : ((2 / n : ℚ) : ℝ) = 2 / n := by push_cast; rfl
    have h1 : v - (varSum n : ℚ) = ∑ j ∈ range 4, (levelCount n j : ℝ) *
        (Var[fun y => smoothedSin j y - Real.sin y - ((2 / n : ℚ) : ℝ) * Real.sin y;
          gaussianReal (1 / 2) 1] - (varValue (2 / n) j : ℚ)) := by
      rw [varSum, cast_sumTo, hv, hε]
      simp_rw [mul_sub]
      rw [sum_sub_distrib]
      push_cast
      rfl
    have hε1 : (2 / n : ℚ) ≤ 1 / 32 := by
      have h2 : (64 : ℚ) ≤ n := by exact_mod_cast hn64
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [h1, ← hsum, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left
      (abs_variance_sub_varValue_le (mem_range.1 hj) (by positivity) hε1) (Nat.cast_nonneg _)
  have hsq : |m ^ 2 + v - (meanSum n ^ 2 + varSum n : ℚ)| ≤ (panelError n : ℚ) := by
    have h1 : m ^ 2 + v - (meanSum n ^ 2 + varSum n : ℚ) =
        (m - (meanSum n : ℚ)) * (2 * (meanSum n : ℚ) + (m - (meanSum n : ℚ))) +
          (v - (varSum n : ℚ)) := by
      push_cast
      ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [panelError, abs_mul]
    push_cast
    refine add_le_add (mul_le_mul hmE ?_ (abs_nonneg _) (by positivity)) hvE
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith
  have hc0 : (0 : ℝ) ≤ n / (2 + n) ^ 2 := by positivity
  have hval : panelMeanSquare fifth_nonneg n = n / (2 + n) ^ 2 * (m ^ 2 + v) :=
    panelMeanSquare_fifth hn0 hn'
  have hsq' := abs_le.1 hsq
  have k1' : (0 : ℝ) ≤ panelValue e - 2 / 10 ^ 4 := by
    have k := (Rat.cast_le (K := ℝ)).2 k1
    push_cast at k
    exact k
  have k2' : ((panelValue e : ℝ) - 2 / 10 ^ 4) ^ 2 ≤ n / (2 + n) ^ 2 *
      ((meanSum n : ℝ) ^ 2 + varSum n - panelError n) := by
    have k := (Rat.cast_le (K := ℝ)).2 k2
    push_cast at k
    exact k
  have k3' : (n : ℝ) / (2 + n) ^ 2 * ((meanSum n : ℝ) ^ 2 + varSum n + panelError n) ≤
      ((panelValue e : ℝ) + 2 / 10 ^ 4) ^ 2 := by
    have k := (Rat.cast_le (K := ℝ)).2 k3
    push_cast at k
    exact k
  push_cast at hsq'
  have h1 : ((panelValue e : ℝ) - 2 / 10 ^ 4) ^ 2 ≤ panelMeanSquare fifth_nonneg n := by
    rw [hval]
    exact k2'.trans (mul_le_mul_of_nonneg_left (by linarith [hsq'.1]) hc0)
  have h2 : panelMeanSquare fifth_nonneg n ≤ ((panelValue e : ℝ) + 2 / 10 ^ 4) ^ 2 := by
    rw [hval]
    exact (mul_le_mul_of_nonneg_left (by linarith [hsq'.2]) hc0).trans k3'
  have h3 := Real.le_sqrt_of_sq_le h1
  have h4 : √(panelMeanSquare fifth_nonneg n) ≤ panelValue e + 2 / 10 ^ 4 :=
    Real.sqrt_le_iff.2 ⟨by linarith, h2⟩
  rw [abs_le]
  constructor <;> linarith



theorem panel_range {e : ℕ} (h6 : 6 ≤ e) (h16 : e ≤ 16) :
    0.18 < √(panelMeanSquare fifth_nonneg (2 ^ e)) ∧
      √(panelMeanSquare fifth_nonneg (2 ^ e)) < 0.285 := by
  have h1 := abs_le.1 (abs_panel_sub_le h6 h16)
  have h2 : (0.1845 : ℚ) ≤ panelValue e ∧ panelValue e ≤ 0.28448 := by
    interval_cases e <;> decide +kernel
  have h3 := (Rat.cast_le (K := ℝ)).2 h2.1
  have h4 := (Rat.cast_le (K := ℝ)).2 h2.2
  norm_num at h1 h3 h4 ⊢
  constructor <;> linarith [h1.1, h1.2]



theorem panel_range_attained :
    √(panelMeanSquare fifth_nonneg (2 ^ 12)) < 0.185 ∧
      0.284 < √(panelMeanSquare fifth_nonneg (2 ^ 15)) := by
  have h1 := abs_le.1 (abs_panel_sub_le (e := 12) (by norm_num) (by norm_num))
  have h2 := abs_le.1 (abs_panel_sub_le (e := 15) (by norm_num) (by norm_num))
  have h3 : ((panelValue 12 : ℚ) : ℝ) = 0.1845 := by norm_num [panelValue]
  have h4 : ((panelValue 15 : ℚ) : ℝ) = 0.28448 := by norm_num [panelValue]
  rw [h3] at h1
  rw [h4] at h2
  norm_num at h1 h2 ⊢
  constructor <;> linarith [h1.2, h2.1]

end Panel

end CovarianceLoss.Intervention
