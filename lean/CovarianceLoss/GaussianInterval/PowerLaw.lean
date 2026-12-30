import CovarianceLoss.CountableVariation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.ProbabilityMassFunction.Constructions












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

section Series

 
theorem one_sub_mul_le_rpow_neg {s t : ℝ} (hs : 0 ≤ s) (ht : -1 < t) :
    1 - s * t ≤ (1 + t) ^ (-s) := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos h1]
  rw [Real.rpow_def_of_pos h1]
  have h3 := Real.add_one_le_exp (Real.log (1 + t) * -s)
  nlinarith

variable {s x M : ℝ}

theorem rpow_neg_sub_le (hs : 0 ≤ s) (hx : 0 < x) :
    x ^ (-s) - (x + 1) ^ (-s) ≤ s * x ^ (-(1 + s)) := by
  have h1 := one_sub_mul_le_rpow_neg (t := x⁻¹) hs (by linarith [inv_pos.2 hx])
  have h2 : (x + 1) ^ (-s) = x ^ (-s) * (1 + x⁻¹) ^ (-s) := by
    rw [← Real.mul_rpow hx.le (by positivity), mul_add, mul_one, mul_inv_cancel₀ hx.ne']
  have h3 : x ^ (-(1 + s)) = x ^ (-s) * x⁻¹ := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]
    ring_nf
  have h4 : 0 ≤ x ^ (-s) := Real.rpow_nonneg hx.le _
  rw [h2, h3]
  nlinarith

theorem mul_rpow_le_rpow_neg_sub (hs : 0 ≤ s) (hx : 0 < x) :
    s * (x + 1) ^ (-(1 + s)) ≤ x ^ (-s) - (x + 1) ^ (-s) := by
  have hx1 : 0 < x + 1 := by linarith
  have h1 := one_sub_mul_le_rpow_neg (t := -(x + 1)⁻¹) hs (by
    rw [neg_lt_neg_iff]
    exact inv_lt_one_of_one_lt₀ (by linarith))
  have h2 : x ^ (-s) = (x + 1) ^ (-s) * (1 + -(x + 1)⁻¹) ^ (-s) := by
    have h5 : 0 ≤ 1 + -(x + 1)⁻¹ := by
      have := inv_le_one_of_one_le₀ (by linarith : 1 ≤ x + 1)
      linarith
    rw [← Real.mul_rpow hx1.le h5, mul_add, mul_one, mul_neg, mul_inv_cancel₀ hx1.ne',
      add_neg_cancel_right]
  have h3 : (x + 1) ^ (-(1 + s)) = (x + 1) ^ (-s) * (x + 1)⁻¹ := by
    rw [← Real.rpow_neg_one (x + 1), ← Real.rpow_add hx1]
    ring_nf
  have h4 : 0 ≤ (x + 1) ^ (-s) := Real.rpow_nonneg hx1.le _
  rw [h2, h3]
  nlinarith

 
theorem hasSum_rpow_neg_sub (hs : 0 < s) (hM : 0 < M) :
    HasSum (fun i : ℕ => (M + i) ^ (-s) - (M + i + 1) ^ (-s)) (M ^ (-s)) := by
  have hp (i : ℕ) : 0 < M + i := by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i => sub_nonneg.2
    (Real.rpow_le_rpow_of_nonpos (hp i) (by linarith) (by linarith))]
  have h1 (n : ℕ) : ∑ i ∈ Finset.range n, ((M + i) ^ (-s) - (M + i + 1) ^ (-s)) =
      M ^ (-s) - (M + n) ^ (-s) := by
    have h := Finset.sum_range_sub' (fun i : ℕ => (M + i) ^ (-s)) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at h
    exact h
  simp only [h1]
  have h2 : Tendsto (fun n : ℕ => (M + n) ^ (-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  simpa using h2.const_sub (M ^ (-s))

theorem summable_rpow_shift (hs : 0 < s) (hM : 0 < M) :
    Summable fun i : ℕ => (M + i + 1) ^ (-(1 + s)) := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    ((hasSum_rpow_neg_sub hs hM).summable.mul_left s⁻¹)
  have h := mul_rpow_le_rpow_neg_sub hs.le (by positivity : 0 < M + i)
  rw [inv_mul_eq_div, le_div_iff₀ hs, mul_comm]
  exact h

 
theorem tsum_rpow_shift_le (hs : 0 < s) (hM : 0 < M) :
    ∑' i : ℕ, (M + i + 1) ^ (-(1 + s)) ≤ M ^ (-s) / s := by
  have h1 : ∑' i : ℕ, s * (M + i + 1) ^ (-(1 + s)) ≤ M ^ (-s) := by
    rw [← (hasSum_rpow_neg_sub hs hM).tsum_eq]
    exact ((summable_rpow_shift hs hM).mul_left s).tsum_le_tsum
      (fun i => mul_rpow_le_rpow_neg_sub hs.le (by positivity))
      (hasSum_rpow_neg_sub hs hM).summable
  rw [tsum_mul_left] at h1
  rwa [le_div_iff₀ hs, mul_comm]

 
theorem le_tsum_rpow_shift (hs : 0 < s) (hM : 0 < M) :
    (M + 1) ^ (-s) / s ≤ ∑' i : ℕ, (M + i + 1) ^ (-(1 + s)) := by
  have hM1 : 0 < M + 1 := by linarith
  have h0 (i : ℕ) : M + 1 + i = M + i + 1 := by ring
  have h2 := hasSum_rpow_neg_sub hs hM1
  simp only [h0] at h2
  have h1 : (M + 1) ^ (-s) ≤ ∑' i : ℕ, s * (M + i + 1) ^ (-(1 + s)) := by
    rw [← h2.tsum_eq]
    exact h2.summable.tsum_le_tsum (fun i => rpow_neg_sub_le hs.le (by positivity))
      ((summable_rpow_shift hs hM).mul_left s)
  rw [tsum_mul_left] at h1
  rwa [div_le_iff₀ hs, mul_comm]

end Series

section Tail

 
theorem hasSum_real_Ici (P : Measure ℕ) [IsProbabilityMeasure P] (N : ℕ) :
    HasSum (fun i => P.real {N + i}) (P.real (Ici N)) := by
  obtain ⟨h1, h2⟩ := indicator_mass_series P (measurableSet_Ici (a := N))
  have h3 : HasSum ((Ici N).indicator fun x => P.real {x}) (P.real (Ici N)) := h2 ▸ h1.hasSum
  have h4 : Function.Injective fun i : ℕ => N + i := add_right_injective N
  have h5 : HasSum (((Ici N).indicator fun x => P.real {x}) ∘ fun i => N + i) (P.real (Ici N)) :=
    (h4.hasSum_iff fun x hx => indicator_of_notMem
      (fun h => hx ⟨x - N, Nat.add_sub_cancel' h⟩) _).2 h3
  convert h5 using 1
  funext i
  rw [Function.comp_apply, indicator_of_mem (mem_Ici.2 (Nat.le_add_right N i))]

variable {P : Measure ℕ} [IsProbabilityMeasure P] {c₀ : ℝ}
  (hP : ∀ x : ℕ, P.real {x} = c₀ * ((x : ℝ) + 1) ^ (-(17 / 16) : ℝ))

include hP

theorem powerLaw_const_pos : 0 < c₀ := by
  by_contra hc
  have h1 (x : ℕ) : P.real {x} = 0 := le_antisymm (by
    rw [hP]
    exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by positivity)) measureReal_nonneg
  have h2 := hasSum_real_Ici P 0
  simp only [h1] at h2
  have h3 : (Ici 0 : Set ℕ) = univ := by simp
  rw [h3, probReal_univ] at h2
  exact zero_ne_one (hasSum_zero.unique h2)

theorem powerLaw_pos (x : ℕ) : 0 < P.real {x} := by
  rw [hP]
  exact mul_pos (powerLaw_const_pos hP) (by positivity)

theorem powerLaw_real_Ici (N : ℕ) :
    P.real (Ici N) = c₀ * ∑' i : ℕ, ((N : ℝ) + i + 1) ^ (-(1 + 1 / 16) : ℝ) := by
  rw [← (hasSum_real_Ici P N).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [hP]
  push_cast
  norm_num

 
theorem powerLaw_real_Ici_le {N : ℕ} (hN : 0 < N) :
    P.real (Ici N) ≤ 16 * c₀ * (N : ℝ) ^ (-(1 / 16) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [powerLaw_real_Ici hP]
  have h := mul_le_mul_of_nonneg_left (tsum_rpow_shift_le (s := 1 / 16) (by norm_num) hN0)
    (powerLaw_const_pos hP).le
  refine h.trans_eq ?_
  ring

 
theorem le_powerLaw_real_Ici {N : ℕ} (hN : 0 < N) :
    16 * c₀ * ((N : ℝ) + 1) ^ (-(1 / 16) : ℝ) ≤ P.real (Ici N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [powerLaw_real_Ici hP]
  have h := mul_le_mul_of_nonneg_left (le_tsum_rpow_shift (s := 1 / 16) (by norm_num) hN0)
    (powerLaw_const_pos hP).le
  refine le_trans (le_of_eq ?_) h
  ring

omit hP in
theorem summable_mass_sq (N : ℕ) :
    Summable fun i : ℕ => P.real {N + i} ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
    (hasSum_real_Ici P N).summable
  rw [sq]
  exact mul_le_of_le_one_left measureReal_nonneg measureReal_le_one

omit [IsProbabilityMeasure P] in
 
theorem tsum_powerLaw_sq_le {N : ℕ} (hN : 0 < N) :
    ∑' i : ℕ, P.real {N + i} ^ 2 ≤ 8 / 9 * c₀ ^ 2 * (N : ℝ) ^ (-(9 / 8) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 (i : ℕ) : P.real {N + i} ^ 2 = c₀ ^ 2 * ((N : ℝ) + i + 1) ^ (-(1 + 9 / 8) : ℝ) := by
    have h2 : (0 : ℝ) ≤ (N : ℝ) + i + 1 := by positivity
    rw [hP, mul_pow, Nat.cast_add, ← Real.rpow_natCast (((N : ℝ) + i + 1) ^ _) 2,
      ← Real.rpow_mul h2]
    norm_num
  simp only [h1]
  rw [tsum_mul_left]
  have h := mul_le_mul_of_nonneg_left (tsum_rpow_shift_le (s := 9 / 8) (by norm_num) hN0)
    (sq_nonneg c₀)
  refine h.trans_eq ?_
  ring



theorem tendsto_sqrt_mul_powerLaw_tail :
    Tendsto (fun n : ℕ => √n * P.real (Ici ((2 * n) ^ 8))) atTop (𝓝 (8 * √2 * c₀)) := by
  have hc := powerLaw_const_pos hP
  have key {n : ℕ} (hn : 0 < n) :
      √n * (16 * c₀ * (((2 * n) ^ 8 : ℕ) : ℝ) ^ (-(1 / 16) : ℝ)) = 8 * √2 * c₀ := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (((2 * n) ^ 8 : ℕ) : ℝ) ^ (-(1 / 16) : ℝ) = (√(2 * n))⁻¹ := by
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
      norm_num
    have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h3 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
    rw [h1, Real.sqrt_mul (by norm_num)]
    field_simp
    nlinarith
  have hN (n : ℕ) (hn : 0 < n) : 0 < (2 * n) ^ 8 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => 8 * √2 * c₀ *
    (1 - 1 / 16 * (n : ℝ)⁻¹)) (h := fun _ => 8 * √2 * c₀) ?_ tendsto_const_nhds ?_ ?_
  · have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    simpa using ((h1.const_mul (1 / 16 : ℝ)).const_sub 1).const_mul (8 * √2 * c₀)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set N : ℕ := (2 * n) ^ 8 with hNdef
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN n hn
    have h1 := mul_le_mul_of_nonneg_left (le_powerLaw_real_Ici hP (hN n hn)) (Real.sqrt_nonneg n)
    refine le_trans ?_ h1
    have h2 : ((N : ℝ) + 1) ^ (-(1 / 16) : ℝ) =
        (N : ℝ) ^ (-(1 / 16) : ℝ) * (1 + (N : ℝ)⁻¹) ^ (-(1 / 16) : ℝ) := by
      rw [← Real.mul_rpow hN0.le (by positivity), mul_add, mul_one, mul_inv_cancel₀ hN0.ne']
    have h3 := one_sub_mul_le_rpow_neg (s := 1 / 16) (t := (N : ℝ)⁻¹) (by norm_num)
      (by linarith [inv_pos.2 hN0])
    have h4 : (N : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := by
      refine inv_anti₀ hn0 ?_
      have h5 : n ≤ N := (Nat.le_mul_of_pos_left n two_pos).trans
        (Nat.le_self_pow (by norm_num) (2 * n))
      exact_mod_cast h5
    have h6 : √(n : ℝ) * (16 * c₀ * ((N : ℝ) + 1) ^ (-(1 / 16) : ℝ)) =
        8 * √2 * c₀ * (1 + (N : ℝ)⁻¹) ^ (-(1 / 16) : ℝ) := by
      rw [← key hn, h2]
      ring
    rw [h6]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h3) (by positivity)
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← key hn]
    exact mul_le_mul_of_nonneg_left (powerLaw_real_Ici_le hP (hN n hn)) (Real.sqrt_nonneg n)

 
theorem powerLaw_pi_singleton_pos {n : ℕ} (x : Fin n → ℕ) :
    0 < (Measure.pi fun _ : Fin n => P).real {x} := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_pos fun i _ => powerLaw_pos hP (x i)

omit [IsProbabilityMeasure P] hP in
 
theorem exists_powerLaw : ∃ P : Measure ℕ, IsProbabilityMeasure P ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
    c₀ * ∑' x : ℕ, ((x : ℝ) + 1) ^ (-(17 / 16) : ℝ) = 1 ∧
      ∀ x : ℕ, P.real {x} = c₀ * ((x : ℝ) + 1) ^ (-(17 / 16) : ℝ) := by
  set f : ℕ → ℝ := fun x => ((x : ℝ) + 1) ^ (-(17 / 16) : ℝ) with hf
  have hf0 (x : ℕ) : 0 < f x := by positivity
  have hs : Summable f := by
    have h1 := summable_rpow_shift (s := 1 / 16) (M := 1) (by norm_num) one_pos
    rw [← summable_nat_add_iff 1]
    refine h1.congr fun i => ?_
    simp only [hf]
    push_cast
    norm_num
    ring_nf
  have hS : 0 < ∑' x, f x := hs.tsum_pos (fun x => (hf0 x).le) 0 (hf0 0)
  have h1 : ∑' x, ENNReal.ofReal (f x) = ENNReal.ofReal (∑' x, f x) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun x => (hf0 x).le) hs).symm
  have h2 : ∑' x, ENNReal.ofReal (f x) ≠ 0 := by
    rw [h1]
    exact (ENNReal.ofReal_pos.2 hS).ne'
  have h3 : ∑' x, ENNReal.ofReal (f x) ≠ ∞ := h1 ▸ ENNReal.ofReal_ne_top
  refine ⟨(PMF.normalize _ h2 h3).toMeasure, inferInstance, (∑' x, f x)⁻¹, inv_pos.2 hS,
    inv_mul_cancel₀ hS.ne', fun x => ?_⟩
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.normalize_apply, h1, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hf0 x).le, ENNReal.toReal_ofReal hS.le, mul_comm]

end Tail

end CovarianceLoss.GaussianInterval
