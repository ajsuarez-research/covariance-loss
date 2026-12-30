import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.Harmonic.EulerMascheroni












namespace CovarianceLoss.SpectralCollapse

open Filter Finset
open scoped Topology

variable {a c : ℝ}

 
noncomputable def decay (a c : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (1 - c / (a + i + 1))

 
noncomputable def decayConst (a c : ℝ) : ℝ := Real.Gamma (a + 1) / Real.Gamma (a + 1 - c)

 
noncomputable def refreshWeight (a c : ℝ) (i : ℕ) : ℝ := c / ((a + i + 1) * decay a c (i + 1))

theorem decay_zero : decay a c 0 = 1 := by simp [decay]

theorem decay_succ (n : ℕ) : decay a c (n + 1) = (1 - c / (a + n + 1)) * decay a c n := by
  rw [decay, prod_range_succ, mul_comm]
  rfl

theorem one_sub_div_pos (ha : 0 < a) (hc : c ≤ 1) (n : ℕ) : 0 < 1 - c / (a + n + 1) := by
  have h : (0 : ℝ) < a + n + 1 := by positivity
  rw [sub_pos, div_lt_one h]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem decay_pos (ha : 0 < a) (hc : c ≤ 1) (n : ℕ) : 0 < decay a c n :=
  prod_pos fun i _ => one_sub_div_pos ha hc i

theorem decayConst_pos (ha : 0 < a) (hc : c ≤ 1) : 0 < decayConst a c :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))

theorem refreshWeight_ne_zero (ha : 0 < a) (hc0 : c ≠ 0) (hc : c ≤ 1) (i : ℕ) :
    refreshWeight a c i ≠ 0 :=
  div_ne_zero hc0 (mul_ne_zero (by positivity) (decay_pos ha hc _).ne')

 
theorem rpow_mul_decay_succ (ha : 0 < a) (hc : c ≤ 1) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ c * decay a c (n + 1) =
      Real.GammaSeq (a + 1) n / Real.GammaSeq (a + 1 - c) n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : decay a c (n + 1) =
      (∏ j ∈ range (n + 1), (a + 1 - c + j)) / ∏ j ∈ range (n + 1), (a + 1 + (j : ℝ)) := by
    rw [decay, ← prod_div_distrib]
    refine prod_congr rfl fun j _ => ?_
    have h : (a + j + 1 : ℝ) ≠ 0 := by positivity
    rw [show a + 1 + (j : ℝ) = a + j + 1 by ring, eq_div_iff h, sub_mul, one_mul,
      div_mul_cancel₀ _ h]
    ring
  have h2 : 0 < ∏ j ∈ range (n + 1), (a + 1 - c + (j : ℝ)) :=
    prod_pos fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h3 : 0 < ∏ j ∈ range (n + 1), (a + 1 + (j : ℝ)) := prod_pos fun j _ => by positivity
  have h4 : (n : ℝ) ^ (a + 1) = (n : ℝ) ^ c * (n : ℝ) ^ (a + 1 - c) := by
    rw [← Real.rpow_add hn']
    congr 1
    ring
  have h5 : (0 : ℝ) < (n : ℝ) ^ (a + 1 - c) := Real.rpow_pos_of_pos hn' _
  have h6 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  rw [h1, Real.GammaSeq, Real.GammaSeq, h4]
  field_simp

 
theorem tendsto_rpow_mul_decay_succ (ha : 0 < a) (hc : c ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ c * decay a c (n + 1)) atTop (𝓝 (decayConst a c)) := by
  have h1 := (Real.GammaSeq_tendsto_Gamma (a + 1)).div (Real.GammaSeq_tendsto_Gamma (a + 1 - c))
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (rpow_mul_decay_succ ha hc hn).symm

theorem tendsto_const_div_add_atTop (a b : ℝ) :
    Tendsto (fun n : ℕ => b / (a + n + 1)) atTop (𝓝 0) := by
  refine Tendsto.div_atTop tendsto_const_nhds ?_
  exact tendsto_atTop_add_const_right _ _
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

 
theorem tendsto_rpow_mul_decay (ha : 0 < a) (hc : c ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ c * decay a c n) atTop (𝓝 (decayConst a c)) := by
  have h1 : Tendsto (fun n : ℕ => 1 - c / (a + n + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_add_atTop a c).const_sub 1
  have h2 := (tendsto_rpow_mul_decay_succ ha hc).div h1 one_ne_zero
  rw [div_one] at h2
  refine h2.congr fun n => ?_
  simp only [Pi.div_apply]
  rw [decay_succ, mul_left_comm, mul_div_cancel_left₀ _ (one_sub_div_pos ha hc n).ne']

 
theorem tendsto_rpow_mul_refreshWeight (ha : 0 < a) (hc : c ≤ 1) :
    Tendsto (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ (1 - c) * refreshWeight a c i) atTop
      (𝓝 (c / decayConst a c)) := by
  have h1 : Tendsto (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ c * decay a c (i + 1)) atTop
      (𝓝 (decayConst a c)) := (tendsto_rpow_mul_decay ha hc).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun i : ℕ => ((i + 1 : ℕ) : ℝ) / (a + i + 1)) atTop (𝓝 1) := by
    have h := (tendsto_const_div_add_atTop a a).const_sub 1
    rw [sub_zero] at h
    refine h.congr fun i => ?_
    have h3 : (a + i + 1 : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff h3, sub_mul, one_mul, div_mul_cancel₀ _ h3]
    push_cast
    ring
  have h3 := (h2.mul (tendsto_const_nhds (x := c))).div h1 (decayConst_pos ha hc).ne'
  rw [one_mul] at h3
  refine h3.congr fun i => ?_
  have h4 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
  have h5 : (0 : ℝ) < a + i + 1 := by positivity
  have h6 := decay_pos ha hc (i + 1)
  have h7 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) ^ c := Real.rpow_pos_of_pos h4 _
  simp only [Pi.div_apply]
  rw [refreshWeight, Real.rpow_sub h4, Real.rpow_one]
  field_simp

 
theorem summable_refreshWeight_sq (ha : 0 < a) (hc : c < 1 / 2) :
    Summable fun i : ℕ => refreshWeight a c i ^ 2 := by
  obtain ⟨M, hM⟩ := (tendsto_rpow_mul_refreshWeight ha (by linarith : c ≤ 1)).norm.bddAbove_range
  have h1 : Summable fun i : ℕ => 1 / ((i + 1 : ℕ) : ℝ) ^ (2 * (1 - c)) :=
    (summable_nat_add_iff (f := fun i : ℕ => 1 / (i : ℝ) ^ (2 * (1 - c))) 1).2
      (Real.summable_one_div_nat_rpow.2 (by linarith))
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (h1.mul_left (M ^ 2))
  have h3 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
  have h4 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) ^ (1 - c) := Real.rpow_pos_of_pos h3 _
  have h5 : ‖((i + 1 : ℕ) : ℝ) ^ (1 - c) * refreshWeight a c i‖ ≤ M := hM ⟨i, rfl⟩
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow] at h6
  have h7 : ((i + 1 : ℕ) : ℝ) ^ (2 * (1 - c)) = (((i + 1 : ℕ) : ℝ) ^ (1 - c)) ^ 2 := by
    rw [mul_comm, Real.rpow_mul h3.le, Real.rpow_two]
  rw [h7, mul_one_div, le_div_iff₀ (by positivity), mul_comm]
  exact h6

 
theorem tendsto_sum_div_log {t : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun i : ℕ => (i + 1 : ℝ) * t i) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, t i) / Real.log n) atTop (𝓝 L) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hH (n : ℕ) : ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ = (harmonic n : ℝ) := by
    simp [harmonic]
  have h1 : Tendsto (fun n : ℕ => ((harmonic n : ℚ) : ℝ) / Real.log n) atTop (𝓝 1) := by
    have h2 := (Real.tendsto_harmonic_sub_log.div_atTop hlog).add_const 1
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    rw [sub_div, div_self hn.ne', sub_add_cancel]
  have hHtop : Tendsto (fun n : ℕ => ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹) atTop atTop := by
    simp only [hH]
    have h2 := h1.pos_mul_atTop one_pos hlog
    refine h2.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    rw [div_mul_cancel₀ _ hn.ne']
  have h2 : (fun i : ℕ => t i - L * ((i : ℝ) + 1)⁻¹) =o[atTop] fun i : ℕ => ((i : ℝ) + 1)⁻¹ := by
    refine (Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun i hi => ?_)).2 ?_
    · exact absurd hi (by positivity)
    · have h3 := h.sub_const L
      rw [sub_self] at h3
      refine h3.congr fun i => ?_
      have h4 : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp
  have h3 := h2.sum_range (fun i => by simp only [Pi.zero_apply]; positivity) hHtop
  have h4 : Tendsto (fun n : ℕ => (∑ i ∈ range n, (t i - L * ((i : ℝ) + 1)⁻¹)) /
      ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) := h3.tendsto_div_nhds_zero
  have h5 := (h4.mul h1).add (h1.const_mul L)
  rw [zero_mul, zero_add, mul_one] at h5
  refine h5.congr' ?_
  filter_upwards [hHtop.eventually_gt_atTop 0] with n hn
  rw [sum_sub_distrib, ← mul_sum, ← hH, div_mul_div_cancel₀ hn.ne']
  ring

 
theorem tendsto_critical_variance (ha : 0 < a) :
    Tendsto (fun n : ℕ => n / Real.log n * decay a (1 / 2) n ^ 2 *
      ∑ i ∈ range n, refreshWeight a (1 / 2) i ^ 2) atTop (𝓝 (1 / 4)) := by
  have hc : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hD := decayConst_pos ha hc
  have h1 := (tendsto_rpow_mul_decay ha hc).pow 2
  have h2 := (tendsto_rpow_mul_refreshWeight ha hc).pow 2
  have hhalf {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : (x ^ (1 / 2 : ℝ) * y) ^ 2 = x * y ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) * decay a (1 / 2) n ^ 2) atTop
      (𝓝 (decayConst a (1 / 2) ^ 2)) := h1.congr fun n => hhalf n.cast_nonneg _
  have h4 : Tendsto (fun i : ℕ => (i + 1 : ℝ) * refreshWeight a (1 / 2) i ^ 2) atTop
      (𝓝 ((1 / 2 / decayConst a (1 / 2)) ^ 2)) := by
    refine h2.congr fun i => ?_
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hhalf (by positivity)]
    push_cast
    ring
  have h5 := h3.mul (tendsto_sum_div_log h4)
  have h6 : decayConst a (1 / 2) ^ 2 * (1 / 2 / decayConst a (1 / 2)) ^ 2 = 1 / 4 := by
    field_simp
    norm_num
  rw [h6] at h5
  refine h5.congr fun n => ?_
  ring

end CovarianceLoss.SpectralCollapse
