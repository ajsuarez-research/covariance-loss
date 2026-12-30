import CovarianceLoss.Intervention.SamplingNecessity
import CovarianceLoss.Intervention.TerminalAtoms
import Mathlib.Analysis.PSeries













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open scoped Topology

 
theorem monotone_sub_log : Monotone fun L : ℕ => L - Nat.log 2 (L + 1) := by
  refine monotone_nat_of_le_succ fun L => ?_
  have h1 : Nat.log 2 (L + 1 + 1) ≤ Nat.log 2 (L + 1) + 1 :=
    (Nat.log_mono_right (by omega : L + 1 + 1 ≤ (L + 1) * 2)).trans_eq
      (Nat.log_mul_base one_lt_two (by omega))
  omega



def logSchedule (i : ℕ) : ℕ :=
  Nat.log 2 (i + 1) - Nat.log 2 (Nat.log 2 (i + 1) + 1)

theorem monotone_logSchedule : Monotone logSchedule := fun _ _ hij =>
  monotone_sub_log (Nat.log_mono_right (by omega))

theorem tendsto_logSchedule : Tendsto logSchedule atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone monotone_logSchedule fun b => ⟨2 ^ (2 * b + 2), ?_⟩
  have h1 : 2 * b + 2 ≤ Nat.log 2 (2 ^ (2 * b + 2) + 1) := by
    conv_lhs => rw [← Nat.log_pow one_lt_two (2 * b + 2)]
    exact Nat.log_mono_right (Nat.le_succ _)
  have h2 : Nat.log 2 (2 * b + 2 + 1) < b + 3 := by
    refine Nat.log_lt_of_lt_pow (by omega) ?_
    have h3 : b + 2 < 2 ^ (b + 2) := Nat.lt_two_pow_self
    calc 2 * b + 2 + 1 < 2 * (b + 2) := by omega
      _ ≤ 2 * 2 ^ (b + 2) := by omega
      _ = 2 ^ (b + 3) := by ring
  refine le_trans ?_ (monotone_sub_log h1)
  change b ≤ 2 * b + 2 - Nat.log 2 (2 * b + 2 + 1)
  omega



theorem cellWidth_logSchedule_bounds (i : ℕ) :
    ((Nat.log 2 (i + 1) : ℝ) + 1) / (2 * (i + 1)) ≤ cellWidth logSchedule i ∧
      cellWidth logSchedule i ≤ 2 * ((Nat.log 2 (i + 1) : ℝ) + 1) / (i + 1) := by
  set L := Nat.log 2 (i + 1) with hL
  set l := Nat.log 2 (L + 1) with hl
  have h1 : (2 : ℝ) ^ L ≤ i + 1 := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)
  have h2 : (i : ℝ) + 1 < 2 * 2 ^ L := by
    have h := Nat.lt_pow_succ_log_self one_lt_two (i + 1)
    rw [Nat.succ_eq_add_one, pow_succ', ← hL] at h
    exact_mod_cast h
  have h3 : (2 : ℝ) ^ l ≤ L + 1 := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero L)
  have h4 : (L : ℝ) + 1 < 2 * 2 ^ l := by
    have h := Nat.lt_pow_succ_log_self one_lt_two (L + 1)
    rw [Nat.succ_eq_add_one, pow_succ', ← hl] at h
    exact_mod_cast h
  have h5 : l ≤ L := Nat.lt_succ_iff.1 (Nat.log_lt_self 2 (Nat.succ_ne_zero L))
  have hp : (0 : ℝ) < 2 ^ L := by positivity
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h6 : cellWidth logSchedule i = 2 ^ l / 2 ^ L := by
    rw [cellWidth, logSchedule, ← hL, ← hl, inv_eq_iff_eq_inv, inv_div, eq_div_iff (by positivity),
      ← pow_add, Nat.sub_add_cancel h5]
  rw [h6]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hp]
    have h7 : (0 : ℝ) < 2 ^ l := by positivity
    nlinarith
  · rw [div_le_div_iff₀ hp hi]
    have h7 : (0 : ℝ) < 2 ^ l := by positivity
    nlinarith

theorem tendsto_log_two : Tendsto (fun n : ℕ => Nat.log 2 (n + 1)) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (fun i j hij => Nat.log_mono_right (by omega)) fun b =>
    ⟨2 ^ b, ?_⟩
  conv_lhs => rw [← Nat.log_pow one_lt_two b]
  exact Nat.log_mono_right (Nat.le_succ _)

 
theorem tendsto_mul_cellWidth_logSchedule :
    Tendsto (fun n : ℕ => n * cellWidth logSchedule n) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (Nat.log 2 (n + 1) : ℝ) / 4) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp tendsto_log_two).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cellWidth_logSchedule_bounds n).1 (by positivity))
  have hL : (0 : ℝ) ≤ Nat.log 2 (n + 1) := Nat.cast_nonneg _
  rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

 
theorem not_summable_inv_mul_log : ¬ Summable fun n : ℕ => ((n : ℝ) * (Nat.log 2 n + 1))⁻¹ := by
  rw [← summable_condensed_iff_of_nonneg (fun n => by positivity) fun m n hm hmn => ?_]
  · intro h
    refine Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 (h.congr fun k => ?_))
    have h1 : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [Nat.log_pow one_lt_two]
    push_cast
    rw [mul_inv, mul_inv_cancel_left₀ h1]
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h2 : (Nat.log 2 m : ℝ) ≤ Nat.log 2 n := by exact_mod_cast Nat.log_mono_right hmn
    exact inv_anti₀ (by positivity)
      (mul_le_mul h1 (by linarith) (by positivity) (hm'.le.trans h1))

 
theorem not_summable_logSchedule {a : ℝ} (ha : 0 < a) :
    ¬ Summable fun i : ℕ => (cellWidth logSchedule i * (a + i + 1) ^ 2)⁻¹ := by
  intro hs
  refine not_summable_inv_mul_log ((summable_nat_add_iff 1).1
    ((hs.mul_left (2 * (a + 1) ^ 2)).of_nonneg_of_le (fun i => by positivity) fun i => ?_))
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hL : (0 : ℝ) < (Nat.log 2 (i + 1) : ℝ) + 1 := by positivity
  have hw := cellWidth_pos logSchedule i
  have h1 : (a + i + 1) ^ 2 ≤ ((a + 1) * ((i : ℝ) + 1)) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  push_cast
  rw [← div_eq_mul_inv, le_div_iff₀ (mul_pos hw (by positivity)), inv_mul_le_iff₀ (by positivity)]
  calc cellWidth logSchedule i * (a + i + 1) ^ 2
      ≤ 2 * ((Nat.log 2 (i + 1) : ℝ) + 1) / (i + 1) * ((a + 1) * ((i : ℝ) + 1)) ^ 2 :=
        mul_le_mul (cellWidth_logSchedule_bounds i).2 h1 (by positivity) (by positivity)
    _ = ((i : ℝ) + 1) * (Nat.log 2 (i + 1) + 1) * (2 * (a + 1) ^ 2) := by
        field_simp





theorem exists_schedule_consistent_singular {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {a : ℝ}
    (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume) :
    ∃ (J : ℕ → ℕ) (hJ : Monotone J), Tendsto J atTop atTop ∧
      (∀ P : Measure ℝ, ∀ _ : IsProbabilityMeasure P, P ≪ volume →
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto
          (fun n => tvDist (((dyadicGrid hQ hJ).rule ha).opinion n (samplePrefix n ω)) P / 2)
            atTop (𝓝 0)) ∧
      ∀ (n : ℕ) (x : Fin n → ℝ), ∀ᵐ ω ∂(continuation (((dyadicGrid hQ hJ).rule ha).future n) x),
        (((dyadicGrid hQ hJ).rule ha).occupation (joinedPath x ω) : Measure ℝ) ⟂ₘ volume ∧
          ∀ z, (((dyadicGrid hQ hJ).rule ha).occupation (joinedPath x ω) : Measure ℝ) {z} = 0 := by
  refine ⟨logSchedule, monotone_logSchedule, tendsto_logSchedule, fun P _ hP =>
    refining_grid_tv_consistency_of_width ha hQ hQ' monotone_logSchedule tendsto_logSchedule
      tendsto_mul_cellWidth_logSchedule P hP, fun n x => ?_⟩
  filter_upwards [refining_grid_terminal_singular ha hQ hQ' monotone_logSchedule
    (not_summable_logSchedule ha) n x,
    refining_grid_terminal_singleton ha hQ hQ' monotone_logSchedule n x] with ω h1 h2
  exact ⟨h1.1, h2⟩

end CovarianceLoss.Intervention
