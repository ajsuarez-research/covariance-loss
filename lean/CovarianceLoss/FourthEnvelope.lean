import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

namespace CovarianceLoss.Dirichlet

variable {s v w c u b : ℝ}

noncomputable def fourthEnvelope (s : ℝ) : ℝ :=
  if s < 2 then 48 / (6 - s) else 3 * s + 6

theorem fourth_numerator_le (hs : 0 < s) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hub : u ≤ b) (hc : c ≤ v ^ 2) (hw : w ≤ u ^ 2 + 4 * (b - u) * v) :
    s * (v ^ 2 + 2 * c) + 6 * w ≤ 3 * (s - 6) * u ^ 2 + 24 * b * u := by
  have h₁ := pow_le_pow_left₀ hv hvu 2
  have h₂ : v ^ 2 + 2 * c ≤ 3 * u ^ 2 := by linarith
  have h₃ := mul_le_mul_of_nonneg_left hvu (sub_nonneg.mpr hub)
  linarith only [mul_le_mul_of_nonneg_left h₂ hs.le, hw, h₃]

theorem fourth_quadratic_le (hu : 0 ≤ u) (hub : u ≤ b) (s : ℝ) :
    3 * (s - 6) * u ^ 2 + 24 * b * u ≤ b ^ 2 * fourthEnvelope s := by
  unfold fourthEnvelope
  split
  · next hs =>
      rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 6 - s)]
      linarith only [sq_nonneg ((6 - s) * u - 4 * b)]
  · next hs =>
      have h : 0 ≤ (s - 2) * (b + u) + 4 * (b - u) :=
        add_nonneg (mul_nonneg (by linarith) (add_nonneg (hu.trans hub) hu))
          (mul_nonneg (by norm_num) (sub_nonneg.mpr hub))
      linarith only [mul_nonneg (sub_nonneg.mpr hub) h]

theorem fourth_quadratic_max {b : ℝ} (hb : 0 ≤ b) (s : ℝ) :
    ∃ u, 0 ≤ u ∧ u ≤ b ∧
      3 * (s - 6) * u ^ 2 + 24 * b * u = b ^ 2 * fourthEnvelope s := by
  unfold fourthEnvelope
  split
  · next hs =>
      have h : 0 < 6 - s := by linarith
      refine ⟨4 * b / (6 - s), by positivity, (div_le_iff₀ h).mpr ?_, ?_⟩
      · linarith only [mul_nonneg hb (sub_nonneg.mpr hs.le)]
      · field_simp
        ring
  · exact ⟨b, hb, le_rfl, by ring⟩

theorem scaled_fourth_envelope_lt (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    t ^ 2 * fourthEnvelope s < 3 * ((s + 1) * (s + 2) * (s + 3)) := by
  have hv := pow_le_pow_left₀ ht hts 2
  unfold fourthEnvelope
  split
  · next h =>
      have h₁ : 48 / (6 - s) ≤ 12 := by
        rw [div_le_iff₀ (by linarith : 0 < 6 - s)]
        linarith
      have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)
      linarith only [h₂, hv, hs, sq_nonneg s, pow_pos hs 3]
  · have h₁ := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 3 * s + 6)
    linarith only [h₁, hs, sq_nonneg s]

theorem fourth_quadratic_equality (hu : 0 ≤ u) (hub : u ≤ b) (s : ℝ)
    (he : 3 * (s - 6) * u ^ 2 + 24 * b * u = b ^ 2 * fourthEnvelope s) :
    u = if s < 2 then 4 * b / (6 - s) else b := by
  unfold fourthEnvelope at he
  split
  · next h =>
      rw [ite_eq_left h, ← mul_div_assoc, eq_div_iff (by linarith : 6 - s ≠ 0)] at he
      rw [eq_div_iff (by linarith : 6 - s ≠ 0)]
      have hz : ((6 - s) * u - 4 * b) ^ 2 = 0 := by linarith only [he]
      linarith only [sq_eq_zero_iff.mp hz]
  · next h =>
      rw [ite_eq_right h] at he
      by_contra hn
      have hp := sub_pos.mpr (lt_of_le_of_ne hub hn)
      have h' : 0 < (s - 2) * (b + u) + 4 * (b - u) :=
        add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (add_nonneg (hu.trans hub) hu))
          (mul_pos (by norm_num) hp)
      linarith only [mul_pos hp h', he]

end CovarianceLoss.Dirichlet
