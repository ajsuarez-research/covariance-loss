import CovarianceLoss.BetaRefresh
import Mathlib.RingTheory.PowerSeries.Derivative

open PowerSeries

namespace CovarianceLoss.Dirichlet

variable {s : ℝ}

noncomputable def momentScale (s : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval s / n.factorial

theorem momentScale_pos (hs : 0 < s) (n : ℕ) : 0 < momentScale s n :=
  div_pos (ascPochhammer_pos n s hs) (by positivity)

theorem momentScale_succ (s : ℝ) (n : ℕ) :
    momentScale s (n + 1) * (n + 1) = momentScale s n * (s + n) := by
  rw [momentScale, momentScale, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ]
  field_simp

theorem momentScale_shift (s : ℝ) (n : ℕ) :
    s * momentScale (s + 1) n = momentScale s n * (s + n) := by
  unfold momentScale
  rw [← mul_div_assoc, ascPochhammer_eval_succ, div_mul_eq_mul_div]

theorem momentScale_mix (hs : 0 < s) {i n : ℕ} (hi : i ≤ n) :
    momentScale (s + 1) n * mixCoeff s n i = momentScale s i := by
  induction n, hi using Nat.le_induction with
  | base =>
      rw [mixCoeff_diag hs, ← mul_div_assoc, mul_comm _ s, momentScale_shift]
      exact mul_div_cancel_right₀ _ (by positivity)
  | succ n hi ih =>
      apply mul_right_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)
      have hb := mixCoeff_step hs hi
      rw [Nat.cast_succ, show s + (n + 1 : ℝ) = s + 1 + n by ring] at hb
      rw [mul_right_comm, momentScale_succ, mul_assoc, hb, ← ih]
      ring

noncomputable def momentSeries (s : ℝ) (m : ℕ → ℝ) : PowerSeries ℝ :=
  mk (fun n ↦ momentScale s n * m n)

theorem momentSeries_one (m : ℕ → ℝ) : momentSeries 1 m = mk m := by
  ext n
  simp only [momentSeries, coeff_mk, momentScale, ascPochhammer_eval_one,
    div_self (by positivity : (n.factorial : ℝ) ≠ 0), one_mul]

theorem momentSeries_coeff_zero (s : ℝ) (m : ℕ → ℝ) :
    coeff 0 (momentSeries s m) = m 0 := by
  simp [momentSeries, momentScale]

theorem momentSeries_injective (hs : 0 < s) : Function.Injective (momentSeries s) := by
  intro m m' h
  funext n
  have he := congrArg (coeff n) h
  rw [momentSeries, momentSeries, coeff_mk, coeff_mk] at he
  exact mul_left_cancel₀ (momentScale_pos hs n).ne' he

def Mixes (s : ℝ) (m b z : ℕ → ℝ) : Prop :=
  ∀ n, z n = ∑ i ∈ Finset.range (n + 1), mixCoeff s n i * m i * b (n - i)

theorem momentSeries_mix (hs : 0 < s) {m b z : ℕ → ℝ} (hm : Mixes s m b z) :
    momentSeries (s + 1) z = momentSeries s m * mk b := by
  ext n
  rw [momentSeries, coeff_mk, hm, Finset.mul_sum, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (momentSeries s m) * coeff j (mk b))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [momentSeries, coeff_mk, coeff_mk, ← mul_assoc, ← mul_assoc,
    momentScale_mix hs (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem weighted_derivative_coeff (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (X * derivative f) = coeff n f * n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]

theorem momentSeries_equation (hs : 0 < s) {m a : ℕ → ℝ} (hm : Mixes s m a m) :
    X * derivative (momentSeries s m) = momentSeries s m * (C s * (mk a - 1)) := by
  rw [show momentSeries s m * (C s * (mk a - 1)) =
      C s * (momentSeries s m * mk a - momentSeries s m) by ring,
    ← momentSeries_mix hs hm]
  ext n
  rw [weighted_derivative_coeff, coeff_C_mul, map_sub, momentSeries, momentSeries,
    coeff_mk, coeff_mk]
  linear_combination -m n * momentScale_shift s n

theorem weighted_derivative_unique {f g a : PowerSeries ℝ}
    (h₀ : coeff 0 f = coeff 0 g) (ha : coeff 0 a = 0)
    (hf : X * derivative f = f * a) (hg : X * derivative g = g * a) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n = 0
      · exact hn ▸ h₀
      apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)
      rw [← weighted_derivative_coeff, ← weighted_derivative_coeff, hf, hg, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ hij ↦ ?_
      have he : i + j = n := Finset.mem_antidiagonal.mp hij
      dsimp only
      by_cases hj : j = 0
      · rw [hj, ha, mul_zero, mul_zero]
      · rw [ih i (by omega)]

theorem weighted_derivative_product {f g a b : PowerSeries ℝ}
    (hf : X * derivative f = f * a) (hg : X * derivative g = g * b) :
    X * derivative (f * g) = f * g * (a + b) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination g * hf + f * hg

theorem mixes_unique_update (hs : 0 < s) {m r v a b c z : ℕ → ℝ}
    (hm : Mixes s m a m) (hr : Mixes 1 r b r) (hv : Mixes (s + 1) v c v)
    (hz : Mixes s m r z) (hz₀ : z 0 = v 0) (hc₀ : c 0 = 1)
    (hc : ∀ n, (s + 1) * c n = s * a n + b n) :
    z = v := by
  have hs' : 0 < s + 1 := by positivity
  apply momentSeries_injective hs'
  refine weighted_derivative_unique ?_ ?_ ?_ (momentSeries_equation hs' hv)
  · rw [momentSeries_coeff_zero, momentSeries_coeff_zero, hz₀]
  · rw [coeff_C_mul, map_sub, coeff_mk, hc₀, coeff_zero_one, sub_self, mul_zero]
  · have he : C (s + 1) * (mk c - 1) = C s * (mk a - 1) + C 1 * (mk b - 1) := by
      ext n
      rw [coeff_C_mul, map_add (coeff n), coeff_C_mul, coeff_C_mul, map_sub, map_sub, map_sub, coeff_mk,
        coeff_mk, coeff_mk]
      linear_combination hc n
    rw [momentSeries_mix hs hz, ← momentSeries_one r, he]
    exact weighted_derivative_product (momentSeries_equation hs hm)
      (momentSeries_equation zero_lt_one hr)

end CovarianceLoss.Dirichlet
