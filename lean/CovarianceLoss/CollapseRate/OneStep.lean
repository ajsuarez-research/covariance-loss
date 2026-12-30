import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap











namespace CovarianceLoss.CollapseRate

open MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E] {P : Measure E}
  [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
theorem exp_le_quadratic {u v : ℝ} (hu : |u| ≤ v) (hv : v ≤ 1) :
    Real.exp u ≤ 1 + u + (1 + v) / 2 * u ^ 2 := by
  have h := Real.exp_bound (hu.trans hv) (n := 3) (by norm_num)
  have h1 := (abs_le.1 h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  norm_num at h1
  have h2 : |u| ^ 3 ≤ v * u ^ 2 := by
    calc |u| ^ 3 = |u| * |u| ^ 2 := by ring
      _ ≤ v * |u| ^ 2 := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = v * u ^ 2 := by rw [sq_abs]
  have h3 : 0 ≤ v * u ^ 2 := mul_nonneg ((abs_nonneg _).trans hu) (sq_nonneg _)
  nlinarith

 
theorem quadratic_step {S : H →L[ℝ] H} (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) {N : ℝ} (hN : 0 ≤ N)
    (θ v : H) :
    (N + 1) * ⟪θ + (N + 1)⁻¹ • v, S (θ + (N + 1)⁻¹ • v)⟫ =
      N * ⟪θ, S θ⟫ + ⟪θ, S θ⟫ + 2 * ⟪S θ, v⟫ + (N + 1)⁻¹ * ⟪v, S v⟫ := by
  have hN' : (N + 1) ≠ 0 := by positivity
  have h1 : ⟪v, S θ⟫ = ⟪S θ, v⟫ := real_inner_comm _ _
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h1, ← hS θ v]
  field_simp
  ring

 
theorem integral_exp_le {l w : E → ℝ} {s g v L D W Y : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hg : 0 ≤ g)
    (hv : v ≤ 1) (hv0 : 0 ≤ v) (hub : ∀ y, |-s * l y - s / 2 * g * w y| ≤ v)
    (hl0 : ∫ y, l y ∂P = 0) (hW : W ≤ ∫ y, w y ∂P) (hY : ∫ y, l y ^ 2 ∂P ≤ Y)
    (hl : ∀ y, |l y| ≤ L) (hw : ∀ y, |w y| ≤ D) (hL : 0 ≤ L) :
    ∫ y, Real.exp (-s * l y - s / 2 * g * w y) ∂P ≤
      Real.exp (-(s / 2) * g * W +
        (1 + v) / 2 * (s ^ 2 * Y + (g * (L * D) + g ^ 2 / 4 * D ^ 2))) := by
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hE : Nonempty E := P.nonempty_of_neZero
  have hD : 0 ≤ D := (abs_nonneg _).trans (hw hE.some)
  have hu1 : ∫ y, (-s * l y - s / 2 * g * w y) ∂P ≤ -(s / 2) * g * W := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul, hl0, mul_zero, zero_sub]
    have := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ s / 2 * g)
    linarith
  have hu2 : ∫ y, (-s * l y - s / 2 * g * w y) ^ 2 ∂P ≤
      s ^ 2 * Y + (g * (L * D) + g ^ 2 / 4 * D ^ 2) := by
    have a1 (y : E) : (-s * l y - s / 2 * g * w y) ^ 2 ≤
        s ^ 2 * l y ^ 2 + (g * (L * D) + g ^ 2 / 4 * D ^ 2) := by
      have b1 : (-s * l y - s / 2 * g * w y) ^ 2 =
          s ^ 2 * l y ^ 2 + s ^ 2 * (g * (l y * w y)) + s ^ 2 * (g ^ 2 / 4 * w y ^ 2) := by ring
      have b2 : l y * w y ≤ L * D := (le_abs_self _).trans
        ((abs_mul _ _).le.trans (mul_le_mul (hl y) (hw y) (abs_nonneg _) hL))
      have b3 : w y ^ 2 ≤ D ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hw y) 2
      have b4 : s ^ 2 * (g * (l y * w y)) ≤ 1 * (g * (L * D)) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 hg) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hs2 (by positivity))
      have b5 : s ^ 2 * (g ^ 2 / 4 * w y ^ 2) ≤ 1 * (g ^ 2 / 4 * D ^ 2) := by gcongr
      rw [b1]
      linarith
    calc ∫ y, (-s * l y - s / 2 * g * w y) ^ 2 ∂P
        ≤ ∫ y, (s ^ 2 * l y ^ 2 + (g * (L * D) + g ^ 2 / 4 * D ^ 2)) ∂P :=
          integral_mono Integrable.of_finite Integrable.of_finite a1
      _ = s ^ 2 * (∫ y, l y ^ 2 ∂P) + (g * (L * D) + g ^ 2 / 4 * D ^ 2) := by
          rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
            integral_const]
          simp
      _ ≤ _ := by gcongr
  calc ∫ y, Real.exp (-s * l y - s / 2 * g * w y) ∂P
      ≤ ∫ y, (1 + (-s * l y - s / 2 * g * w y) +
          (1 + v) / 2 * (-s * l y - s / 2 * g * w y) ^ 2) ∂P :=
        integral_mono Integrable.of_finite Integrable.of_finite
          fun y => exp_le_quadratic (hub y) hv
    _ = (∫ y, (-s * l y - s / 2 * g * w y) ∂P +
          (1 + v) / 2 * ∫ y, (-s * l y - s / 2 * g * w y) ^ 2 ∂P) + 1 := by
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
          integral_const]
        simp
        ring
    _ ≤ Real.exp (∫ y, (-s * l y - s / 2 * g * w y) ∂P +
          (1 + v) / 2 * ∫ y, (-s * l y - s / 2 * g * w y) ^ 2 ∂P) := Real.add_one_le_exp _
    _ ≤ _ := by
        refine Real.exp_le_exp.2 (add_le_add hu1 ?_)
        exact mul_le_mul_of_nonneg_left hu2 (by linarith)

 
theorem exponent_le {M c₀ e s δ η ρ g v X R t : ℝ} (hM : 1 ≤ M) (hs0 : 0 < s) (hs1 : s < 1)
    (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ) (hg0 : 0 < g) (hv1 : v ≤ 1) (ht0 : 0 ≤ t)
    (hX0 : 0 ≤ X) (hc : c₀ * t ≤ X) (hRX : X - 2 * M * η * t ≤ R)
    (h1' : (1 + v) * s ≤ (1 + s) / 2) (h2 : 9 * M ^ 3 * η ≤ s * (1 - s) * c₀ / 4)
    (h3 : ρ + 4 * M ^ 2 * η + 16 * M ^ 5 * δ + 16 * M ^ 6 * g ≤ s * e) :
    -(s / 2) * R + (-(s / 2) * g * (2 * e - 8 * M ^ 2 * η) + (1 + v) / 2 *
      (s ^ 2 * (X + 8 * M ^ 3 * η * t) +
        (g * (2 * M ^ 2 * δ * (8 * M ^ 3)) + g ^ 2 / 4 * (8 * M ^ 3) ^ 2))) ≤ -ρ * g := by
  have hM0 : 0 < M := by linarith
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hv2 : (1 + v) / 2 ≤ 1 := by linarith
  have a1 : (1 + v) / 2 * (s ^ 2 * (X + 8 * M ^ 3 * η * t) +
        (g * (2 * M ^ 2 * δ * (8 * M ^ 3)) + g ^ 2 / 4 * (8 * M ^ 3) ^ 2)) ≤
      s / 2 * ((1 + s) / 2) * X + 8 * M ^ 3 * η * t +
        (16 * M ^ 5 * δ * g + 16 * M ^ 6 * g ^ 2) := by
    calc _ = s / 2 * ((1 + v) * s) * X + (1 + v) / 2 * s ^ 2 * (8 * M ^ 3 * η * t) +
          (1 + v) / 2 * (16 * M ^ 5 * δ * g + 16 * M ^ 6 * g ^ 2) := by ring
      _ ≤ s / 2 * ((1 + s) / 2) * X + 1 * 1 * (8 * M ^ 3 * η * t) +
          1 * (16 * M ^ 5 * δ * g + 16 * M ^ 6 * g ^ 2) := by gcongr
      _ = _ := by ring
  have a2 : -(s / 2) * R ≤ -(s / 2) * X + M * η * t := by
    have := mul_le_mul_of_nonneg_left hRX (by positivity : 0 ≤ s / 2)
    have b : s * (M * η * t) ≤ 1 * (M * η * t) := by gcongr
    nlinarith
  have a3 : s * (1 - s) / 4 * (c₀ * t) ≤ s * (1 - s) / 4 * X :=
    mul_le_mul_of_nonneg_left hc (div_nonneg (mul_nonneg hs0.le (by linarith)) (by norm_num))
  have a4 : M * η * t + 8 * M ^ 3 * η * t ≤ s * (1 - s) * c₀ / 4 * t := by
    have b1 : M ≤ M ^ 3 := le_self_pow₀ hM three_ne_zero
    have b2 : M * η * t ≤ M ^ 3 * η * t := by gcongr
    have b3 := mul_le_mul_of_nonneg_right h2 ht0
    nlinarith
  have a5 := mul_le_mul_of_nonneg_right h3 hg0.le
  have a6 : s * (4 * M ^ 2 * η * g) ≤ 1 * (4 * M ^ 2 * η * g) := by gcongr
  have a7 : -(s / 2) * g * (2 * e - 8 * M ^ 2 * η) = -(s * e * g) + s * (4 * M ^ 2 * η * g) := by
    ring
  have a8 : (ρ + 4 * M ^ 2 * η + 16 * M ^ 5 * δ + 16 * M ^ 6 * g) * g =
      ρ * g + 4 * M ^ 2 * η * g + 16 * M ^ 5 * δ * g + 16 * M ^ 6 * g ^ 2 := by ring
  have a9 : s / 2 * ((1 + s) / 2) * X = s / 2 * X - s * (1 - s) / 4 * X := by ring
  have a10 : s * (1 - s) / 4 * (c₀ * t) = s * (1 - s) * c₀ / 4 * t := by ring
  rw [a7]
  rw [a8] at a5
  rw [a9] at a1
  rw [a10] at a3
  linarith

variable {S A A' : H →L[ℝ] H} {ζ : E → H} {M c₀ e s δ η ρ N : ℝ} {θ : H}

 
theorem one_step (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) (hS0 : ∀ x, 0 ≤ ⟪x, S x⟫) (hM : 1 ≤ M)
    (hSM : ‖S‖ ≤ M) (hAM : ‖A‖ ≤ M) (hAM' : ‖A'‖ ≤ M) (hη : ‖A' - A‖ ≤ η)
    (hζ2 : ∀ y, ‖ζ y‖ ≤ 2) (hζ0 : ∀ x : H, ∫ y, ⟪x, ζ y⟫ ∂P = 0) (hadj : ∀ x, ∃ x', ∀ y,
      ⟪x, A' (ζ y)⟫ = ⟪x', ζ y⟫)
    (hid : ∀ x, ⟪x, S x⟫ - 2 * ⟪S x, A x⟫ = ∫ y, ⟪S x, A (ζ y)⟫ ^ 2 ∂P)
    (hc : ∀ x, c₀ * ‖x‖ ^ 2 ≤ ∫ y, ⟪S x, A (ζ y)⟫ ^ 2 ∂P)
    (he : ∫ y, ⟪A (ζ y), S (A (ζ y))⟫ ∂P = 2 * e) (hs0 : 0 < s) (hs1 : s < 1) (hδ : ‖θ‖ ≤ δ)
    (hδ1 : δ ≤ 1) (hN : 0 ≤ N) (h1 : 2 * M ^ 2 * δ + 4 * M ^ 3 * (N + 1)⁻¹ ≤ 1)
    (h1' : (1 + (2 * M ^ 2 * δ + 4 * M ^ 3 * (N + 1)⁻¹)) * s ≤ (1 + s) / 2)
    (h2 : 9 * M ^ 3 * η ≤ s * (1 - s) * c₀ / 4)
    (h3 : ρ + 4 * M ^ 2 * η + 16 * M ^ 5 * δ + 16 * M ^ 6 * (N + 1)⁻¹ ≤ s * e) :
    ∫ y, Real.exp (-(s / 2) * ((N + 1) * ⟪θ + (N + 1)⁻¹ • (A' (ζ y) - A' θ),
        S (θ + (N + 1)⁻¹ • (A' (ζ y) - A' θ))⟫)) ∂P ≤
      Real.exp (-ρ * (N + 1)⁻¹) * Real.exp (-(s / 2) * (N * ⟪θ, S θ⟫)) := by
  have hM0 : 0 < M := by linarith
  have hθ0 := norm_nonneg θ
  have hδ0 : 0 ≤ δ := hθ0.trans hδ
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  set g : ℝ := (N + 1)⁻¹ with hg
  have hg0 : 0 < g := by positivity
  have hg1 : g ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set v : ℝ := 2 * M ^ 2 * δ + 4 * M ^ 3 * g with hv
  have hSx (x : H) : ‖S x‖ ≤ M * ‖x‖ := (S.le_opNorm x).trans (by gcongr)
  have hAx (x : H) : ‖A x‖ ≤ M * ‖x‖ := (A.le_opNorm x).trans (by gcongr)
  have hAx' (x : H) : ‖A' x‖ ≤ M * ‖x‖ := (A'.le_opNorm x).trans (by gcongr)
  have hdx (x : H) : ‖A' x - A x‖ ≤ η * ‖x‖ := by
    exact ((A' - A).le_opNorm x).trans (by gcongr)
  have hξ (y : E) : ‖A' (ζ y)‖ ≤ 2 * M := (hAx' _).trans (by nlinarith [hζ2 y])
  have hξ1 (y : E) : ‖A (ζ y)‖ ≤ 2 * M := (hAx _).trans (by nlinarith [hζ2 y])
  have hξd (y : E) : ‖A' (ζ y) - A (ζ y)‖ ≤ 2 * η := (hdx _).trans (by nlinarith [hζ2 y])
  have hcent (x : H) : ∫ y, ⟪x, A' (ζ y)⟫ ∂P = 0 := by
    obtain ⟨x', hx'⟩ := hadj x
    simp only [hx', hζ0]
   
  set l : E → ℝ := fun y => ⟪S θ, A' (ζ y)⟫ with hl
  set w : E → ℝ := fun y => ⟪A' (ζ y), S (A' (ζ y))⟫ - 2 * ⟪S (A' θ), A' (ζ y)⟫ with hw
  set u : E → ℝ := fun y => -s * l y - s / 2 * g * w y with hu
  have hlb (y : E) : |l y| ≤ 2 * M ^ 2 * ‖θ‖ := by
    calc |l y| ≤ ‖S θ‖ * ‖A' (ζ y)‖ := abs_real_inner_le_norm _ _
      _ ≤ (M * ‖θ‖) * (2 * M) := mul_le_mul (hSx θ) (hξ y) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hwb (y : E) : |w y| ≤ 8 * M ^ 3 := by
    have a1 : |⟪A' (ζ y), S (A' (ζ y))⟫| ≤ 4 * M ^ 3 := by
      calc _ ≤ ‖A' (ζ y)‖ * ‖S (A' (ζ y))‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * M) * (M * (2 * M)) := mul_le_mul (hξ y)
            ((hSx _).trans (by gcongr; exact hξ y)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have a2 : |⟪S (A' θ), A' (ζ y)⟫| ≤ 2 * M ^ 3 := by
      calc _ ≤ ‖S (A' θ)‖ * ‖A' (ζ y)‖ := abs_real_inner_le_norm _ _
        _ ≤ (M * (M * 1)) * (2 * M) := mul_le_mul ((hSx _).trans (by
            gcongr
            exact (hAx' θ).trans (by gcongr; exact hδ.trans hδ1))) (hξ y) (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
    calc |w y| ≤ |⟪A' (ζ y), S (A' (ζ y))⟫| + |2 * ⟪S (A' θ), A' (ζ y)⟫| := abs_sub _ _
      _ ≤ 4 * M ^ 3 + 2 * (2 * M ^ 3) := by
          rw [abs_mul, abs_two]
          linarith
      _ = _ := by ring
  have hub (y : E) : |u y| ≤ v := by
    calc |u y| ≤ |-s * l y| + |s / 2 * g * w y| := abs_sub _ _
      _ = s * |l y| + s / 2 * g * |w y| := by
          rw [abs_mul, abs_neg, abs_of_pos hs0, abs_mul, abs_of_pos (by positivity : 0 < s / 2 * g)]
      _ ≤ 1 * (2 * M ^ 2 * δ) + 1 / 2 * g * (8 * M ^ 3) := by
          have b1 := hlb y
          have b2 := hwb y
          have b3 : 2 * M ^ 2 * ‖θ‖ ≤ 2 * M ^ 2 * δ := by gcongr
          gcongr
          exact b1.trans b3
      _ = v := by rw [hv]; ring
   
  set R : ℝ := ⟪θ, S θ⟫ - 2 * ⟪S θ, A' θ⟫ with hR
  have hpt (y : E) : Real.exp (-(s / 2) * ((N + 1) * ⟪θ + g • (A' (ζ y) - A' θ),
        S (θ + g • (A' (ζ y) - A' θ))⟫)) ≤
      Real.exp (-(s / 2) * (N * ⟪θ, S θ⟫)) * (Real.exp (-(s / 2) * R) * Real.exp (u y)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [hg, quadratic_step hS hN, ← hg]
    have a1 : ⟪A' (ζ y) - A' θ, S (A' (ζ y) - A' θ)⟫ =
        w y + ⟪A' θ, S (A' θ)⟫ := by
      have b1 : ⟪A' (ζ y), S (A' θ)⟫ = ⟪S (A' θ), A' (ζ y)⟫ := real_inner_comm _ _
      simp only [hw, map_sub, inner_sub_left, inner_sub_right, b1, ← hS (A' θ) (A' (ζ y))]
      ring
    have a2 := mul_nonneg hg0.le (hS0 (A' θ))
    rw [a1, inner_sub_right]
    simp only [hu, hl, hR]
    nlinarith [mul_nonneg hs0.le a2]
   
  set t : ℝ := ‖θ‖ ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  set X : ℝ := ∫ y, ⟪S θ, A (ζ y)⟫ ^ 2 ∂P with hX
  have hX0 : 0 ≤ X := integral_nonneg fun y => sq_nonneg _
  have hv0 : 0 ≤ v := by positivity
  have hRX : X - 2 * M * η * t ≤ R := by
    have a1 : R = X - 2 * ⟪S θ, A' θ - A θ⟫ := by
      rw [hX, ← hid θ, hR, inner_sub_right]
      ring
    have a2 : ⟪S θ, A' θ - A θ⟫ ≤ M * η * t := by
      calc _ ≤ ‖S θ‖ * ‖A' θ - A θ‖ := real_inner_le_norm _ _
        _ ≤ (M * ‖θ‖) * (η * ‖θ‖) := mul_le_mul (hSx θ) (hdx θ) (norm_nonneg _) (by positivity)
        _ = _ := by rw [ht]; ring
    linarith
  have hl2 : ∫ y, l y ^ 2 ∂P ≤ X + 8 * M ^ 3 * η * t := by
    have a1 (y : E) : l y ^ 2 ≤ ⟪S θ, A (ζ y)⟫ ^ 2 + 8 * M ^ 3 * η * t := by
      have b1 : l y ^ 2 - ⟪S θ, A (ζ y)⟫ ^ 2 =
          ⟪S θ, A' (ζ y) - A (ζ y)⟫ * ⟪S θ, A' (ζ y) + A (ζ y)⟫ := by
        rw [inner_sub_right, inner_add_right]
        ring
      have b2 : |⟪S θ, A' (ζ y) - A (ζ y)⟫| ≤ M * ‖θ‖ * (2 * η) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hSx θ) (hξd y) (norm_nonneg _) (by positivity))
      have b3 : |⟪S θ, A' (ζ y) + A (ζ y)⟫| ≤ M * ‖θ‖ * (4 * M) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (hSx θ)
          ((norm_add_le _ _).trans (by linarith [hξ y, hξ1 y])) (norm_nonneg _) (by positivity))
      have b4 := (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul b2 b3 (abs_nonneg _) (by positivity)))
      rw [← b1] at b4
      have b5 : M * ‖θ‖ * (2 * η) * (M * ‖θ‖ * (4 * M)) = 8 * M ^ 3 * η * t := by
        rw [ht]
        ring
      linarith
    calc ∫ y, l y ^ 2 ∂P ≤ ∫ y, (⟪S θ, A (ζ y)⟫ ^ 2 + 8 * M ^ 3 * η * t) ∂P :=
          integral_mono Integrable.of_finite Integrable.of_finite a1
      _ = _ := by
          rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const]
          simp [hX]
  have hw1 : 2 * e - 8 * M ^ 2 * η ≤ ∫ y, w y ∂P := by
    have a1 (y : E) : ⟪A (ζ y), S (A (ζ y))⟫ - 8 * M ^ 2 * η ≤ ⟪A' (ζ y), S (A' (ζ y))⟫ := by
      have b1 : ⟪A (ζ y), S (A (ζ y))⟫ - ⟪A' (ζ y), S (A' (ζ y))⟫ =
          -(⟪A' (ζ y) - A (ζ y), S (A' (ζ y))⟫ + ⟪A (ζ y), S (A' (ζ y) - A (ζ y))⟫) := by
        simp only [map_sub, inner_sub_left, inner_sub_right]
        ring
      have b2 : |⟪A' (ζ y) - A (ζ y), S (A' (ζ y))⟫| ≤ 2 * η * (M * (2 * M)) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (hξd y)
          ((hSx _).trans (by gcongr; exact hξ y)) (norm_nonneg _) (by positivity))
      have b3 : |⟪A (ζ y), S (A' (ζ y) - A (ζ y))⟫| ≤ 2 * M * (M * (2 * η)) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (hξ1 y)
          ((hSx _).trans (by gcongr; exact hξd y)) (norm_nonneg _) (by positivity))
      have b4 := neg_abs_le ⟪A' (ζ y) - A (ζ y), S (A' (ζ y))⟫
      have b5 := neg_abs_le ⟪A (ζ y), S (A' (ζ y) - A (ζ y))⟫
      nlinarith
    have a2 : ∫ y, w y ∂P = ∫ y, ⟪A' (ζ y), S (A' (ζ y))⟫ ∂P := by
      simp only [hw]
      rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, hcent,
        mul_zero, sub_zero]
    have a3 := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite a1
    rw [integral_sub Integrable.of_finite Integrable.of_finite, he, integral_const] at a3
    rw [a2]
    simpa using a3
  have hexp := integral_exp_le (P := P) hs0 hs1.le hg0.le h1 hv0 hub (hcent _) hw1 hl2
    (fun y => (hlb y).trans (by gcongr : _ ≤ 2 * M ^ 2 * δ)) hwb (by positivity)
  have hfin := exponent_le (e := e) hM hs0 hs1 hη0 hδ0 hg0 h1 ht0 hX0 (hc θ) hRX h1' h2 h3
  calc ∫ y, Real.exp (-(s / 2) * ((N + 1) * ⟪θ + g • (A' (ζ y) - A' θ),
        S (θ + g • (A' (ζ y) - A' θ))⟫)) ∂P
      ≤ ∫ y, Real.exp (-(s / 2) * (N * ⟪θ, S θ⟫)) *
          (Real.exp (-(s / 2) * R) * Real.exp (u y)) ∂P :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = Real.exp (-(s / 2) * (N * ⟪θ, S θ⟫)) *
          (Real.exp (-(s / 2) * R) * ∫ y, Real.exp (u y) ∂P) := by
        rw [integral_const_mul, integral_const_mul]
    _ ≤ Real.exp (-(s / 2) * (N * ⟪θ, S θ⟫)) * Real.exp (-ρ * g) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        refine (mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 hfin
    _ = _ := mul_comm _ _

end CovarianceLoss.CollapseRate
