import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Process.Filtration





























namespace CovarianceLoss.TimeDependentUrn

open MeasureTheory Filter Set
open scoped Topology

section Step

 
noncomputable def stepSize (δ : ℝ) : ℝ := δ / (1 + δ)

theorem stepSize_mem {δ : ℝ} (hδ : 0 ≤ δ) : stepSize δ ∈ Icc (0 : ℝ) 1 := by
  have h : 0 < 1 + δ := by linarith
  exact ⟨div_nonneg hδ h.le, (div_le_one h).2 (by linarith)⟩

theorem stepSize_mono {δ η : ℝ} (hη : 0 ≤ η) (h : η ≤ δ) : stepSize η ≤ stepSize δ := by
  unfold stepSize
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith




theorem proportion_add {T F : ℝ} (hT : 0 < T) (hF : 0 ≤ F) (v ξ : ℝ) :
    (v * T + F * ξ) / (T + F) = v + stepSize (F / T) * (ξ - v) := by
  unfold stepSize
  have h1 : T + F ≠ 0 := by positivity
  have h2 : T ≠ 0 := hT.ne'
  field_simp
  ring

 
def stepTest (c : ℝ) (h : ℝ → ℝ) (v : ℝ) : ℝ :=
  v * h (v + c * (1 - v)) + (1 - v) * h (v - c * v)

theorem up_mem {c v : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    v + c * (1 - v) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨hv0, hv1⟩ := hv
  constructor
  · nlinarith [mul_nonneg hc0 (sub_nonneg.2 hv1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hv1)]

theorem down_mem {c v : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    v - c * v ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨hv0, hv1⟩ := hv
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hc1) hv0]
  · nlinarith [mul_nonneg hc0 hv0]

theorem continuous_stepTest (c : ℝ) {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (stepTest c h) := by
  unfold stepTest
  fun_prop

 
theorem stepTest_affine (c α β v : ℝ) : stepTest c (fun x => α * x + β) v = α * v + β := by
  unfold stepTest
  ring

theorem stepTest_mul_le {h : ℝ → ℝ} (hh : ConvexOn ℝ (Icc 0 1) h) {c t v : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    stepTest (t * c) h v ≤ stepTest c h v := by
  have hup := up_mem hc hv
  have hdn := down_mem hc hv
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨hv0, hv1⟩ := hv
  have h1 := hh.2 hup hdn
    (show (0 : ℝ) ≤ (1 - t) * v + t from add_nonneg (mul_nonneg (sub_nonneg.2 ht1) hv0) ht0)
    (show (0 : ℝ) ≤ (1 - t) * (1 - v) from mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hv1))
    (by ring)
  have h2 := hh.2 hup hdn
    (show (0 : ℝ) ≤ (1 - t) * v from mul_nonneg (sub_nonneg.2 ht1) hv0)
    (show (0 : ℝ) ≤ (1 - t) * (1 - v) + t from
      add_nonneg (mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hv1)) ht0)
    (by ring)
  simp only [smul_eq_mul] at h1 h2
  have e1 : ((1 - t) * v + t) * (v + c * (1 - v)) + (1 - t) * (1 - v) * (v - c * v) =
      v + t * c * (1 - v) := by ring
  have e2 : (1 - t) * v * (v + c * (1 - v)) + ((1 - t) * (1 - v) + t) * (v - c * v) =
      v - t * c * v := by ring
  rw [e1] at h1
  rw [e2] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hv0
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hv1)
  unfold stepTest
  linarith



theorem stepTest_mono {h : ℝ → ℝ} (hh : ConvexOn ℝ (Icc 0 1) h) {c c' v : ℝ} (hc' : 0 ≤ c')
    (hcc : c' ≤ c) (hc : c ≤ 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    stepTest c' h v ≤ stepTest c h v := by
  rcases eq_or_lt_of_le (hc'.trans hcc) with h0 | h0
  · have h1 : c' = c := le_antisymm hcc (h0 ▸ hc')
    rw [h1]
  · have ht : c' / c ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hc' h0.le, (div_le_one h0).2 hcc⟩
    have h1 := stepTest_mul_le hh ⟨h0.le, hc⟩ ht hv
    rwa [div_mul_cancel₀ c' h0.ne'] at h1

 
theorem jensen_three {S : Set ℝ} {h : ℝ → ℝ} (hh : ConvexOn ℝ S h) {p₁ p₂ p₃ w₁ w₂ w₃ M q : ℝ}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hp₃ : p₃ ∈ S) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hM : w₁ + w₂ + w₃ = M) (hq : w₁ * p₁ + w₂ * p₂ + w₃ * p₃ = M * q) :
    M * h q ≤ w₁ * h p₁ + w₂ * h p₂ + w₃ * h p₃ := by
  have hM0 : 0 ≤ M := by rw [← hM]; positivity
  rcases eq_or_lt_of_le hM0 with h0 | h0
  · have h1 : w₁ = 0 := by linarith
    have h2 : w₂ = 0 := by linarith
    have h3 : w₃ = 0 := by linarith
    rw [← h0, h1, h2, h3]
    simp
  · have key := hh.map_sum_le (t := Finset.univ) (w := ![w₁ / M, w₂ / M, w₃ / M])
      (p := ![p₁, p₂, p₃])
      (fun i _ => by fin_cases i <;> simp <;> positivity)
      (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [← add_div, ← add_div, hM, div_self h0.ne'])
      (fun i _ => by fin_cases i <;> simpa)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul] at key
    have hq' : w₁ / M * p₁ + w₂ / M * p₂ + w₃ / M * p₃ = q := by
      field_simp
      linarith
    rw [hq'] at key
    calc M * h q ≤ M * (w₁ / M * h p₁ + w₂ / M * h p₂ + w₃ / M * h p₃) :=
          mul_le_mul_of_nonneg_left key hM0
      _ = w₁ * h p₁ + w₂ * h p₂ + w₃ * h p₃ := by field_simp





theorem convexOn_stepTest {h : ℝ → ℝ} (hh : ConvexOn ℝ (Icc 0 1) h) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : ConvexOn ℝ (Icc 0 1) (stepTest c h) := by
  refine LinearOrder.convexOn_of_lt (convex_Icc 0 1) fun x hx y hy hxy a b ha hb hab => ?_
  obtain rfl : b = 1 - a := by linarith
  have hx' := hx
  have hy' := hy
  have hc' := hc
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have hd : 0 < y - x := sub_pos.2 hxy
  have hD : 0 < (1 - c) * (y - x) + c := by
    rcases eq_or_lt_of_le hc0 with h0 | h0
    · rw [← h0]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hc1) hd.le]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β * ((1 - c) * (y - x) + c) = (1 - c) * a * (1 - a) * (y - x) ^ 2 :=
    ⟨(1 - c) * a * (1 - a) * (y - x) ^ 2 / ((1 - c) * (y - x) + c), div_mul_cancel₀ _ hD.ne'⟩
  have hn : 0 ≤ (1 - c) * a * (1 - a) * (y - x) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hc1) ha.le) hb.le) (sq_nonneg _)
  have hβ0 : 0 ≤ β := by
    by_contra hneg
    have h1 : β * ((1 - c) * (y - x) + c) < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hD
    linarith
  have hβ1 : β ≤ a * (1 - a) * (y - x) := by
    refine le_of_mul_le_mul_right ?_ hD
    rw [hβ]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) hd.le) hc0]
  have hz : a * x + (1 - a) * y ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [mul_nonneg ha.le hx0, mul_nonneg hb.le hy0],
      by nlinarith [mul_nonneg ha.le (sub_nonneg.2 hx1), mul_nonneg hb.le (sub_nonneg.2 hy1)]⟩
  have J1 := jensen_three hh (p₁ := x - c * x) (p₂ := y - c * y) (p₃ := y + c * (1 - y))
    (w₁ := a * (1 - x) - β) (w₂ := (1 - a) * (1 - y)) (w₃ := β)
    (M := 1 - (a * x + (1 - a) * y))
    (q := a * x + (1 - a) * y - c * (a * x + (1 - a) * y))
    (down_mem hc' hx') (down_mem hc' hy') (up_mem hc' hy')
    (by nlinarith [mul_nonneg ha.le (sub_nonneg.2 hy1), mul_nonneg (mul_nonneg ha.le ha.le) hd.le])
    (mul_nonneg hb.le (sub_nonneg.2 hy1)) hβ0 (by ring) (by linear_combination hβ)
  have J2 := jensen_three hh (p₁ := x - c * x) (p₂ := x + c * (1 - x)) (p₃ := y + c * (1 - y))
    (w₁ := β) (w₂ := a * x) (w₃ := (1 - a) * y - β)
    (M := a * x + (1 - a) * y)
    (q := a * x + (1 - a) * y + c * (1 - (a * x + (1 - a) * y)))
    (down_mem hc' hx') (up_mem hc' hx') (up_mem hc' hy') hβ0 (mul_nonneg ha.le hx0)
    (by
      nlinarith [mul_nonneg hb.le (mul_nonneg hb.le hy0), mul_nonneg (mul_nonneg hb.le ha.le) hx0])
    (by ring) (by linear_combination (-1 : ℝ) * hβ)
  simp only [smul_eq_mul]
  unfold stepTest
  linarith

end Step

section Order



def ConvexLE (μ ν : Measure ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → ConvexOn ℝ (Icc 0 1) g → ∫ x, g x ∂μ ≤ ∫ x, g x ∂ν

theorem ConvexLE.refl (μ : Measure ℝ) : ConvexLE μ μ := fun _ _ _ => le_rfl

theorem ConvexLE.trans {μ ν ρ : Measure ℝ} (h₁ : ConvexLE μ ν) (h₂ : ConvexLE ν ρ) :
    ConvexLE μ ρ := fun g hg hc => (h₁ g hg hc).trans (h₂ g hg hc)

 
theorem ConvexLE.integral_le {μ ν : Measure ℝ} (h : ConvexLE μ ν) (hμ : μ (Icc 0 1)ᶜ = 0)
    (hν : ν (Icc 0 1)ᶜ = 0) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hc : ConvexOn ℝ (Icc 0 1) g) : ∫ x, g x ∂μ ≤ ∫ x, g x ∂ν := by
  have hp : ∀ x : ℝ, max 0 (min x 1) ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have he : ∀ x ∈ Icc (0 : ℝ) 1, max 0 (min x 1) = x := fun x hx => by
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hgc : Continuous fun x : ℝ => g (max 0 (min x 1)) :=
    hg.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hp
  have hcc : ConvexOn ℝ (Icc 0 1) fun x : ℝ => g (max 0 (min x 1)) :=
    hc.congr fun x hx => by rw [he x hx]
  have hae (ρ : Measure ℝ) (hρ : ρ (Icc 0 1)ᶜ = 0) :
      ∫ x, g (max 0 (min x 1)) ∂ρ = ∫ x, g x ∂ρ := by
    refine integral_congr_ae ?_
    have h1 : ∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      exact hρ
    filter_upwards [h1] with x hx
    rw [he x hx]
  rw [← hae μ hμ, ← hae ν hν]
  exact h _ hgc hcc



theorem convexLE_iff_printed {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Icc 0 1)ᶜ = 0) (hν : ν (Icc 0 1)ᶜ = 0) :
    ConvexLE μ ν ↔ ∀ h : ℝ → ℝ, ContinuousOn h (Icc 0 1) → ConvexOn ℝ (Icc 0 1) h →
      (∀ x ∈ Icc (0 : ℝ) 1, h x ∈ Icc (0 : ℝ) 2) → ∫ x, h x ∂μ ≤ ∫ x, h x ∂ν := by
  refine ⟨fun H h hh hc _ => H.integral_le hμ hν hh hc, fun H g hg hc => ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) 1))
  have hD : 0 < |C| + 1 := by positivity
  have hK : 0 < (|C| + 1)⁻¹ := inv_pos.2 hD
  have hb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ |C| + 1 := fun x hx => by
    have h1 := hC x hx
    rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self C]
  have hi (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ρ (Icc 0 1)ᶜ = 0) : Integrable g ρ := by
    refine Integrable.of_bound hg.aestronglyMeasurable (|C| + 1) ?_
    have h1 : ∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      exact hρ
    filter_upwards [h1] with x hx
    rw [Real.norm_eq_abs]
    exact hb x hx
  have hint (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ρ (Icc 0 1)ᶜ = 0) :
      ∫ x, (|C| + 1)⁻¹ * (g x + (|C| + 1)) ∂ρ = (|C| + 1)⁻¹ * (∫ x, g x ∂ρ + (|C| + 1)) := by
    rw [integral_const_mul, integral_add (hi ρ hρ) (integrable_const _), integral_const,
      probReal_univ, one_smul]
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) fun x => (|C| + 1)⁻¹ * (g x + (|C| + 1)) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have h1 := hc.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    have h3 : a * ((|C| + 1)⁻¹ * (g x + (|C| + 1))) + b * ((|C| + 1)⁻¹ * (g y + (|C| + 1))) =
        (|C| + 1)⁻¹ * (a * g x + b * g y + (|C| + 1)) := by
      linear_combination ((|C| + 1)⁻¹ * (|C| + 1)) * hab
    rw [h3]
    exact mul_le_mul_of_nonneg_left (by linarith) hK.le
  have key := H (fun x => (|C| + 1)⁻¹ * (g x + (|C| + 1)))
    (continuous_const.mul (hg.add continuous_const)).continuousOn hconv fun x hx => by
      have h1 := abs_le.1 (hb x hx)
      refine ⟨mul_nonneg hK.le (by linarith [h1.1]), ?_⟩
      rw [inv_mul_le_iff₀ hD]
      linarith [h1.2]
  rw [hint μ hμ, hint ν hν] at key
  linarith [le_of_mul_le_mul_left key hK]

end Order

section Urn

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}




structure IsUrn (P : Measure Ω) (ℱ : Filtration ℕ m₀) (c : ℕ → ℝ) (v ξ : ℕ → Ω → ℝ) : Prop where
  step_mem : ∀ n, c n ∈ Icc (0 : ℝ) 1
  adapted : ∀ n, StronglyMeasurable[ℱ n] (v n)
  mem : ∀ n ω, v n ω ∈ Icc (0 : ℝ) 1
  draw_measurable : ∀ n, Measurable (ξ n)
  draw_mem : ∀ n ω, ξ n ω = 0 ∨ ξ n ω = 1
  draw_mean : ∀ n, P[ξ n | ℱ n] =ᵐ[P] v n
  step : ∀ n ω, v (n + 1) ω = v n ω + c n * (ξ n ω - v n ω)

namespace IsUrn

variable {P : Measure Ω} {ℱ : Filtration ℕ m₀} {c : ℕ → ℝ} {v ξ : ℕ → Ω → ℝ}

theorem measurable (h : IsUrn P ℱ c v ξ) (n : ℕ) : Measurable (v n) :=
  ((h.adapted n).mono (ℱ.le n)).measurable

theorem integrable_comp [IsFiniteMeasure P] (h : IsUrn P ℱ c v ξ) {g : ℝ → ℝ}
    (hg : Continuous g) (n : ℕ) : Integrable (fun ω => g (v n ω)) P := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) 1))
  exact Integrable.of_bound (hg.measurable.comp (h.measurable n)).aestronglyMeasurable C
    (ae_of_all _ fun ω => hC _ (h.mem n ω))

 
theorem integral_succ [IsProbabilityMeasure P] (h : IsUrn P ℱ c v ξ) {g : ℝ → ℝ}
    (hg : Continuous g) (n : ℕ) :
    ∫ ω, g (v (n + 1) ω) ∂P = ∫ ω, stepTest (c n) g (v n ω) ∂P := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) 1))
  set G₀ : Ω → ℝ := fun ω => g (v n ω - c n * v n ω) with hG₀
  set D : Ω → ℝ := fun ω => g (v n ω + c n * (1 - v n ω)) - g (v n ω - c n * v n ω) with hD
  have hG₀m : StronglyMeasurable[ℱ n] G₀ :=
    hg.comp_stronglyMeasurable ((h.adapted n).sub ((h.adapted n).const_mul (c n)))
  have hDm : StronglyMeasurable[ℱ n] D :=
    (hg.comp_stronglyMeasurable ((h.adapted n).add
      ((stronglyMeasurable_const.sub (h.adapted n)).const_mul (c n)))).sub hG₀m
  have hG₀b (ω : Ω) : ‖G₀ ω‖ ≤ C := hC _ (down_mem (h.step_mem n) (h.mem n ω))
  have hDb (ω : Ω) : ‖D ω‖ ≤ C + C :=
    (norm_sub_le _ _).trans (add_le_add (hC _ (up_mem (h.step_mem n) (h.mem n ω))) (hG₀b ω))
  have hpt (ω : Ω) : g (v (n + 1) ω) = G₀ ω + ξ n ω * D ω := by
    rw [h.step n ω]
    rcases h.draw_mem n ω with h0 | h1
    · have e : v n ω + c n * (0 - v n ω) = v n ω - c n * v n ω := by ring
      rw [h0, e]
      simp [hG₀]
    · rw [h1]
      simp [hG₀, hD]
  have hξb (ω : Ω) : ‖ξ n ω‖ ≤ 1 := by
    rcases h.draw_mem n ω with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  have hξi : Integrable (ξ n) P :=
    Integrable.of_bound (h.draw_measurable n).aestronglyMeasurable 1 (ae_of_all _ hξb)
  have hpull := condExp_stronglyMeasurable_mul_of_bound (ℱ.le n) hDm hξi (C + C)
    (ae_of_all _ hDb)
  have h1 : ∫ ω, ξ n ω * D ω ∂P = ∫ ω, v n ω * D ω ∂P := by
    calc ∫ ω, ξ n ω * D ω ∂P = ∫ ω, (D * ξ n) ω ∂P :=
          integral_congr_ae (ae_of_all _ fun ω => by simp [mul_comm])
      _ = ∫ ω, (P[D * ξ n | ℱ n]) ω ∂P := (integral_condExp (ℱ.le n)).symm
      _ = ∫ ω, (D * P[ξ n | ℱ n]) ω ∂P := integral_congr_ae hpull
      _ = ∫ ω, v n ω * D ω ∂P := integral_congr_ae (by
          filter_upwards [h.draw_mean n] with ω hω
          simp [hω, mul_comm])
  have hDm' : AEStronglyMeasurable D P := (hDm.mono (ℱ.le n)).aestronglyMeasurable
  have hi0 : Integrable G₀ P :=
    Integrable.of_bound (hG₀m.mono (ℱ.le n)).aestronglyMeasurable C (ae_of_all _ hG₀b)
  have hi1 : Integrable (fun ω => ξ n ω * D ω) P :=
    Integrable.of_bound ((h.draw_measurable n).aestronglyMeasurable.mul hDm') (C + C)
      (ae_of_all _ fun ω => by
        rw [norm_mul]
        calc ‖ξ n ω‖ * ‖D ω‖ ≤ 1 * (C + C) :=
              mul_le_mul (hξb ω) (hDb ω) (norm_nonneg _) zero_le_one
          _ = C + C := one_mul _)
  have hi2 : Integrable (fun ω => v n ω * D ω) P :=
    Integrable.of_bound ((h.measurable n).aestronglyMeasurable.mul hDm') (C + C)
      (ae_of_all _ fun ω => by
        have hv : ‖v n ω‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (h.mem n ω).1]
          exact (h.mem n ω).2
        rw [norm_mul]
        calc ‖v n ω‖ * ‖D ω‖ ≤ 1 * (C + C) :=
              mul_le_mul hv (hDb ω) (norm_nonneg _) zero_le_one
          _ = C + C := one_mul _)
  calc ∫ ω, g (v (n + 1) ω) ∂P = ∫ ω, (G₀ ω + ξ n ω * D ω) ∂P :=
        integral_congr_ae (ae_of_all _ hpt)
    _ = ∫ ω, G₀ ω ∂P + ∫ ω, ξ n ω * D ω ∂P := integral_add hi0 hi1
    _ = ∫ ω, G₀ ω ∂P + ∫ ω, v n ω * D ω ∂P := by rw [h1]
    _ = ∫ ω, (G₀ ω + v n ω * D ω) ∂P := (integral_add hi0 hi2).symm
    _ = ∫ ω, stepTest (c n) g (v n ω) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => by
          simp only [hG₀, hD, stepTest]
          ring)

variable {Ω' : Type*} {m₀' : MeasurableSpace Ω'} {P' : Measure Ω'} {ℱ' : Filtration ℕ m₀'}
  {c' : ℕ → ℝ} {v' ξ' : ℕ → Ω' → ℝ}

theorem integral_map_comp (h : IsUrn P ℱ c v ξ) {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) :
    ∫ x, g x ∂(P.map (v n)) = ∫ ω, g (v n ω) ∂P :=
  integral_map (h.measurable n).aemeasurable hg.aestronglyMeasurable



theorem convexLE_succ [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : IsUrn P ℱ c v ξ) (h' : IsUrn P' ℱ' c' v' ξ') {n : ℕ}
    (hv : ConvexLE (P'.map (v' n)) (P.map (v n))) (hc : c' n ≤ c n) :
    ConvexLE (P'.map (v' (n + 1))) (P.map (v (n + 1))) := by
  intro g hg hgc
  rw [h.integral_map_comp hg, h'.integral_map_comp hg, h.integral_succ hg, h'.integral_succ hg]
  calc ∫ ω, stepTest (c' n) g (v' n ω) ∂P' ≤ ∫ ω, stepTest (c n) g (v' n ω) ∂P' :=
        integral_mono (h'.integrable_comp (continuous_stepTest _ hg) n)
          (h'.integrable_comp (continuous_stepTest _ hg) n)
          fun ω => stepTest_mono hgc (h'.step_mem n).1 hc (h.step_mem n).2 (h'.mem n ω)
    _ = ∫ x, stepTest (c n) g x ∂(P'.map (v' n)) :=
        (h'.integral_map_comp (continuous_stepTest _ hg) n).symm
    _ ≤ ∫ x, stepTest (c n) g x ∂(P.map (v n)) :=
        hv _ (continuous_stepTest _ hg) (convexOn_stepTest hgc (h.step_mem n))
    _ = ∫ ω, stepTest (c n) g (v n ω) ∂P := h.integral_map_comp (continuous_stepTest _ hg) n



theorem convexLE [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : IsUrn P ℱ c v ξ) (h' : IsUrn P' ℱ' c' v' ξ')
    (h0 : ConvexLE (P'.map (v' 0)) (P.map (v 0))) (hc : ∀ n, c' n ≤ c n) (n : ℕ) :
    ConvexLE (P'.map (v' n)) (P.map (v n)) := by
  induction n with
  | zero => exact h0
  | succ n ih => exact h.convexLE_succ h' ih (hc n)

 
theorem convexLE_zero [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : IsUrn P ℱ c v ξ) (h' : IsUrn P' ℱ' c' v' ξ') {v₀ : ℝ} (hs : ∀ ω, v 0 ω = v₀)
    (hs' : ∀ ω, v' 0 ω = v₀) : ConvexLE (P'.map (v' 0)) (P.map (v 0)) := by
  intro g hg _
  rw [h.integral_map_comp hg, h'.integral_map_comp hg]
  simp [hs, hs']

 
theorem convexLE_limit [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : IsUrn P ℱ c v ξ) (h' : IsUrn P' ℱ' c' v' ξ')
    (hn : ∀ᶠ n in atTop, ConvexLE (P'.map (v' n)) (P.map (v n))) {V : Ω → ℝ} {V' : Ω' → ℝ}
    (hVm : AEMeasurable V P) (hVm' : AEMeasurable V' P')
    (hV : ∀ᵐ ω ∂P, Tendsto (fun n => v n ω) atTop (𝓝 (V ω)))
    (hV' : ∀ᵐ ω ∂P', Tendsto (fun n => v' n ω) atTop (𝓝 (V' ω))) :
    ConvexLE (P'.map V') (P.map V) := by
  intro g hg hgc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) 1))
  rw [integral_map hVm hg.aestronglyMeasurable, integral_map hVm' hg.aestronglyMeasurable]
  have l : Tendsto (fun n => ∫ ω, g (v n ω) ∂P) atTop (𝓝 (∫ ω, g (V ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hg.measurable.comp (h.measurable n)).aestronglyMeasurable) (integrable_const C)
      (fun n => ae_of_all _ fun ω => hC _ (h.mem n ω))
      (hV.mono fun ω hω => (hg.tendsto _).comp hω)
  have l' : Tendsto (fun n => ∫ ω, g (v' n ω) ∂P') atTop (𝓝 (∫ ω, g (V' ω) ∂P')) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hg.measurable.comp (h'.measurable n)).aestronglyMeasurable) (integrable_const C)
      (fun n => ae_of_all _ fun ω => hC _ (h'.mem n ω))
      (hV'.mono fun ω hω => (hg.tendsto _).comp hω)
  refine le_of_tendsto_of_tendsto l' l (hn.mono fun n hn => ?_)
  have h1 := hn g hg hgc
  rwa [h.integral_map_comp hg, h'.integral_map_comp hg] at h1

end IsUrn

section Masses

variable {P : Measure Ω} {ℱ : Filtration ℕ m₀}





theorem isUrn_of_masses {F : ℕ → ℝ} {S₁ S₂ ξ : ℕ → Ω → ℝ} {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hrb : 0 < r + b) (hF : ∀ n, 0 ≤ F n) (hS₁ : ∀ ω, S₁ 0 ω = r) (hS₂ : ∀ ω, S₂ 0 ω = b)
    (hred : ∀ n ω, S₁ (n + 1) ω = S₁ n ω + F n * ξ n ω)
    (hblack : ∀ n ω, S₂ (n + 1) ω = S₂ n ω + F n * (1 - ξ n ω))
    (hadapted : ∀ n, StronglyMeasurable[ℱ n] (S₁ n)) (hξm : ∀ n, Measurable (ξ n))
    (hξ : ∀ n ω, ξ n ω = 0 ∨ ξ n ω = 1)
    (hmean : ∀ n, P[ξ n | ℱ n] =ᵐ[P] fun ω => S₁ n ω / (S₁ n ω + S₂ n ω)) :
    IsUrn P ℱ (fun n => stepSize (F n / (r + b + ∑ i ∈ Finset.range n, F i)))
      (fun n ω => S₁ n ω / (S₁ n ω + S₂ n ω)) ξ := by
  have hT : ∀ n ω, S₁ n ω + S₂ n ω = r + b + ∑ i ∈ Finset.range n, F i := by
    intro n ω
    induction n with
    | zero => simp [hS₁, hS₂]
    | succ n ih =>
      rw [hred, hblack, Finset.sum_range_succ]
      linarith
  have hTpos : ∀ n, 0 < r + b + ∑ i ∈ Finset.range n, F i := fun n =>
    add_pos_of_pos_of_nonneg hrb (Finset.sum_nonneg fun i _ => hF i)
  have hS₁0 : ∀ n ω, 0 ≤ S₁ n ω := by
    intro n ω
    induction n with
    | zero => rw [hS₁]; exact hr
    | succ n ih =>
      rw [hred]
      rcases hξ n ω with h | h <;> rw [h] <;> linarith [hF n]
  have hS₂0 : ∀ n ω, 0 ≤ S₂ n ω := by
    intro n ω
    induction n with
    | zero => rw [hS₂]; exact hb
    | succ n ih =>
      rw [hblack]
      rcases hξ n ω with h | h <;> rw [h] <;> linarith [hF n]
  refine
    { step_mem := fun n => stepSize_mem (div_nonneg (hF n) (hTpos n).le)
      adapted := fun n => ?_
      mem := fun n ω => ?_
      draw_measurable := hξm
      draw_mem := hξ
      draw_mean := hmean
      step := fun n ω => ?_ }
  · have he : (fun ω => S₁ n ω / (S₁ n ω + S₂ n ω)) =
        fun ω => S₁ n ω * (r + b + ∑ i ∈ Finset.range n, F i)⁻¹ := funext fun ω => by
      rw [hT n ω, div_eq_mul_inv]
    rw [he]
    exact (hadapted n).mul_const _
  · rw [hT n ω]
    refine ⟨div_nonneg (hS₁0 n ω) (hTpos n).le, (div_le_one (hTpos n)).2 ?_⟩
    rw [← hT n ω]
    linarith [hS₂0 n ω]
  · have h1 := proportion_add (hTpos n) (hF n)
      (S₁ n ω / (r + b + ∑ i ∈ Finset.range n, F i)) (ξ n ω)
    rw [div_mul_cancel₀ _ (hTpos n).ne'] at h1
    rw [hT (n + 1) ω, hT n ω, ← h1, hred, Finset.sum_range_succ, add_assoc (r + b)]



noncomputable def total (T₀ : ℝ) (δ : ℕ → ℝ) (n : ℕ) : ℝ := T₀ * ∏ i ∈ Finset.range n, (1 + δ i)

theorem total_succ (T₀ : ℝ) (δ : ℕ → ℝ) (n : ℕ) :
    total T₀ δ (n + 1) = total T₀ δ n + δ n * total T₀ δ n := by
  rw [total, total, Finset.prod_range_succ]
  ring

variable {δ : ℕ → ℝ} {v ξ : ℕ → Ω → ℝ}



theorem IsUrn.red_succ (h : IsUrn P ℱ (fun n => stepSize (δ n)) v ξ) (hδ : ∀ n, 0 ≤ δ n) (T₀ : ℝ)
    (n : ℕ) (ω : Ω) : v (n + 1) ω * total T₀ δ (n + 1) =
      v n ω * total T₀ δ n + δ n * total T₀ δ n * ξ n ω := by
  have h1 : 1 + δ n ≠ 0 := by linarith [hδ n]
  rw [h.step n ω, total_succ, stepSize]
  field_simp
  ring

 
theorem IsUrn.black_succ (h : IsUrn P ℱ (fun n => stepSize (δ n)) v ξ) (hδ : ∀ n, 0 ≤ δ n)
    (T₀ : ℝ) (n : ℕ) (ω : Ω) : (1 - v (n + 1) ω) * total T₀ δ (n + 1) =
      (1 - v n ω) * total T₀ δ n + δ n * total T₀ δ n * (1 - ξ n ω) := by
  have h1 := h.red_succ hδ T₀ n ω
  have h2 := total_succ T₀ δ n
  linear_combination h2 - h1

end Masses



theorem proposition_one_step {Ω Ω' : Type*} {m₀ : MeasurableSpace Ω} {m₀' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ m₀} {ℱ' : Filtration ℕ m₀'} {δ δ' : ℕ → ℝ} {v ξ : ℕ → Ω → ℝ}
    {v' ξ' : ℕ → Ω' → ℝ} (h : IsUrn P ℱ (fun n => stepSize (δ n)) v ξ)
    (h' : IsUrn P' ℱ' (fun n => stepSize (δ' n)) v' ξ') {n : ℕ}
    (hv : ConvexLE (P'.map (v' n)) (P.map (v n))) (hδ' : 0 ≤ δ' n) (hδ : δ' n ≤ δ n) :
    ConvexLE (P'.map (v' (n + 1))) (P.map (v (n + 1))) :=
  h.convexLE_succ h' hv (stepSize_mono hδ' hδ)




theorem proposition_one {Ω Ω' : Type*} {m₀ : MeasurableSpace Ω} {m₀' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ m₀} {ℱ' : Filtration ℕ m₀'} {δ δ' : ℕ → ℝ} {v ξ : ℕ → Ω → ℝ}
    {v' ξ' : ℕ → Ω' → ℝ} (h : IsUrn P ℱ (fun n => stepSize (δ n)) v ξ)
    (h' : IsUrn P' ℱ' (fun n => stepSize (δ' n)) v' ξ') {v₀ : ℝ} (hs : ∀ ω, v 0 ω = v₀)
    (hs' : ∀ ω, v' 0 ω = v₀) (hδ : ∀ n, 0 ≤ δ' n ∧ δ' n ≤ δ n) (n : ℕ) :
    ConvexLE (P'.map (v' (n + 1))) (P.map (v (n + 1))) :=
  h.convexLE h' (h.convexLE_zero h' hs hs') (fun k => stepSize_mono (hδ k).1 (hδ k).2) (n + 1)

end Urn

end CovarianceLoss.TimeDependentUrn
