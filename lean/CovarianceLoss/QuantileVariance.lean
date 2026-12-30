import CovarianceLoss.QuantileBlock
import CovarianceLoss.RegressionHorizon

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace CovarianceLoss.HilbertCoupling.QuantileProcess

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S X : ℕ → Ω → E} {n k : ℕ → ℕ} {r : ℝ}

omit [IsProbabilityMeasure P] in
theorem variance_difference {A B : Ω → ℝ} (ha : MemLp A 2 P) (hb : MemLp B 2 P)
    (hi : IndepFun (A - B) B P) :
    Var[A - B; P] = Var[A; P] - Var[B; P] := by
  have h := hi.variance_add (ha.sub hb) hb
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

omit [IsProbabilityMeasure P] in
theorem OrderedTails.variance_difference (ht : OrderedTails X S P)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (L : StrongDual ℝ E) {j J : ℕ} (hle : j ≤ J)
    (ha : MemLp (L ∘ S (j + 1)) 2 P) (hb : MemLp (L ∘ S (J + 1)) 2 P) :
    Var[fun ω ↦ L (S (j + 1) ω - S (J + 1) ω); P] =
      Var[L ∘ S (j + 1); P] - Var[L ∘ S (J + 1); P] := by
  have hd := (ht.indep hm hi hle).comp L.measurable L.measurable
  simp only [Function.comp_def, Pi.sub_def, map_sub] at hd ⊢
  exact QuantileProcess.variance_difference ha hb hd

omit [IsProbabilityMeasure P] in
theorem OrderedTails.mean_variance (ht : OrderedTails X S P)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    (L : StrongDual ℝ E) {a : ℝ}
    (h2 : ∀ j : ℕ, 0 < j → MemLp (L ∘ S (j + 1)) 2 P)
    (hz : ∀ j : ℕ, 0 < j → (∫ ω, L (S (j + 1) ω) ∂P) = 0)
    (hs : Tendsto (fun j : ℕ ↦ (j : ℝ) * ∫ ω, L (S (j + 1) ω) ^ 2 ∂P)
      atTop (𝓝 (a ^ 2 / 12)))
    (hn : Tendsto n atTop atTop) (hr : 1 < r)
    (hR : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r)) :
    Tendsto (fun i ↦ Var[fun ω ↦ √(n i : ℝ) *
      L (S (n i + 1) ω - S (n i + k i + 1) ω); P])
      atTop (𝓝 ((1 - r⁻¹) * a ^ 2 / 12)) := by
  have hv : Tendsto (fun j : ℕ ↦ (j : ℝ) • Var[L ∘ S (j + 1); P]) atTop (𝓝 (a ^ 2 / 12)) := by
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    rw [variance_of_integral_eq_zero (h2 j hj).aemeasurable (hz j hj)]
    rfl
  rw [mul_div_assoc]
  refine (FixedDesign.scaled_difference hv hn (zero_lt_one.trans hr) hR).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hj
  have hle := Nat.le_add_right (n i) (k i)
  rw [variance_const_mul, Real.sq_sqrt (by positivity),
    ht.variance_difference hm hi L hle (h2 _ hj) (h2 _ (hj.trans_le hle))]
  rfl

end CovarianceLoss.HilbertCoupling.QuantileProcess
