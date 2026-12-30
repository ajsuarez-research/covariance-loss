import CovarianceLoss.QuantileVariance
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace CovarianceLoss.HilbertCoupling.QuantileProcess

abbrev Path := C(unitInterval, ℝ)

theorem integrable_path (x : Path) : Integrable x volume :=
  x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

noncomputable def pathMean : StrongDual ℝ Path :=
  LinearMap.mkContinuous
    ({ toFun := fun x : Path ↦ ∫ t, x t
       map_add' := fun x y ↦ integral_add (integrable_path x) (integrable_path y)
       map_smul' := fun a x ↦ integral_smul a x } : Path →ₗ[ℝ] ℝ)
    1 fun x ↦ by
      simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure unitInterval))
        (f := x) (C := ‖x‖) (Eventually.of_forall x.norm_coe_le_norm)

theorem pathMean_apply (x : Path) : pathMean x = ∫ t, x t := rfl

theorem rearranged_mean {q q' : unitInterval → ℝ} {x : Path}
    (hq : Integrable q volume)
    (h : IdentDistrib q' (fun t ↦ q t + x t) volume volume) :
    (∫ t, q' t) - (∫ t, q t) = pathMean x := by
  rw [h.integral_eq, integral_add hq (integrable_path x), add_sub_cancel_left, pathMean_apply]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {S X : ℕ → Ω → Path} {n k : ℕ → ℕ} {r : ℝ}

theorem OrderedTails.rearranged_variance (ht : OrderedTails X S P)
    (hm : ∀ j, Measurable (X j)) (hi : iIndepFun X P)
    {a : ℝ} (h2 : ∀ j : ℕ, 0 < j → MemLp (pathMean ∘ S (j + 1)) 2 P)
    (hz : ∀ j : ℕ, 0 < j → (∫ ω, pathMean (S (j + 1) ω) ∂P) = 0)
    (hs : Tendsto (fun j : ℕ ↦ (j : ℝ) * ∫ ω, pathMean (S (j + 1) ω) ^ 2 ∂P)
      atTop (𝓝 (a ^ 2 / 12)))
    (hn : Tendsto n atTop atTop) (hr : 1 < r)
    (hR : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    {q : ℕ → unitInterval → ℝ} {q' : ℕ → Ω → unitInterval → ℝ}
    (hq : ∀ i, Integrable (q i) volume)
    (hd : ∀ i, ∀ᵐ ω ∂P, IdentDistrib (q' i ω)
      (fun t ↦ q i t + (∑ j ∈ Finset.range (k i), X (n i + j) ω) t) volume volume) :
    Tendsto (fun i ↦ Var[fun ω ↦ √(n i : ℝ) *
      ((∫ t, q' i ω t) - ∫ t, q i t); P])
      atTop (𝓝 ((1 - r⁻¹) * a ^ 2 / 12)) := by
  refine (ht.mean_variance hm hi pathMean h2 hz hs hn hr hR).congr' (Eventually.of_forall ?_)
  intro i
  refine variance_congr ?_
  filter_upwards [ht.block (n i) (k i), hd i] with ω he heq
  change (∑ j ∈ Finset.range (k i), X (n i + j) ω) = S (n i + 1) ω - S (n i + k i + 1) ω at he
  rw [rearranged_mean (hq i) heq, he]

end CovarianceLoss.HilbertCoupling.QuantileProcess
