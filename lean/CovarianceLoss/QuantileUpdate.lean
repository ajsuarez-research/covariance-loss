import CovarianceLoss.QuantileProcessLimit

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace CovarianceLoss.HilbertCoupling.QuantileProcess

open scoped BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {S : ℕ → Ω → Path}
variable {a : ℝ} {H : ℕ → Interior → Path} {V : ℕ → Ω → Interior}

noncomputable def identityPath : Path := ⟨Subtype.val, continuous_subtypeVal⟩

noncomputable def update (a : ℝ) (H : ℕ → Interior → Path) (j : ℕ) (v : Interior) : Path :=
  (a / ((j : ℝ) + 2)) • (identityPath - H (j + 1) v)

theorem update_apply (j : ℕ) (v t : Interior) :
    update a H j v (includeTime t) =
      a / (((j + 1 : ℕ) : ℝ) + 1) * (t.val - H (j + 1) v (includeTime t)) := by
  change a / ((j : ℝ) + 2) * (t.val - H (j + 1) v (includeTime t)) = _
  rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]

theorem kernel_measurable (hH : ∀ j : ℕ, 0 < j → ∀ t, Measurable (fun v ↦ H j v t)) :
    ∀ j : ℕ, 0 < j → Measurable (H j) :=
  fun j hj ↦ ContinuousMap.measurable_iff_eval.mpr (hH j hj)

theorem update_measurable (a : ℝ) (hH : ∀ j : ℕ, 0 < j → Measurable (H j)) (j : ℕ) :
    Measurable (update a H j) := by
  unfold update
  exact ((measurable_const (a := identityPath)).sub (hH _ (Nat.succ_pos j))).const_smul
    (a / ((j : ℝ) + 2))

variable [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  [IsProbabilityMeasure Q] {U : Ω' → Path} {n k : ℕ → ℕ} {r : ℝ}

theorem raw_update_limit
    (hH : ∀ j : ℕ, 0 < j → ∀ t : unitInterval, Measurable (fun v ↦ H j v t))
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P)
    (ht : OrderedTails (fun j ↦ update a H j ∘ V j) S P)
    (hg : IsGaussianProcess (fun (t : unitInterval) ω ↦ U ω t) Q)
    (hz : ∀ t, (∫ ω, U ω t ∂Q) = 0)
    (h : ∀ f : BoundedPaths →ᵇ ℝ, Tendsto
      (fun j : ℕ ↦ ∫ ω, f (restrictPath (√(j : ℝ) • S j ω)) ∂P)
      atTop (𝓝 (∫ ω, f (restrictPath (U ω)) ∂Q)))
    (hn : Tendsto n atTop atTop) (hr : 1 < r)
    (hR : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r)) :
    ∀ f : BoundedPaths →ᵇ ℝ, Tendsto
      (fun i ↦ ∫ ω, f (restrictPath (√(n i : ℝ) • ∑ j ∈ Finset.range (k i),
        update a H (n i + j) (V (n i + j) ω))) ∂P)
      atTop (𝓝 (∫ ω, f (restrictPath (√(1 - r⁻¹) • U ω)) ∂Q)) :=
  ht.supremum_limit (fun j ↦ (update_measurable a (kernel_measurable hH) j).comp (hm j))
    (hi.comp (update a H) (update_measurable a (kernel_measurable hH))) hg hz h hn hr hR

omit [IsProbabilityMeasure P] in
theorem rearranged_update_variance
    (hH : ∀ j : ℕ, 0 < j → ∀ t, Measurable (fun v ↦ H j v t))
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P)
    (ht : OrderedTails (fun j ↦ update a H j ∘ V j) S P)
    (h2 : ∀ j : ℕ, 0 < j → MemLp (pathMean ∘ S (j + 1)) 2 P)
    (hz : ∀ j : ℕ, 0 < j → (∫ ω, pathMean (S (j + 1) ω) ∂P) = 0)
    (hs : Tendsto (fun j : ℕ ↦ (j : ℝ) * ∫ ω, pathMean (S (j + 1) ω) ^ 2 ∂P)
      atTop (𝓝 (a ^ 2 / 12)))
    (hn : Tendsto n atTop atTop) (hr : 1 < r)
    (hR : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    {q : ℕ → unitInterval → ℝ} {q' : ℕ → Ω → unitInterval → ℝ}
    (hq : ∀ i, Integrable (q i) volume)
    (hd : ∀ i, ∀ᵐ ω ∂P, IdentDistrib (q' i ω)
      (fun t ↦ q i t + (∑ j ∈ Finset.range (k i), update a H (n i + j) (V (n i + j) ω)) t) volume volume) :
    Tendsto (fun i ↦ Var[fun ω ↦ √(n i : ℝ) *
      ((∫ t, q' i ω t) - ∫ t, q i t); P])
      atTop (𝓝 ((1 - r⁻¹) * a ^ 2 / 12)) :=
  ht.rearranged_variance (fun j ↦ (update_measurable a (kernel_measurable hH) j).comp (hm j))
    (hi.comp (update a H) (update_measurable a (kernel_measurable hH))) h2 hz hs hn hr hR hq hd

end CovarianceLoss.HilbertCoupling.QuantileProcess
