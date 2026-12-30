import CovarianceLoss.TransportRegion.MeanSplit
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual






















open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]



def weakLimitPairs (Γ₀ : Set (H × H)) (B₀ : ℝ) : Set (H × H) :=
  {z | ∃ s : ℕ → H × H, (∀ k, s k ∈ Γ₀) ∧ (∀ k, ‖(s k).2‖ ≤ B₀) ∧
    Tendsto (fun k ↦ (s k).1) atTop (𝓝 z.1) ∧
    ∀ h, Tendsto (fun k ↦ ⟪h, (s k).2⟫) atTop (𝓝 ⟪h, z.2⟫)}

variable {Γ₀ : Set (H × H)} {B₀ : ℝ}

 
theorem mem_weakLimitPairs_of_mem {z : H × H} (hz : z ∈ Γ₀) (hB : ‖z.2‖ ≤ B₀) :
    z ∈ weakLimitPairs Γ₀ B₀ :=
  ⟨fun _ ↦ z, fun _ ↦ hz, fun _ ↦ hB, tendsto_const_nhds, fun _ ↦ tendsto_const_nhds⟩



theorem monotonePairs_weakLimitPairs (hΓ₀ : MonotonePairs Γ₀) (B₀ : ℝ) :
    MonotonePairs (weakLimitPairs Γ₀ B₀) := by
  rintro z ⟨s, hs, hB, hv, hu⟩ z' ⟨s', hs', hB', hv', hu'⟩
  exact hΓ₀.of_tendsto (Eventually.of_forall hs) (Eventually.of_forall hs') hv hv' hu hu'
    (Eventually.of_forall hB) (Eventually.of_forall hB')

 
theorem norm_le_of_weak_tendsto {u : ℕ → H} {b : H} (hu : ∀ k, ‖u k‖ ≤ B₀)
    (hb : ∀ h, Tendsto (fun k ↦ ⟪h, u k⟫) atTop (𝓝 ⟪h, b⟫)) : ‖b‖ ≤ B₀ := by
  have hB₀ : 0 ≤ B₀ := (norm_nonneg _).trans (hu 0)
  have h1 : ⟪b, b⟫ ≤ ‖b‖ * B₀ :=
    le_of_tendsto (hb b) (Eventually.of_forall fun k ↦
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hu k) (norm_nonneg _)))
  rw [real_inner_self_eq_norm_sq, sq] at h1
  by_contra hlt
  have hpos : 0 < ‖b‖ := hB₀.trans_lt (not_le.1 hlt)
  have := mul_lt_mul_of_pos_left (not_le.1 hlt) hpos
  linarith

 
theorem norm_le_of_mem_weakLimitPairs {z : H × H} (hz : z ∈ weakLimitPairs Γ₀ B₀) :
    ‖z.2‖ ≤ B₀ := by
  obtain ⟨s, -, hB, -, hu⟩ := hz
  exact norm_le_of_weak_tendsto hB hu

section Compact

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace H]



theorem exists_weak_subseq {u : ℕ → H} (hu : ∀ k, ‖u k‖ ≤ B₀) :
    ∃ b : H, ‖b‖ ≤ B₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ h, Tendsto (fun k ↦ ⟪h, u (φ k)⟫) atTop (𝓝 ⟪h, b⟫) := by
  let f : ℕ → WeakDual ℝ H := fun k ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u k))
  have hf : ∀ k, f k ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) B₀ := by
    intro k
    change InnerProductSpace.toDual ℝ H (u k) ∈ Metric.closedBall (0 : StrongDual ℝ H) B₀
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact hu k
  obtain ⟨a, -, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ H (0 : StrongDual ℝ H) B₀ hf
  have hconv : ∀ h, Tendsto (fun k ↦ ⟪h, u (φ k)⟫) atTop
      (𝓝 ⟪h, (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual a)⟫) := by
    intro h
    have h1 := WeakDual.tendsto_iff_forall_eval_tendsto.1 hlim h
    have e : a h = ⟪h, (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual a)⟫ := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      rfl
    rw [e] at h1
    refine h1.congr fun k ↦ ?_
    change ⟪u (φ k), h⟫ = ⟪h, u (φ k)⟫
    exact real_inner_comm _ _
  exact ⟨_, norm_le_of_weak_tendsto (fun k ↦ hu (φ k)) hconv, φ, hφ, hconv⟩




theorem exists_common_weakLimit {S : Set H} {w : ℕ → ℝ} {c u : ℕ → H} {w' : ℝ} {c' : H}
    (hw : Tendsto w atTop (𝓝 w')) (hc : Tendsto c atTop (𝓝 c')) (hu : ∀ k, ‖u k‖ ≤ B₀)
    (hmem : ∀ k, ∀ y ∈ S, (w k • c k + (1 - w k) • y, u k) ∈ Γ₀) :
    ∃ b, ‖b‖ ≤ B₀ ∧ ∀ y ∈ S, (w' • c' + (1 - w') • y, b) ∈ weakLimitPairs Γ₀ B₀ := by
  obtain ⟨b, hb, φ, hφ, hlim⟩ := exists_weak_subseq hu
  have hw' := hw.comp hφ.tendsto_atTop
  have hc' := hc.comp hφ.tendsto_atTop
  refine ⟨b, hb, fun y hy ↦ ⟨fun k ↦ (w (φ k) • c (φ k) + (1 - w (φ k)) • y, u (φ k)),
    fun k ↦ hmem _ y hy, fun k ↦ hu _, ?_, hlim⟩⟩
  exact (hw'.smul hc').add ((tendsto_const_nhds.sub hw').smul tendsto_const_nhds)







theorem MonotonePairs.exists_inner_eq_of_realizations [MeasurableSpace H] [BorelSpace H]
    (hΓ₀ : MonotonePairs Γ₀) {C S : Set H} (hC : Convex ℝ C) (hCc : IsClosed C) (hSC : S ⊆ C)
    {y₀ y₁ : H} (hy₀ : y₀ ∈ S) (hy₁ : y₁ ∈ S)
    (hreal : ∀ w : ℝ, 0 < w → w < 1 → ∀ c ∈ C, ∃ (ws : ℕ → ℝ) (cs us : ℕ → H),
      Tendsto ws atTop (𝓝 w) ∧ Tendsto cs atTop (𝓝 c) ∧ (∀ k, ‖us k‖ ≤ B₀) ∧
      ∀ k, ∀ y ∈ S, (ws k • cs k + (1 - ws k) • y, us k) ∈ Γ₀) :
    ∃ p : ℝ, ∀ (μ : Measure H) [IsProbabilityMeasure μ], Integrable id μ →
      (∀ᵐ y ∂μ, y ∈ C) → y₀ ∈ μ.support → y₁ ∈ μ.support → ∀ U, (∫ y, y ∂μ, U) ∈ Γ₀ →
      ‖U‖ ≤ B₀ → ⟪y₁ - y₀, U⟫ = p := by
  have hG : ∀ w : ℝ, 0 < w → w < 1 → ∀ c ∈ C, ∃ u, ‖u‖ ≤ B₀ ∧
      (w • c + (1 - w) • y₀, u) ∈ weakLimitPairs Γ₀ B₀ ∧
      (w • c + (1 - w) • y₁, u) ∈ weakLimitPairs Γ₀ B₀ := by
    intro w hw0 hw1 c hc
    obtain ⟨ws, cs, us, hws, hcs, hus, hmem⟩ := hreal w hw0 hw1 c hc
    obtain ⟨b, hb, hall⟩ := exists_common_weakLimit hws hcs hus hmem
    exact ⟨b, hb, hall y₀ hy₀, hall y₁ hy₁⟩
  obtain ⟨p, hp⟩ :=
    (monotonePairs_weakLimitPairs hΓ₀ B₀).exists_inner_eq_of_mean hC hCc (hSC hy₀) hG
  exact ⟨p, fun μ _ hint hμC hs₀ hs₁ U hV hU ↦
    hp μ hint hμC hs₀ hs₁ U (mem_weakLimitPairs_of_mem hV hU) hU⟩

end Compact

end CovarianceLoss.TransportRegion
