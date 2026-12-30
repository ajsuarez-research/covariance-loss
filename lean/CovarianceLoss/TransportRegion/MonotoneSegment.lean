import CovarianceLoss.TransportRegion.MonotonePairs
import Mathlib.Analysis.SpecificLimits.Basic























open Filter Topology
open scoped RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

namespace MonotonePairs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Γ : Set (H × H)}
  {T : Set ℝ} {b e d : H} {ℓ : ℝ → ℝ} {u : ℝ → H}



theorem inner_eq_of_opposite (hΓ : MonotonePairs Γ) {v₀ v₁ d u u' : H} {r : ℝ} (hr : 0 < r)
    (hv : v₁ - v₀ = r • d) (h0 : (v₀, u) ∈ Γ) (h1 : (v₁, u) ∈ Γ) (h0' : (v₀, u') ∈ Γ)
    (h1' : (v₁, u') ∈ Γ) : ⟪d, u⟫ = ⟪d, u'⟫ := by
  have m1 : 0 ≤ ⟪v₀ - v₁, u - u'⟫ := hΓ _ h0 _ h1'
  have m2 : 0 ≤ ⟪v₁ - v₀, u - u'⟫ := hΓ _ h1 _ h0'
  have e : v₀ - v₁ = -(r • d) := by
    rw [← hv]
    abel
  rw [e, inner_neg_left] at m1
  rw [hv] at m2
  have h : ⟪r • d, u - u'⟫ = 0 := le_antisymm (by linarith) m2
  rw [real_inner_smul_left, inner_sub_right] at h
  have h' := (mul_eq_zero.1 h).resolve_left hr.ne'
  linarith



theorem segment_step (hΓ : MonotonePairs Γ) (hanti : ∀ s ∈ T, ∀ t ∈ T, s ≤ t → ℓ t ≤ ℓ s)
    (h₀ : ∀ t ∈ T, (b + t • e, u t) ∈ Γ) (h₁ : ∀ t ∈ T, (b + t • e + ℓ t • d, u t) ∈ Γ)
    {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) (hst : s < t) :
    0 ≤ ⟪e, u t⟫ - ⟪e, u s⟫ ∧
      ℓ t * |⟪d, u t⟫ - ⟪d, u s⟫| ≤ (t - s) * (⟪e, u t⟫ - ⟪e, u s⟫) := by
  have h1 := hΓ _ (h₀ t ht) _ (h₀ s hs)
  have h2 := hΓ _ (h₁ t ht) _ (h₀ s hs)
  have h3 := hΓ _ (h₀ t ht) _ (h₁ s hs)
  have e1 : b + t • e - (b + s • e) = (t - s) • e := by
    rw [sub_smul]
    abel
  have e2 : b + t • e + ℓ t • d - (b + s • e) = (t - s) • e + ℓ t • d := by
    rw [sub_smul]
    abel
  have e3 : b + t • e - (b + s • e + ℓ s • d) = (t - s) • e - ℓ s • d := by
    rw [sub_smul]
    abel
  simp only [e1, real_inner_smul_left, inner_sub_right] at h1
  simp only [e2, inner_add_left, real_inner_smul_left, inner_sub_right] at h2
  simp only [e3, inner_sub_left, real_inner_smul_left, inner_sub_right] at h3
  have hpos : 0 < t - s := sub_pos.2 hst
  have hG : 0 ≤ ⟪e, u t⟫ - ⟪e, u s⟫ :=
    nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (t - s) * (⟪e, u t⟫ - ⟪e, u s⟫)) hpos
  refine ⟨hG, ?_⟩
  have hℓ' := hanti s hs t ht hst.le
  rcases abs_cases (⟪d, u t⟫ - ⟪d, u s⟫) with ⟨habs, hD⟩ | ⟨habs, hD⟩
  · rw [habs]
    nlinarith [mul_nonneg (sub_nonneg.2 hℓ') hD]
  · rw [habs]
    nlinarith




theorem inner_eq_of_segment (hΓ : MonotonePairs Γ) (hℓ : ∀ t ∈ T, 0 < ℓ t)
    (hanti : ∀ s ∈ T, ∀ t ∈ T, s ≤ t → ℓ t ≤ ℓ s)
    (h₀ : ∀ t ∈ T, (b + t • e, u t) ∈ Γ) (h₁ : ∀ t ∈ T, (b + t • e + ℓ t • d, u t) ∈ Γ)
    (hdense : ∀ s ∈ T, ∀ t ∈ T, ∀ x y : ℝ, s ≤ x → x < y → y ≤ t → ∃ τ ∈ T, x < τ ∧ τ < y)
    {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) : ⟪d, u s⟫ = ⟪d, u t⟫ := by
  have key : ∀ k : ℕ, ∀ s ∈ T, ∀ t ∈ T, s < t → ℓ t * |⟪d, u t⟫ - ⟪d, u s⟫| ≤
      (2 / 3 : ℝ) ^ k * ((t - s) * (⟪e, u t⟫ - ⟪e, u s⟫)) := by
    intro k
    induction k with
    | zero =>
      intro s hs t ht hst
      simpa using (segment_step hΓ hanti h₀ h₁ hs ht hst).2
    | succ k ih =>
      intro s hs t ht hst
      obtain ⟨τ, hτ, hτ1, hτ2⟩ := hdense s hs t ht (s + (t - s) / 3) (t - (t - s) / 3)
        (by linarith) (by linarith) (by linarith)
      have hsτ : s < τ := by linarith
      have hτt : τ < t := by linarith
      have i1 := ih τ hτ t ht hτt
      have i2 := ih s hs τ hτ hsτ
      have g1 := (segment_step hΓ hanti h₀ h₁ hτ ht hτt).1
      have g2 := (segment_step hΓ hanti h₀ h₁ hs hτ hsτ).1
      have hℓτ := hanti τ hτ t ht hτt.le
      have habs : |⟪d, u t⟫ - ⟪d, u s⟫| ≤
          |⟪d, u t⟫ - ⟪d, u τ⟫| + |⟪d, u τ⟫ - ⟪d, u s⟫| := abs_sub_le _ _ _
      have hp : 0 ≤ (2 / 3 : ℝ) ^ k := by positivity
      have a1 : (t - τ) * (⟪e, u t⟫ - ⟪e, u τ⟫) ≤ 2 / 3 * (t - s) * (⟪e, u t⟫ - ⟪e, u τ⟫) :=
        mul_le_mul_of_nonneg_right (by linarith) g1
      have a2 : (τ - s) * (⟪e, u τ⟫ - ⟪e, u s⟫) ≤ 2 / 3 * (t - s) * (⟪e, u τ⟫ - ⟪e, u s⟫) :=
        mul_le_mul_of_nonneg_right (by linarith) g2
      have m0 := mul_le_mul_of_nonneg_left habs (hℓ t ht).le
      have m1 := mul_le_mul_of_nonneg_right hℓτ (abs_nonneg (⟪d, u τ⟫ - ⟪d, u s⟫))
      have m2 := mul_le_mul_of_nonneg_left a1 hp
      have m3 := mul_le_mul_of_nonneg_left a2 hp
      rw [pow_succ]
      nlinarith
  have main : ∀ s ∈ T, ∀ t ∈ T, s < t → ⟪d, u s⟫ = ⟪d, u t⟫ := by
    intro s hs t ht hst
    have hlim : Tendsto (fun k : ℕ ↦ (2 / 3 : ℝ) ^ k * ((t - s) * (⟪e, u t⟫ - ⟪e, u s⟫)))
        atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (2 / 3 : ℝ) < 1)).mul_const ((t - s) * (⟪e, u t⟫ - ⟪e, u s⟫))
      rwa [zero_mul] at h
    have hle : ℓ t * |⟪d, u t⟫ - ⟪d, u s⟫| ≤ 0 :=
      ge_of_tendsto' hlim fun k ↦ key k s hs t ht hst
    have h0 : |⟪d, u t⟫ - ⟪d, u s⟫| = 0 := by
      have h1 := abs_nonneg (⟪d, u t⟫ - ⟪d, u s⟫)
      have h2 := mul_nonneg (hℓ t ht).le h1
      have h3 : ℓ t * |⟪d, u t⟫ - ⟪d, u s⟫| = 0 := le_antisymm hle h2
      exact (mul_eq_zero.1 h3).resolve_left (hℓ t ht).ne'
    linarith [abs_eq_zero.1 h0]
  rcases lt_trichotomy s t with hst | hst | hst
  · exact main s hs t ht hst
  · rw [hst]
  · exact (main t ht s hs hst).symm

end MonotonePairs

end CovarianceLoss.TransportRegion
