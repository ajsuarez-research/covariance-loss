import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic


















open Filter Topology
open scoped RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
def MonotonePairs (Γ : Set (H × H)) : Prop :=
  ∀ z ∈ Γ, ∀ z' ∈ Γ, 0 ≤ ⟪z.1 - z'.1, z.2 - z'.2⟫




theorem inner_nonneg_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {v v' u u' : ι → H}
    {a a' b b' : H} {B : ℝ} (hmono : ∀ᶠ i in l, 0 ≤ ⟪v i - v' i, u i - u' i⟫)
    (hv : Tendsto v l (𝓝 a)) (hv' : Tendsto v' l (𝓝 a'))
    (hu : ∀ h, Tendsto (fun i ↦ ⟪h, u i⟫) l (𝓝 ⟪h, b⟫))
    (hu' : ∀ h, Tendsto (fun i ↦ ⟪h, u' i⟫) l (𝓝 ⟪h, b'⟫))
    (hB : ∀ᶠ i in l, ‖u i‖ ≤ B) (hB' : ∀ᶠ i in l, ‖u' i‖ ≤ B) :
    0 ≤ ⟪a - a', b - b'⟫ := by
  have h₁ : Tendsto (fun i ↦ ⟪a - a', u i - u' i⟫) l (𝓝 ⟪a - a', b - b'⟫) := by
    simp only [inner_sub_right]
    exact (hu _).sub (hu' _)
  have h₂ : Tendsto (fun i ↦ ‖(v i - v' i) - (a - a')‖ * (2 * B)) l (𝓝 0) := by
    have h := ((hv.sub hv').sub_const (a - a')).norm.mul_const (2 * B)
    rwa [sub_self, norm_zero, zero_mul] at h
  have h₃ : Tendsto (fun i ↦ ⟪(v i - v' i) - (a - a'), u i - u' i⟫) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h₂
    filter_upwards [hB, hB'] with i hi hi'
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith)
  have h₄ : Tendsto (fun i ↦ ⟪v i - v' i, u i - u' i⟫) l (𝓝 ⟪a - a', b - b'⟫) := by
    have h := h₁.add h₃
    rw [add_zero] at h
    refine h.congr fun i ↦ ?_
    rw [← inner_add_left]
    congr 1
    abel
  exact ge_of_tendsto h₄ hmono

namespace MonotonePairs

variable {Γ : Set (H × H)} {w : ℝ} {y₀ y₁ : H}



theorem of_tendsto (hΓ : MonotonePairs Γ) {ι : Type*} {l : Filter ι} [l.NeBot]
    {z z' : ι → H × H} {a a' b b' : H} {B : ℝ} (hz : ∀ᶠ i in l, z i ∈ Γ)
    (hz' : ∀ᶠ i in l, z' i ∈ Γ) (hv : Tendsto (fun i ↦ (z i).1) l (𝓝 a))
    (hv' : Tendsto (fun i ↦ (z' i).1) l (𝓝 a'))
    (hu : ∀ h, Tendsto (fun i ↦ ⟪h, (z i).2⟫) l (𝓝 ⟪h, b⟫))
    (hu' : ∀ h, Tendsto (fun i ↦ ⟪h, (z' i).2⟫) l (𝓝 ⟪h, b'⟫))
    (hB : ∀ᶠ i in l, ‖(z i).2‖ ≤ B) (hB' : ∀ᶠ i in l, ‖(z' i).2‖ ≤ B) :
    0 ≤ ⟪a - a', b - b'⟫ := by
  refine inner_nonneg_of_tendsto ?_ hv hv' hu hu' hB hB'
  filter_upwards [hz, hz'] with i hi hi'
  exact hΓ _ hi _ hi'



theorem endpoint_comparison (hΓ : MonotonePairs Γ) (hw : w ≤ 1) {c c' u u' : H}
    (h : (w • c + (1 - w) • y₀, u) ∈ Γ ∧ (w • c + (1 - w) • y₁, u) ∈ Γ)
    (h' : (w • c' + (1 - w) • y₀, u') ∈ Γ ∧ (w • c' + (1 - w) • y₁, u') ∈ Γ) :
    (1 - w) * |⟪y₁ - y₀, u - u'⟫| ≤ w * ⟪c - c', u - u'⟫ := by
  have e₁ : (w • c + (1 - w) • y₁) - (w • c' + (1 - w) • y₀) =
      w • (c - c') + (1 - w) • (y₁ - y₀) := by
    simp only [smul_sub]
    abel
  have e₂ : (w • c + (1 - w) • y₀) - (w • c' + (1 - w) • y₁) =
      w • (c - c') - (1 - w) • (y₁ - y₀) := by
    simp only [smul_sub]
    abel
  have i₁ : 0 ≤ ⟪(w • c + (1 - w) • y₁) - (w • c' + (1 - w) • y₀), u - u'⟫ := hΓ _ h.2 _ h'.1
  have i₂ : 0 ≤ ⟪(w • c + (1 - w) • y₀) - (w • c' + (1 - w) • y₁), u - u'⟫ := hΓ _ h.1 _ h'.2
  rw [e₁, inner_add_left, real_inner_smul_left, real_inner_smul_left] at i₁
  rw [e₂, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at i₂
  rw [← abs_of_nonneg (sub_nonneg.2 hw), ← abs_mul]
  exact abs_le.2 ⟨by linarith, by linarith⟩



theorem telescope (hΓ : MonotonePairs Γ) (hw : w ≤ 1) {e : H} (p g : ℕ → H) (k : ℕ)
    (hstep : ∀ j < k, p (j + 1) - p j = e)
    (hmem : ∀ j ≤ k,
      (w • p j + (1 - w) • y₀, g j) ∈ Γ ∧ (w • p j + (1 - w) • y₁, g j) ∈ Γ) :
    (1 - w) * |⟪y₁ - y₀, g k - g 0⟫| ≤ w * ⟪e, g k - g 0⟫ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun j hj ↦ hstep j (hj.trans k.lt_succ_self))
      (fun j hj ↦ hmem j (hj.trans k.le_succ))
    have hs := endpoint_comparison hΓ hw (hmem (k + 1) le_rfl) (hmem k k.le_succ)
    rw [hstep k k.lt_succ_self] at hs
    have e₁ : g (k + 1) - g 0 = (g (k + 1) - g k) + (g k - g 0) := by abel
    have h1w : 0 ≤ 1 - w := sub_nonneg.2 hw
    rw [e₁, inner_add_right, inner_add_right]
    have ha := mul_le_mul_of_nonneg_left
      (abs_add_le ⟪y₁ - y₀, g (k + 1) - g k⟫ ⟪y₁ - y₀, g k - g 0⟫) h1w
    linarith





theorem inner_eq_of_convex (hΓ : MonotonePairs Γ) (hw : w < 1) {C : Set H} (hC : Convex ℝ C)
    (hG : ∀ c ∈ C, ∃ u, (w • c + (1 - w) • y₀, u) ∈ Γ ∧ (w • c + (1 - w) • y₁, u) ∈ Γ)
    {c c' u u' : H} (hc : c ∈ C) (hc' : c' ∈ C)
    (h : (w • c + (1 - w) • y₀, u) ∈ Γ ∧ (w • c + (1 - w) • y₁, u) ∈ Γ)
    (h' : (w • c' + (1 - w) • y₀, u') ∈ Γ ∧ (w • c' + (1 - w) • y₁, u') ∈ Γ) :
    ⟪y₁ - y₀, u⟫ = ⟪y₁ - y₀, u'⟫ := by
  classical
  set t : ℝ := (1 - w) * |⟪y₁ - y₀, u - u'⟫| with ht
  have key (k : ℕ) : t * (k + 1) ≤ w * ⟪c - c', u - u'⟫ := by
    have hk : (0 : ℝ) < k + 1 := by positivity
    let p : ℕ → H := fun j ↦ c' + ((j : ℝ) / (k + 1)) • (c - c')
    have hp : ∀ j ≤ k + 1, p j ∈ C := by
      intro j hj
      have h1 : (0 : ℝ) ≤ (j : ℝ) / (k + 1) := by positivity
      have h2 : (j : ℝ) / (k + 1) ≤ 1 := by
        rw [div_le_one hk]
        exact_mod_cast hj
      have e : p j = (1 - (j : ℝ) / (k + 1)) • c' + ((j : ℝ) / (k + 1)) • c := by
        simp only [p, smul_sub, sub_smul, one_smul]
        abel
      rw [e]
      exact hC hc' hc (sub_nonneg.2 h2) h1 (by ring)
    have p0 : p 0 = c' := by simp [p]
    have pk : p (k + 1) = c := by
      simp only [p, Nat.cast_add, Nat.cast_one]
      rw [div_self hk.ne', one_smul]
      abel
    let g : ℕ → H := fun j ↦ if j = 0 then u' else if j = k + 1 then u else
      if hj : j ≤ k + 1 then (hG (p j) (hp j hj)).choose else 0
    have g0 : g 0 = u' := by simp [g]
    have gk : g (k + 1) = u := by simp [g]
    have hmem : ∀ j ≤ k + 1,
        (w • p j + (1 - w) • y₀, g j) ∈ Γ ∧ (w • p j + (1 - w) • y₁, g j) ∈ Γ := by
      intro j hj
      by_cases h0 : j = 0
      · rw [h0, p0, g0]
        exact h'
      · by_cases hk1 : j = k + 1
        · rw [hk1, pk, gk]
          exact h
        · have e : g j = (hG (p j) (hp j hj)).choose := by simp [g, h0, hk1, hj]
          rw [e]
          exact (hG (p j) (hp j hj)).choose_spec
    have hstep : ∀ j < k + 1, p (j + 1) - p j = ((1 : ℝ) / (k + 1)) • (c - c') := by
      intro j _
      simp only [p, Nat.cast_add, Nat.cast_one]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      ring
    have hs := telescope hΓ hw.le p g (k + 1) hstep hmem
    rw [g0, gk, real_inner_smul_left] at hs
    calc t * (k + 1) ≤ w * (1 / (k + 1) * ⟪c - c', u - u'⟫) * (k + 1) :=
          mul_le_mul_of_nonneg_right hs hk.le
      _ = w * ⟪c - c', u - u'⟫ := by
          field_simp
  have h1w : 0 < 1 - w := sub_pos.2 hw
  have habs : |⟪y₁ - y₀, u - u'⟫| = 0 := by
    by_contra hne
    have hpos : 0 < t := mul_pos h1w ((abs_nonneg _).lt_of_ne' hne)
    obtain ⟨k, hk⟩ := exists_nat_gt (w * ⟪c - c', u - u'⟫ / t)
    rw [div_lt_iff₀ hpos] at hk
    have := key k
    linarith
  rw [abs_eq_zero, inner_sub_right, sub_eq_zero] at habs
  exact habs



theorem inner_eq_of_weights (hΓ : MonotonePairs Γ) {w' : ℝ} (hw : w < 1) (hw' : w' < 1)
    {u u' : H} (h₀ : (y₀, u) ∈ Γ) (h₁ : (w • y₀ + (1 - w) • y₁, u) ∈ Γ) (h₀' : (y₀, u') ∈ Γ)
    (h₁' : (w' • y₀ + (1 - w') • y₁, u') ∈ Γ) : ⟪y₁ - y₀, u⟫ = ⟪y₁ - y₀, u'⟫ := by
  have e₁ : (w • y₀ + (1 - w) • y₁) - y₀ = (1 - w) • (y₁ - y₀) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have e₂ : y₀ - (w' • y₀ + (1 - w') • y₁) = -((1 - w') • (y₁ - y₀)) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have i₁ : 0 ≤ ⟪(w • y₀ + (1 - w) • y₁) - y₀, u - u'⟫ := hΓ _ h₁ _ h₀'
  have i₂ : 0 ≤ ⟪y₀ - (w' • y₀ + (1 - w') • y₁), u - u'⟫ := hΓ _ h₀ _ h₁'
  rw [e₁, real_inner_smul_left] at i₁
  rw [e₂, inner_neg_left, real_inner_smul_left] at i₂
  have j₁ : 0 ≤ ⟪y₁ - y₀, u - u'⟫ := nonneg_of_mul_nonneg_right i₁ (sub_pos.2 hw)
  have j₂ : ⟪y₁ - y₀, u - u'⟫ ≤ 0 := by
    by_contra hpos
    have := mul_pos (sub_pos.2 hw') (not_le.1 hpos)
    linarith
  have j := le_antisymm j₂ j₁
  rwa [inner_sub_right, sub_eq_zero] at j




theorem inner_le_of_split (hΓ : MonotonePairs Γ) {ε δ B₀ : ℝ} (hε : 0 < ε) {c z U u' : H}
    (hV : ((1 - ε) • c + ε • z, U) ∈ Γ) (h' : ((1 - ε) • c + ε • y₁, u') ∈ Γ)
    (hz : ‖z - y₀‖ ≤ δ) (hU : ‖U‖ ≤ B₀) (hu' : ‖u'‖ ≤ B₀) :
    ⟪y₁ - y₀, U⟫ ≤ ⟪y₁ - y₀, u'⟫ + 2 * B₀ * δ := by
  have e : ((1 - ε) • c + ε • z) - ((1 - ε) • c + ε • y₁) = ε • ((z - y₀) - (y₁ - y₀)) := by
    simp only [smul_sub]
    abel
  have i : 0 ≤ ⟪((1 - ε) • c + ε • z) - ((1 - ε) • c + ε • y₁), U - u'⟫ := hΓ _ hV _ h'
  rw [e, real_inner_smul_left, inner_sub_left] at i
  have j : 0 ≤ ⟪z - y₀, U - u'⟫ - ⟪y₁ - y₀, U - u'⟫ := nonneg_of_mul_nonneg_right i hε
  have hb : ⟪z - y₀, U - u'⟫ ≤ 2 * B₀ * δ := by
    refine (real_inner_le_norm _ _).trans ?_
    have h2 : ‖U - u'‖ ≤ 2 * B₀ := (norm_sub_le _ _).trans (by linarith)
    rw [mul_comm (2 * B₀)]
    exact mul_le_mul hz h2 (norm_nonneg _) ((norm_nonneg _).trans hz)
  have hd : ⟪y₁ - y₀, U - u'⟫ = ⟪y₁ - y₀, U⟫ - ⟪y₁ - y₀, u'⟫ := inner_sub_right _ _ _
  linarith

end MonotonePairs

end CovarianceLoss.TransportRegion
