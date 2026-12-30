import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Geometry.Convex.Cone.Basic
import Mathlib.MeasureTheory.Measure.Support

















namespace CovarianceLoss.GaussianInterval

open MeasureTheory Set
open scoped RealInnerProductSpace

section Cone

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]



def QuasiInterior (C : Set H) (m : H) : Prop :=
  ∀ f : StrongDual ℝ H, (∀ c ∈ C, f (c - m) ≤ 0) → ∀ c ∈ C, f (c - m) = 0



theorem QuasiInterior.mem_closure {C : Set H} {m : H} (h : QuasiInterior C m) (hC : Convex ℝ C)
    (hm : m ∈ C) {v : H} (hv : v ∈ vectorSpan ℝ C) :
    v ∈ closure {w | ∃ t : ℝ, 0 < t ∧ ∃ c ∈ C, w = t • (c - m)} := by
  have hD : Convex ℝ ((fun c => c - m) '' C) := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ α β hα hβ hαβ
    refine ⟨α • c + β • c', hC hc hc' hα hβ hαβ, ?_⟩
    obtain rfl : β = 1 - α := by linarith
    module
  have hS : {w | ∃ t : ℝ, 0 < t ∧ ∃ c ∈ C, w = t • (c - m)} =
      (ConvexCone.hull ℝ ((fun c => c - m) '' C) : Set H) := by
    rw [ConvexCone.coe_hull_of_convex hD]
    ext w
    constructor
    · rintro ⟨t, ht, c, hc, rfl⟩
      exact ⟨t, ht, c - m, ⟨c, hc, rfl⟩, rfl⟩
    · rintro ⟨t, ht, _, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨t, ht, c, hc, rfl⟩
  have hconv : Convex ℝ {w | ∃ t : ℝ, 0 < t ∧ ∃ c ∈ C, w = t • (c - m)} := by
    rw [hS]
    exact ConvexCone.convex _
  by_contra hv'
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point hconv.closure isClosed_closure hv'
  have h3 {t : ℝ} (ht : 0 < t) {c : H} (hc : c ∈ C) : t * f (c - m) < u := by
    have h4 := h1 _ (subset_closure ⟨t, ht, c, hc, rfl⟩)
    rwa [map_smul, smul_eq_mul] at h4
  have h4 : 0 < u := by simpa using h3 one_pos hm
  have h5 := h f fun c hc => by
    by_contra h6
    rw [not_le] at h6
    have h7 := h3 (div_pos h4 h6) hc
    rw [div_mul_cancel₀ _ h6.ne'] at h7
    exact lt_irrefl _ h7
  have h6 : vectorSpan ℝ C ≤ LinearMap.ker (f : H →ₗ[ℝ] ℝ) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hm, Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    exact h5 c hc
  have h7 : f v = 0 := h6 hv
  linarith

end Cone

section Mean

variable {E : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

omit [IsProbabilityMeasure q] [CompleteSpace H] [BorelSpace H] in
 
theorem ae_mem_closure_convexHull (hΦ : AEMeasurable Φ q) :
    ∀ᵐ y ∂q, Φ y ∈ closure (convexHull ℝ (q.map Φ).support) :=
  (ae_of_ae_map hΦ (Measure.support_mem_ae (μ := q.map Φ))).mono fun _ hy =>
    subset_closure (subset_convexHull ℝ _ hy)

 
theorem integral_mem_closure_convexHull (hi : Integrable Φ q) :
    ∫ y, Φ y ∂q ∈ closure (convexHull ℝ (q.map Φ).support) :=
  (convex_convexHull ℝ _).closure.integral_mem isClosed_closure
    (ae_mem_closure_convexHull hi.aestronglyMeasurable.aemeasurable) hi

 
theorem quasiInterior_integral (hi : Integrable Φ q) :
    QuasiInterior (closure (convexHull ℝ (q.map Φ).support)) (∫ y, Φ y ∂q) := by
  intro f hf
  have hΦ : AEMeasurable Φ q := hi.aestronglyMeasurable.aemeasurable
  have hc : Integrable (fun y => Φ y - ∫ y, Φ y ∂q) q := hi.sub (integrable_const _)
  have h1 : ∀ᵐ y ∂q, 0 ≤ -f (Φ y - ∫ y, Φ y ∂q) :=
    (ae_mem_closure_convexHull hΦ).mono fun y hy => neg_nonneg.2 (hf _ hy)
  have h2 : ∫ y, -f (Φ y - ∫ y, Φ y ∂q) ∂q = 0 := by
    rw [integral_neg, f.integral_comp_comm hc, integral_sub hi (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, map_zero, neg_zero]
  have h3 : ∀ᵐ y ∂q, f (Φ y - ∫ y, Φ y ∂q) = 0 :=
    ((integral_eq_zero_iff_of_nonneg_ae h1 (f.integrable_comp hc).neg).1 h2).mono
      fun y hy => neg_eq_zero.1 hy
  have hZ : IsClosed {c | f (c - ∫ y, Φ y ∂q) = 0} := isClosed_eq (by fun_prop) continuous_const
  have hZc : Convex ℝ {c | f (c - ∫ y, Φ y ∂q) = 0} := by
    intro c hc c' hc' α β _ _ hαβ
    have h4 : α • c + β • c' - ∫ y, Φ y ∂q =
        α • (c - ∫ y, Φ y ∂q) + β • (c' - ∫ y, Φ y ∂q) := by
      obtain rfl : β = 1 - α := by linarith
      module
    have h5 : f (c - ∫ y, Φ y ∂q) = 0 := hc
    have h6 : f (c' - ∫ y, Φ y ∂q) = 0 := hc'
    change f (α • c + β • c' - ∫ y, Φ y ∂q) = 0
    rw [h4, map_add, map_smul, map_smul, h5, h6, smul_zero, smul_zero, add_zero]
  exact closure_minimal (convexHull_min (Measure.support_subset_of_isClosed hZ
    ((ae_map_iff hΦ hZ.measurableSet).2 h3)) hZc) hZ

end Mean

section Projections

 
theorem nonneg_of_quadratic_nonneg {a b : ℝ}
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → 0 ≤ r * a + r ^ 2 * b) : 0 ≤ a := by
  by_contra ha
  rw [not_le] at ha
  have hb : 0 < |b| + 1 := by positivity
  set r := min 1 (-a / (|b| + 1)) with hr
  have h0 : 0 < r := lt_min one_pos (div_pos (neg_pos.2 ha) hb)
  have h1 : r * (|b| + 1) ≤ -a := by
    rw [← le_div_iff₀ hb]
    exact min_le_right _ _
  have h2 : 0 ≤ r * (a + r * b) := by
    have h3 := h r h0 (min_le_left _ _)
    linarith [h3, show r * (a + r * b) = r * a + r ^ 2 * b by ring]
  have h3 : 0 ≤ a + r * b := nonneg_of_mul_nonneg_right h2 h0
  have h4 : r * b ≤ r * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) h0.le
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]






theorem eq_of_monotone_projections {C : Set H} (hC : Convex ℝ C) {m₀ m₁ : H} (h₀ : m₀ ∈ C)
    (h₁ : m₁ ∈ C) (hq₀ : QuasiInterior C m₀) (hq₁ : QuasiInterior C m₁) (K₀ K₁ : Submodule ℝ H)
    [K₀.HasOrthogonalProjection] [K₁.HasOrthogonalProjection]
    (hP₀ : m₀ + K₀.starProjection (m₁ - m₀) ∈ C) (hP₁ : m₁ + K₁.starProjection (m₀ - m₁) ∈ C)
    (hmono : ∀ u ∈ C, ∀ w ∈ C, 0 ≤ ⟪m₀ + u - (m₁ + w), m₀ + K₀.starProjection (u - m₀) -
      (m₁ + K₁.starProjection (w - m₁))⟫) : m₀ = m₁ := by
  set P := K₀.starProjection with hP
  set P' := K₁.starProjection with hP'
  set d := m₁ - m₀ with hd
  set g := P d + P' d - d with hg
  have hF (α β : H) (hα : m₁ + α ∈ C) (hβ : m₀ + β ∈ C) :
      0 ≤ ⟪α - β, g⟫ + ⟪α - β, P α - P' β⟫ := by
    have h := hmono _ hα _ hβ
    have e1 : m₀ + (m₁ + α) - (m₁ + (m₀ + β)) = α - β := by abel
    have e2 : m₁ + α - m₀ = d + α := by rw [hd]; abel
    have e3 : m₀ + β - m₁ = β - d := by rw [hd]; abel
    have e4 : m₀ + (P d + P α) - (m₁ + (P' β - P' d)) = g + (P α - P' β) := by
      have e5 : m₀ - m₁ = -d := by rw [hd, neg_sub]
      calc m₀ + (P d + P α) - (m₁ + (P' β - P' d)) =
          (m₀ - m₁) + (P d + P α - (P' β - P' d)) := by abel
        _ = g + (P α - P' β) := by
          rw [e5, hg]
          abel
    rwa [e1, e2, e3, map_add P d α, map_sub P' β d, e4, inner_add_right] at h
  have hstep {m c : H} (hm : m ∈ C) (hc : c ∈ C) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
      m + r • (c - m) ∈ C := hC.add_smul_sub_mem hm hc ⟨h0, h1⟩
  have hg1 (c : H) (hc : c ∈ C) : 0 ≤ ⟪c - m₁, g⟫ := by
    refine nonneg_of_quadratic_nonneg (b := ⟪c - m₁, P (c - m₁)⟫) fun r h0 h1 => ?_
    have h := hF (r • (c - m₁)) 0 (hstep h₁ hc h0.le h1) (by rwa [add_zero])
    rw [sub_zero, map_zero, sub_zero, map_smul, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right] at h
    linarith [h, show r * (r * ⟪c - m₁, P (c - m₁)⟫) = r ^ 2 * ⟪c - m₁, P (c - m₁)⟫ by ring]
  have hg2 : vectorSpan ℝ C ≤ LinearMap.ker (innerSL ℝ g : H →ₗ[ℝ] ℝ) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ h₁, Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    have h := hq₁ (-innerSL ℝ g) (fun c hc => by
      rw [neg_apply, innerSL_apply_apply, real_inner_comm]
      exact neg_nonpos.2 (hg1 c hc)) c hc
    rw [neg_apply, neg_eq_zero] at h
    exact h
  have hg3 {v : H} (hv : v ∈ vectorSpan ℝ C) : ⟪v, g⟫ = 0 := by
    rw [real_inner_comm]
    exact hg2 hv
  have hd0 : d ∈ vectorSpan ℝ C := vsub_mem_vectorSpan ℝ h₁ h₀
  have hd1 : P d ∈ vectorSpan ℝ C := by
    have h := vsub_mem_vectorSpan ℝ hP₀ h₀
    rwa [vsub_eq_sub, add_sub_cancel_left] at h
  have hd2 : P' d ∈ vectorSpan ℝ C := by
    have h := vsub_mem_vectorSpan ℝ h₁ hP₁
    rwa [vsub_eq_sub, sub_add_cancel_left, ← map_neg, neg_sub] at h
  have hG {α β : H} (hα : α ∈ vectorSpan ℝ C) (hβ : β ∈ vectorSpan ℝ C) :
      0 ≤ ⟪α - β, P α - P' β⟫ := by
    have hcl : IsClosed {p : H × H | 0 ≤ ⟪p.1 - p.2, P p.1 - P' p.2⟫} :=
      isClosed_le continuous_const (by fun_prop)
    have hp : (α, β) ∈ closure ({w | ∃ t : ℝ, 0 < t ∧ ∃ c ∈ C, w = t • (c - m₁)} ×ˢ
        {w | ∃ t : ℝ, 0 < t ∧ ∃ c ∈ C, w = t • (c - m₀)}) := by
      rw [closure_prod_eq]
      exact ⟨hq₁.mem_closure hC h₁ hα, hq₀.mem_closure hC h₀ hβ⟩
    refine closure_minimal ?_ hcl hp
    rintro ⟨_, _⟩ ⟨⟨t, ht, c, hc, rfl⟩, ⟨s, hs, c', hc', rfl⟩⟩
    set r := (t + s)⁻¹ with hr
    have hts : 0 < t + s := add_pos ht hs
    have hr0 : 0 < r := inv_pos.2 hts
    have hrt : r * t ≤ 1 := by
      rw [hr, inv_mul_le_iff₀ hts]
      linarith
    have hrs : r * s ≤ 1 := by
      rw [hr, inv_mul_le_iff₀ hts]
      linarith
    have h := hF ((r * t) • (c - m₁)) ((r * s) • (c' - m₀)) (hstep h₁ hc (by positivity) hrt)
      (hstep h₀ hc' (by positivity) hrs)
    have h2 : (r * t) • (c - m₁) - (r * s) • (c' - m₀) =
        r • (t • (c - m₁) - s • (c' - m₀)) := by module
    have h3 : t • (c - m₁) - s • (c' - m₀) ∈ vectorSpan ℝ C :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hc h₁))
        (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hc' h₀))
    rw [h2, real_inner_smul_left, hg3 h3, mul_zero, zero_add, mul_smul, mul_smul,
      map_smul P, map_smul P', ← smul_sub, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc] at h
    exact nonneg_of_mul_nonneg_right h (mul_pos hr0 hr0)
  have he : P d - P' d = 0 := by
    set e := P d - P' d with he
    have h : 0 ≤ -⟪e, e⟫ := by
      refine nonneg_of_quadratic_nonneg (b := ⟪e, P e⟫) fun r _ _ => ?_
      have h1 := hG (Submodule.add_mem _ hd0 (Submodule.smul_mem _ (-r)
        (Submodule.sub_mem _ hd1 hd2))) hd0
      have h2 : P (d + -r • e) - P' d = e + -r • P e := by
        rw [map_add, map_smul, he]
        abel
      rw [← he, add_sub_cancel_left, h2, real_inner_smul_left, inner_add_right,
        real_inner_smul_right] at h1
      linarith [h1, show -r * (⟪e, e⟫ + -r * ⟪e, P e⟫) = r * -⟪e, e⟫ + r ^ 2 * ⟪e, P e⟫ by ring]
    exact inner_self_eq_zero.1 (le_antisymm (neg_nonneg.1 h) real_inner_self_nonneg)
  have h4 : P' d = P d := (sub_eq_zero.1 he).symm
  have h5 : ⟪P d, d⟫ = ‖P d‖ ^ 2 := K₀.re_inner_starProjection_eq_normSq d
  have h6 : P d = 0 := by
    have h := hg3 hd1
    rw [hg, h4, inner_sub_right, inner_add_right, h5, real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have h7 := hg3 hd0
  rw [hg, h4, h6, add_zero, zero_sub, inner_neg_right, neg_eq_zero, inner_self_eq_zero] at h7
  exact (sub_eq_zero.1 h7).symm

end Projections

end CovarianceLoss.GaussianInterval
