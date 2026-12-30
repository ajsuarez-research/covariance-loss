import CovarianceLoss.TransportRegion.DirichletMeanSupport
import CovarianceLoss.TransportRegion.MonotoneSegment
import CovarianceLoss.TransportRegion.StickZeroOne
import Mathlib.MeasureTheory.Function.SpecialFunctions.Arctan
import Mathlib.Probability.Kernel.MeasurableIntegral

























open MeasureTheory ProbabilityTheory Filter Topology Set
open CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

section General



theorem ae_eq_integral_of_ae_ae_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (h : ∀ᵐ x ∂μ, ∀ᵐ x' ∂μ, g x = g x') :
    ∀ᵐ x ∂μ, g x = ∫ x', g x' ∂μ := by
  filter_upwards [h] with x hx
  rw [integral_congr_ae (hx.mono fun x' h ↦ h.symm), integral_const, probReal_univ, one_smul]

 
theorem exists_mem_Ioo_of_ae_beta {s : ℝ} (hs : 0 < s) {T : Set ℝ}
    (hT : ∀ᵐ w ∂betaMeasure s 1, w ∈ T) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ τ ∈ T, x < τ ∧ τ < y := by
  by_contra hne
  have hsub : Metric.ball ((x + y) / 2) ((y - x) / 2) ⊆ Tᶜ := by
    intro τ hτ hτT
    rw [Real.ball_eq_Ioo] at hτ
    exact hne ⟨τ, hτT, by linarith [hτ.1], by linarith [hτ.2]⟩
  have hpos := betaMeasure_ball_pos hs (w := (x + y) / 2) (ε := (y - x) / 2)
    ⟨by linarith, by linarith⟩ (by linarith)
  exact hpos.ne' (measure_mono_null hsub (mem_ae_iff.1 hT))

end General

section Score

variable {E : Type*} [MeasurableSpace E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {s : ℝ}





theorem ae_ae_ae_score_eq (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    {ψ : ProbabilityMeasure E → H} {Γ : Set (H × H)} (hΓ : MonotonePairs Γ) {c₀ y₀ y₁ : H}
    {σ : ℝ × ProbabilityMeasure E → ℝ}
    (hreal : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), ∃ u : H,
      (wm.1 • ψ wm.2 + (1 - wm.1) • y₀ - c₀, u) ∈ Γ ∧
      (wm.1 • ψ wm.2 + (1 - wm.1) • y₁ - c₀, u) ∈ Γ ∧ Real.arctan ⟪y₁ - y₀, u⟫ = σ wm) :
    ∀ᵐ M ∂stickLaw s hs q, ∀ᵐ w ∂betaMeasure s 1, ∀ᵐ w' ∂betaMeasure s 1,
      σ (w, M) = σ (w', M) := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have hw : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), 0 < wm.1 ∧ wm.1 < 1 :=
    Measure.quasiMeasurePreserving_fst.ae (beta_open_interval s 1)
  have h1 := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
    (μ := stickLaw s hs q) (ν := betaMeasure s 1)).quasiMeasurePreserving.ae (hw.and hreal))
  filter_upwards [h1] with M hM
  obtain ⟨T, hTdef⟩ : ∃ T : Set ℝ, T = {w | (0 < w ∧ w < 1) ∧ ∃ u : H,
      (w • ψ M + (1 - w) • y₀ - c₀, u) ∈ Γ ∧ (w • ψ M + (1 - w) • y₁ - c₀, u) ∈ Γ ∧
        Real.arctan ⟪y₁ - y₀, u⟫ = σ (w, M)} := ⟨_, rfl⟩
  have hT : ∀ᵐ w ∂betaMeasure s 1, w ∈ T := by
    rw [hTdef]
    exact hM
  have hTI : ∀ w ∈ T, 0 < w ∧ w < 1 := by
    intro w hw
    rw [hTdef] at hw
    exact hw.1
  have hex : ∀ w ∈ T, ∃ u : H, (w • ψ M + (1 - w) • y₀ - c₀, u) ∈ Γ ∧
      (w • ψ M + (1 - w) • y₁ - c₀, u) ∈ Γ ∧ Real.arctan ⟪y₁ - y₀, u⟫ = σ (w, M) := by
    intro w hw
    rw [hTdef] at hw
    exact hw.2
  choose! u hu using hex
  have hseg : ∀ w ∈ T, ∀ w' ∈ T, ⟪y₁ - y₀, u w⟫ = ⟪y₁ - y₀, u w'⟫ := by
    intro w hw w' hw'
    refine MonotonePairs.inner_eq_of_segment (T := T) (b := y₀ - c₀) (e := ψ M - y₀)
      (ℓ := fun t ↦ 1 - t) hΓ ?_ ?_ ?_ ?_ ?_ hw hw'
    · intro t ht
      linarith [(hTI t ht).2]
    · intro t₁ _ t₂ _ h12
      linarith
    · intro t ht
      have he : y₀ - c₀ + t • (ψ M - y₀) = t • ψ M + (1 - t) • y₀ - c₀ := by module
      rw [he]
      exact (hu t ht).1
    · intro t ht
      have he : y₀ - c₀ + t • (ψ M - y₀) + (1 - t) • (y₁ - y₀) =
          t • ψ M + (1 - t) • y₁ - c₀ := by module
      rw [he]
      exact (hu t ht).2.1
    · intro t₁ ht₁ t₂ ht₂ x y hx hxy hy
      exact exists_mem_Ioo_of_ae_beta hs hT ((hTI t₁ ht₁).1.le.trans hx) hxy
        (hy.trans (hTI t₂ ht₂).2.le)
  filter_upwards [hT] with w hw
  filter_upwards [hT] with w' hw'
  rw [← (hu w hw).2.2, ← (hu w' hw').2.2, hseg w hw w' hw']

 
theorem ae_score_eq_integral (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    {σ : ℝ × ProbabilityMeasure E → ℝ} (hσ : Measurable σ)
    (h : ∀ᵐ M ∂stickLaw s hs q, ∀ᵐ w ∂betaMeasure s 1, ∀ᵐ w' ∂betaMeasure s 1,
      σ (w, M) = σ (w', M)) :
    ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q),
      σ wm = ∫ w, σ (w, wm.2) ∂betaMeasure s 1 := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have hf : Measurable fun M : ProbabilityMeasure E ↦ ∫ w, σ (w, M) ∂betaMeasure s 1 :=
    (hσ.stronglyMeasurable.integral_prod_left' (μ := betaMeasure s 1)).measurable
  have hset : MeasurableSet {wm : ℝ × ProbabilityMeasure E |
      σ wm = ∫ w, σ (w, wm.2) ∂betaMeasure s 1} :=
    measurableSet_eq_fun hσ (hf.comp measurable_snd)
  have h1 : ∀ᵐ M ∂stickLaw s hs q, ∀ᵐ w ∂betaMeasure s 1,
      σ (w, M) = ∫ w', σ (w', M) ∂betaMeasure s 1 := by
    filter_upwards [h] with M hM
    exact ae_eq_integral_of_ae_ae_eq hM
  exact (Measure.ae_prod_iff_ae_ae hset).2 ((Measure.ae_ae_comm
    (p := fun (M : ProbabilityMeasure E) (w : ℝ) ↦ σ (w, M) = ∫ w', σ (w', M) ∂betaMeasure s 1)
    (measurable_swap hset)).1 h1)






theorem ae_score_refresh (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    {ψ : ProbabilityMeasure E → H} {φ : E → H}
    (haff : ∀ᵐ p ∂((betaMeasure s 1).prod q).prod (stickLaw s hs q),
      ψ (refresh p) = (1 - p.1.1) • φ p.1.2 + p.1.1 • ψ p.2)
    {Γ : Set (H × H)} (hΓ : MonotonePairs Γ) {c₀ y₀ y₁ : H} {f : ProbabilityMeasure E → ℝ}
    (hf : Measurable f) {w : ℝ} (hw1 : w < 1)
    (hM : ∀ᵐ M ∂stickLaw s hs q, ∃ u : H, (w • ψ M + (1 - w) • y₀ - c₀, u) ∈ Γ ∧
      (w • ψ M + (1 - w) • y₁ - c₀, u) ∈ Γ ∧ Real.arctan ⟪y₁ - y₀, u⟫ = f M) :
    ∀ᵐ p ∂((betaMeasure s 1).prod q).prod (stickLaw s hs q), f (refresh p) = f p.2 := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have hb : ∀ᵐ p ∂((betaMeasure s 1).prod q).prod (stickLaw s hs q), ∃ u : H,
      (w • ψ (refresh p) + (1 - w) • y₀ - c₀, u) ∈ Γ ∧
      (w • ψ (refresh p) + (1 - w) • y₁ - c₀, u) ∈ Γ ∧
        Real.arctan ⟪y₁ - y₀, u⟫ = f (refresh p) := by
    have h := hM
    rw [← stickLaw_refresh hs q] at h
    exact ae_of_ae_map measurable_refresh.aemeasurable h
  have hw' : ∀ᵐ p ∂((betaMeasure s 1).prod q).prod (stickLaw s hs q),
      0 < p.1.1 ∧ p.1.1 < 1 := by
    have h1 : ∀ᵐ v ∂(betaMeasure s 1).prod q, 0 < v.1 ∧ v.1 < 1 :=
      Measure.quasiMeasurePreserving_fst.ae (beta_open_interval s 1)
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have e : MeasurePreserving
      (fun x : (E × ProbabilityMeasure E) × ℝ ↦ ((x.2, x.1.1), x.1.2))
      ((q.prod (stickLaw s hs q)).prod (betaMeasure s 1))
      (((betaMeasure s 1).prod q).prod (stickLaw s hs q)) :=
    ((measurePreserving_prodAssoc (betaMeasure s 1) q (stickLaw s hs q)).symm _).comp
      Measure.measurePreserving_swap
  have hall := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae ((haff.and hb).and hw'))
  have hc : ∀ᵐ zm ∂q.prod (stickLaw s hs q), ∃ u : H,
      (w • ψ zm.2 + (1 - w) • y₀ - c₀, u) ∈ Γ ∧ (w • ψ zm.2 + (1 - w) • y₁ - c₀, u) ∈ Γ ∧
        Real.arctan ⟪y₁ - y₀, u⟫ = f zm.2 := Measure.quasiMeasurePreserving_snd.ae hM
  have hmeas : MeasurableSet {p : (ℝ × E) × ProbabilityMeasure E | f (refresh p) = f p.2} :=
    measurableSet_eq_fun (hf.comp measurable_refresh) (hf.comp measurable_snd)
  rw [← e.map_eq]
  refine (ae_map_iff e.measurable.aemeasurable hmeas).2 ?_
  refine (Measure.ae_prod_iff_ae_ae (e.measurable hmeas)).2 ?_
  filter_upwards [hall, hc] with zm hzm hzm1
  obtain ⟨T, hTdef⟩ : ∃ T : Set ℝ, T = {t | ((ψ (refresh ((t, zm.1), zm.2)) =
      (1 - t) • φ zm.1 + t • ψ zm.2) ∧ ∃ u : H,
      (w • ψ (refresh ((t, zm.1), zm.2)) + (1 - w) • y₀ - c₀, u) ∈ Γ ∧
      (w • ψ (refresh ((t, zm.1), zm.2)) + (1 - w) • y₁ - c₀, u) ∈ Γ ∧
        Real.arctan ⟪y₁ - y₀, u⟫ = f (refresh ((t, zm.1), zm.2))) ∧ 0 < t ∧ t < 1} := ⟨_, rfl⟩
  have hT : ∀ᵐ t ∂betaMeasure s 1, t ∈ T := by
    rw [hTdef]
    exact hzm
  have hTI : ∀ t ∈ T, 0 < t ∧ t < 1 := by
    intro t ht
    rw [hTdef] at ht
    exact ht.2
  have haffT : ∀ t ∈ T, ψ (refresh ((t, zm.1), zm.2)) = (1 - t) • φ zm.1 + t • ψ zm.2 := by
    intro t ht
    rw [hTdef] at ht
    exact ht.1.1
  have hex : ∀ t ∈ T, ∃ u : H,
      (w • ψ (refresh ((t, zm.1), zm.2)) + (1 - w) • y₀ - c₀, u) ∈ Γ ∧
      (w • ψ (refresh ((t, zm.1), zm.2)) + (1 - w) • y₁ - c₀, u) ∈ Γ ∧
        Real.arctan ⟪y₁ - y₀, u⟫ = f (refresh ((t, zm.1), zm.2)) := by
    intro t ht
    rw [hTdef] at ht
    exact ht.1.2
  choose! u₀ hu₀ using hex
  obtain ⟨u₁, hu₁⟩ := hzm1
  obtain ⟨u, hudef⟩ : ∃ u : ℝ → H, u = fun r ↦ if r = 1 then u₁ else u₀ r := ⟨_, rfl⟩
  have hu1 : u 1 = u₁ := by simp [hudef]
  have hune : ∀ r : ℝ, r ≠ 1 → u r = u₀ r := by
    intro r hr
    simp [hudef, hr]
  have hseg : ∀ t ∈ T, ⟪y₁ - y₀, u t⟫ = ⟪y₁ - y₀, u 1⟫ := by
    intro t ht
    refine MonotonePairs.inner_eq_of_segment (T := T ∪ {1})
      (b := w • φ zm.1 + (1 - w) • y₀ - c₀) (e := w • (ψ zm.2 - φ zm.1))
      (ℓ := fun _ ↦ 1 - w) (u := u) (d := y₁ - y₀) hΓ ?_ ?_ ?_ ?_ ?_ (Or.inl ht) (Or.inr rfl)
    · intro r _
      linarith
    · intro r₁ _ r₂ _ _
      exact le_rfl
    · rintro r (hr | hr)
      · have he : w • φ zm.1 + (1 - w) • y₀ - c₀ + r • w • (ψ zm.2 - φ zm.1) =
            w • ((1 - r) • φ zm.1 + r • ψ zm.2) + (1 - w) • y₀ - c₀ := by module
        rw [hune r (hTI r hr).2.ne, he, ← haffT r hr]
        exact (hu₀ r hr).1
      · have hr1 : r = 1 := hr
        have he : w • φ zm.1 + (1 - w) • y₀ - c₀ + (1 : ℝ) • w • (ψ zm.2 - φ zm.1) =
            w • ψ zm.2 + (1 - w) • y₀ - c₀ := by module
        rw [hr1, hu1, he]
        exact hu₁.1
    · rintro r (hr | hr)
      · have he : w • φ zm.1 + (1 - w) • y₀ - c₀ + r • w • (ψ zm.2 - φ zm.1) +
            (1 - w) • (y₁ - y₀) =
              w • ((1 - r) • φ zm.1 + r • ψ zm.2) + (1 - w) • y₁ - c₀ := by module
        rw [hune r (hTI r hr).2.ne]
        change (w • φ zm.1 + (1 - w) • y₀ - c₀ + r • w • (ψ zm.2 - φ zm.1) +
          (1 - w) • (y₁ - y₀), u₀ r) ∈ Γ
        rw [he, ← haffT r hr]
        exact (hu₀ r hr).2.1
      · have hr1 : r = 1 := hr
        have he : w • φ zm.1 + (1 - w) • y₀ - c₀ + (1 : ℝ) • w • (ψ zm.2 - φ zm.1) +
            (1 - w) • (y₁ - y₀) = w • ψ zm.2 + (1 - w) • y₁ - c₀ := by module
        rw [hr1, hu1]
        change (w • φ zm.1 + (1 - w) • y₀ - c₀ + (1 : ℝ) • w • (ψ zm.2 - φ zm.1) +
          (1 - w) • (y₁ - y₀), u₁) ∈ Γ
        rw [he]
        exact hu₁.2.1
    · intro r₁ hr₁ r₂ hr₂ x y hx hxy hy
      have h0 : 0 < r₁ := by
        rcases hr₁ with h | h
        · exact (hTI r₁ h).1
        · rw [show r₁ = 1 from h]
          exact one_pos
      have h1 : r₂ ≤ 1 := by
        rcases hr₂ with h | h
        · exact (hTI r₂ h).2.le
        · exact (show r₂ = 1 from h).le
      obtain ⟨τ, hτ, hτ1, hτ2⟩ := exists_mem_Ioo_of_ae_beta hs hT (h0.le.trans hx) hxy
        (hy.trans h1)
      exact ⟨τ, Or.inl hτ, hτ1, hτ2⟩
  filter_upwards [hT] with t ht
  have h := hseg t ht
  rw [hune t (hTI t ht).2.ne, hu1] at h
  change f (refresh ((t, zm.1), zm.2)) = f zm.2
  rw [← (hu₀ t ht).2.2, ← hu₁.2.2, h]

variable [MeasurableSpace H] [BorelSpace H]





theorem exists_inner_eq_of_ae_realizations (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    {ψ : ProbabilityMeasure E → H} {φ : E → H}
    (haff : ∀ᵐ p ∂((betaMeasure s 1).prod q).prod (stickLaw s hs q),
      ψ (refresh p) = (1 - p.1.1) • φ p.1.2 + p.1.1 • ψ p.2)
    (ρ : Kernel (ℝ × ProbabilityMeasure E) H) [IsMarkovKernel ρ]
    {Γ : Set (H × H)} (hΓ : MonotonePairs Γ) {c₀ y₀ y₁ : H}
    (h₀ : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), ∀ᵐ u ∂ρ wm,
      (wm.1 • ψ wm.2 + (1 - wm.1) • y₀ - c₀, u) ∈ Γ)
    (h₁ : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), ∀ᵐ u ∂ρ wm,
      (wm.1 • ψ wm.2 + (1 - wm.1) • y₁ - c₀, u) ∈ Γ) :
    ∃ c : ℝ, ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), ∀ᵐ u ∂ρ wm,
      ⟪y₁ - y₀, u⟫ = c := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have hg : Measurable fun u : H ↦ Real.arctan ⟪y₁ - y₀, u⟫ :=
    (Real.continuous_arctan.comp (continuous_const.inner continuous_id)).measurable
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ × ProbabilityMeasure E → ℝ,
      σ = fun wm ↦ ∫ u, Real.arctan ⟪y₁ - y₀, u⟫ ∂ρ wm := ⟨_, rfl⟩
  have hσm : Measurable σ := by
    rw [hσdef]
    exact (hg.stronglyMeasurable.integral_kernel (κ := ρ)).measurable
  have hw : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), 0 < wm.1 ∧ wm.1 < 1 :=
    Measure.quasiMeasurePreserving_fst.ae (beta_open_interval s 1)
  have hσ : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), ∀ᵐ u ∂ρ wm,
      Real.arctan ⟪y₁ - y₀, u⟫ = σ wm := by
    filter_upwards [h₀, h₁, hw] with wm h0 h1 hwm
    rw [hσdef]
    refine ae_eq_integral_of_ae_ae_eq ?_
    filter_upwards [h0, h1] with u hu0 hu1
    filter_upwards [h0, h1] with u' hu0' hu1'
    have hv : wm.1 • ψ wm.2 + (1 - wm.1) • y₁ - c₀ - (wm.1 • ψ wm.2 + (1 - wm.1) • y₀ - c₀) =
        (1 - wm.1) • (y₁ - y₀) := by module
    rw [hΓ.inner_eq_of_opposite (sub_pos.2 hwm.2) hv hu0 hu1 hu0' hu1']
  have hreal : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), ∃ u : H,
      (wm.1 • ψ wm.2 + (1 - wm.1) • y₀ - c₀, u) ∈ Γ ∧
      (wm.1 • ψ wm.2 + (1 - wm.1) • y₁ - c₀, u) ∈ Γ ∧ Real.arctan ⟪y₁ - y₀, u⟫ = σ wm := by
    filter_upwards [h₀, h₁, hσ] with wm h0 h1 h2
    exact (h0.and (h1.and h2)).exists
  have hσf := ae_score_eq_integral hs q hσm (ae_ae_ae_score_eq hs q hΓ hreal)
  have hfm : Measurable fun M : ProbabilityMeasure E ↦ ∫ w, σ (w, M) ∂betaMeasure s 1 :=
    (hσm.stronglyMeasurable.integral_prod_left' (μ := betaMeasure s 1)).measurable
  obtain ⟨w, hwM⟩ := (Measure.ae_ae_of_ae_prod (hw.and (hreal.and hσf))).exists
  obtain ⟨M₀, hM₀⟩ := hwM.exists
  have hM : ∀ᵐ M ∂stickLaw s hs q, ∃ u : H, (w • ψ M + (1 - w) • y₀ - c₀, u) ∈ Γ ∧
      (w • ψ M + (1 - w) • y₁ - c₀, u) ∈ Γ ∧
        Real.arctan ⟪y₁ - y₀, u⟫ = ∫ w', σ (w', M) ∂betaMeasure s 1 := by
    filter_upwards [hwM] with M h
    obtain ⟨u, hu0, hu1, hu⟩ := h.2.1
    exact ⟨u, hu0, hu1, hu.trans h.2.2⟩
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_refresh hs q hfm
    (ae_score_refresh hs q haff hΓ hfm hM₀.1.2 hM)
  refine ⟨Real.tan c, ?_⟩
  have hc' : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q),
      (∫ w', σ (w', wm.2) ∂betaMeasure s 1) = c := Measure.quasiMeasurePreserving_snd.ae hc
  filter_upwards [hσ, hσf, hc'] with wm h1 h2 h3
  filter_upwards [h1] with u hu
  rw [← h3, ← h2, ← hu, Real.tan_arctan]

omit [MeasurableSpace H] [BorelSpace H] in



theorem inner_const_unique [MeasurableSpace H] (hs : 0 < s) (q : Measure E)
    [IsProbabilityMeasure q] {ψ : ProbabilityMeasure E → H}
    (ρ ρ' : Kernel (ℝ × ProbabilityMeasure E) H) [IsMarkovKernel ρ] [IsMarkovKernel ρ']
    {Γ : Set (H × H)} (hΓ : MonotonePairs Γ) {c₀ y₀ y₁ : H}
    (h₀ : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), ∀ᵐ u ∂ρ wm,
      (wm.1 • ψ wm.2 + (1 - wm.1) • y₀ - c₀, u) ∈ Γ)
    (h₁ : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), ∀ᵐ u ∂ρ wm,
      (wm.1 • ψ wm.2 + (1 - wm.1) • y₁ - c₀, u) ∈ Γ)
    (h₀' : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), ∀ᵐ u ∂ρ' wm,
      (wm.1 • ψ wm.2 + (1 - wm.1) • y₀ - c₀, u) ∈ Γ)
    (h₁' : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), ∀ᵐ u ∂ρ' wm,
      (wm.1 • ψ wm.2 + (1 - wm.1) • y₁ - c₀, u) ∈ Γ) {c c' : ℝ}
    (hc : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), ∀ᵐ u ∂ρ wm, ⟪y₁ - y₀, u⟫ = c)
    (hc' : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), ∀ᵐ u ∂ρ' wm, ⟪y₁ - y₀, u⟫ = c') :
    c = c' := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have hw : ∀ᵐ wm ∂(betaMeasure s 1).prod (stickLaw s hs q), 0 < wm.1 ∧ wm.1 < 1 :=
    Measure.quasiMeasurePreserving_fst.ae (beta_open_interval s 1)
  obtain ⟨wm, hwm, h0, h1, h2, h0', h1', h2'⟩ :=
    (hw.and (h₀.and (h₁.and (hc.and (h₀'.and (h₁'.and hc')))))).exists
  obtain ⟨u, hu0, hu1, hu⟩ := (h0.and (h1.and h2)).exists
  obtain ⟨u', hu0', hu1', hu'⟩ := (h0'.and (h1'.and h2')).exists
  have hv : wm.1 • ψ wm.2 + (1 - wm.1) • y₁ - c₀ - (wm.1 • ψ wm.2 + (1 - wm.1) • y₀ - c₀) =
      (1 - wm.1) • (y₁ - y₀) := by module
  rw [← hu, ← hu', hΓ.inner_eq_of_opposite (sub_pos.2 hwm.2) hv hu0 hu1 hu0' hu1']

end Score

end CovarianceLoss.TransportRegion
