import CovarianceLoss.TransportRegion.AtomExchange
import CovarianceLoss.TransportRegion.KernelSupport
import CovarianceLoss.TransportRegion.MonotonePairs
import Mathlib.Probability.Kernel.MeasurableIntegral




























open MeasureTheory ProbabilityTheory Filter Topology Set
open CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

section Line

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Γ : Set (H × H)}



theorem MonotonePairs.inner_le_of_lt (hΓ : MonotonePairs Γ) {b e u u' : H} {t t' : ℝ}
    (htt : t < t') (h : (b + t • e, u) ∈ Γ) (h' : (b + t' • e, u') ∈ Γ) :
    ⟪e, u⟫ ≤ ⟪e, u'⟫ := by
  have h1 : 0 ≤ ⟪b + t' • e - (b + t • e), u' - u⟫ := hΓ _ h' _ h
  have h2 : b + t' • e - (b + t • e) = (t' - t) • e := by module
  rw [h2, real_inner_smul_left, inner_sub_right] at h1
  linarith [nonneg_of_mul_nonneg_right h1 (sub_pos.2 htt)]




theorem MonotonePairs.ae_inner_eq_of_line (hΓ : MonotonePairs Γ) (μ : Measure ℝ)
    [NullSingletonClass μ] (b e : H) :
    ∀ᵐ t ∂μ, ∀ u u' : H, (b + t • e, u) ∈ Γ → (b + t • e, u') ∈ Γ → ⟪e, u⟫ = ⟪e, u'⟫ := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℚ → Set ℝ, B = fun r : ℚ ↦ {t : ℝ | ∃ u u' : H,
      (b + t • e, u) ∈ Γ ∧ (b + t • e, u') ∈ Γ ∧ ⟪e, u⟫ < (r : ℝ) ∧ (r : ℝ) < ⟪e, u'⟫} :=
    ⟨_, rfl⟩
  have hmem : ∀ (r : ℚ) (t : ℝ), t ∈ B r ↔ ∃ u u' : H, (b + t • e, u) ∈ Γ ∧
      (b + t • e, u') ∈ Γ ∧ ⟪e, u⟫ < (r : ℝ) ∧ (r : ℝ) < ⟪e, u'⟫ := by
    intro r t
    rw [hBdef]
    rfl
  have hsub : ∀ r, (B r).Subsingleton := by
    intro r t ht t' ht'
    obtain ⟨u, u', hu, hu', h1, h2⟩ := (hmem r t).1 ht
    obtain ⟨v, v', hv, hv', h3, h4⟩ := (hmem r t').1 ht'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hΓ.inner_le_of_lt hlt hu' hv]
    · linarith [hΓ.inner_le_of_lt hgt hv' hu]
  have hnull : μ (⋃ r, B r) = 0 := measure_iUnion_null fun r ↦ (hsub r).measure_zero μ
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with t ht u u' hu hu'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    exact ht (mem_iUnion.2 ⟨r, (hmem r t).2 ⟨u, u', hu, hu', hr1, hr2⟩⟩)
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hgt
    exact ht (mem_iUnion.2 ⟨r, (hmem r t).2 ⟨u', u, hu', hu, hr1, hr2⟩⟩)

end Line

section Latent

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {s : ℝ}






theorem ae_prod_eq_of_line_pairs (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    {ψ : ProbabilityMeasure E → H} {φ : E → H} (hψ : Measurable ψ) (hφ : Measurable φ)
    (haff : ∀ᵐ p ∂((betaMeasure s 1).prod q).prod (stickLaw s hs q),
      ψ (refresh p) = (1 - p.1.1) • φ p.1.2 + p.1.1 • ψ p.2)
    (κ : Kernel (ProbabilityMeasure E) H) [IsMarkovKernel κ]
    {Γ : Set (H × H)} (hΓ : MonotonePairs Γ) {c₀ : H} {S : Set H}
    (h₁ : ∀ᵐ m ∂stickLaw s hs q, ∀ᵐ u ∂κ m, (ψ m - c₀, u) ∈ Γ)
    (h₂ : ∀ᵐ m ∂stickLaw s hs q, ∀ᵐ u ∂κ m,
      ∀ h : H, (∀ y ∈ S, ∀ y' ∈ S, ⟪y - y', h⟫ = 0) → ⟪h, u⟫ = 0)
    (h₃ : ∀ᵐ m : ProbabilityMeasure E ∂stickLaw s hs q,
      S ⊆ ((m : Measure E).map φ).support) :
    ∀ᵐ m ∂stickLaw s hs q, ∀ᵐ x ∂(κ m).prod (κ m), x.1 = x.2 := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have hna : NullSingletonClass (betaMeasure s 1) := by
    rw [betaMeasure]
    infer_instance
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : Set (ProbabilityMeasure E × E), Ψ =
      {a | ∀ᵐ x ∂(κ a.1).prod (κ a.1), ⟪ψ a.1 - φ a.2, x.1 - x.2⟫ = 0} := ⟨_, rfl⟩
  have hΨ : MeasurableSet Ψ := by
    obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : Kernel (ProbabilityMeasure E × E) (H × H),
        κ₂ = (κ ×ₖ κ).comap Prod.fst measurable_fst := ⟨_, rfl⟩
    have hκm : IsMarkovKernel κ₂ := by
      rw [hκ₂]
      infer_instance
    have hN : MeasurableSet {z : (ProbabilityMeasure E × E) × (H × H) |
        ¬⟪ψ z.1.1 - φ z.1.2, z.2.1 - z.2.2⟫ = 0} :=
      (measurableSet_eq_fun (((hψ.comp measurable_fst.fst).sub
        (hφ.comp measurable_fst.snd)).inner (measurable_snd.fst.sub measurable_snd.snd))
          measurable_const).compl
    have hk := κ₂.measurable_kernel_prodMk_left hN
    have he : Ψ = (fun a : ProbabilityMeasure E × E ↦
        κ₂ a (Prod.mk a ⁻¹' {z : (ProbabilityMeasure E × E) × (H × H) |
            ¬⟪ψ z.1.1 - φ z.1.2, z.2.1 - z.2.2⟫ = 0})) ⁻¹' {0} := by
      rw [hΨdef]
      ext a
      change (∀ᵐ x ∂(κ a.1).prod (κ a.1), ⟪ψ a.1 - φ a.2, x.1 - x.2⟫ = 0) ↔
        κ₂ a (Prod.mk a ⁻¹' {z : (ProbabilityMeasure E × E) × (H × H) |
            ¬⟪ψ z.1.1 - φ z.1.2, z.2.1 - z.2.2⟫ = 0}) = 0
      rw [hκ₂, Kernel.comap_apply, Kernel.prod_apply, ae_iff]
      rfl
    rw [he]
    exact hk (measurableSet_singleton 0)
  have hb : ∀ᵐ p ∂((betaMeasure s 1).prod q).prod (stickLaw s hs q),
      ∀ᵐ u ∂κ (refresh p), (ψ (refresh p) - c₀, u) ∈ Γ := by
    have h := h₁
    rw [← stickLaw_refresh hs q] at h
    exact ae_of_ae_map measurable_refresh.aemeasurable h
  have e : MeasurePreserving
      (fun x : (E × ProbabilityMeasure E) × ℝ ↦ ((x.2, x.1.1), x.1.2))
      ((q.prod (stickLaw s hs q)).prod (betaMeasure s 1))
      (((betaMeasure s 1).prod q).prod (stickLaw s hs q)) :=
    ((measurePreserving_prodAssoc (betaMeasure s 1) q (stickLaw s hs q)).symm _).comp
      Measure.measurePreserving_swap
  have hall := Measure.ae_ae_of_ae_prod (e.quasiMeasurePreserving.ae (haff.and hb))
  have hmeas : MeasurableSet {p : (ℝ × E) × ProbabilityMeasure E | (refresh p, p.1.2) ∈ Ψ} :=
    (measurable_refresh.prodMk measurable_fst.snd) hΨ
  have hd : ∀ᵐ p ∂((betaMeasure s 1).prod q).prod (stickLaw s hs q),
      (refresh p, p.1.2) ∈ Ψ := by
    rw [← e.map_eq]
    refine (ae_map_iff e.measurable.aemeasurable hmeas).2 ?_
    refine (Measure.ae_prod_iff_ae_ae (e.measurable hmeas)).2 ?_
    filter_upwards [hall] with zm hzm
    filter_upwards [hzm, hΓ.ae_inner_eq_of_line (betaMeasure s 1) (φ zm.1 - c₀)
      (ψ zm.2 - φ zm.1)] with t ht hline
    have ht1 : ψ (refresh ((t, zm.1), zm.2)) = (1 - t) • φ zm.1 + t • ψ zm.2 := ht.1
    have hu : ∀ᵐ u ∂κ (refresh ((t, zm.1), zm.2)),
        (ψ (refresh ((t, zm.1), zm.2)) - c₀, u) ∈ Γ := ht.2
    have e1 : ψ (refresh ((t, zm.1), zm.2)) - c₀ = φ zm.1 - c₀ + t • (ψ zm.2 - φ zm.1) := by
      rw [ht1]
      module
    have e2 : ψ (refresh ((t, zm.1), zm.2)) - φ zm.1 = t • (ψ zm.2 - φ zm.1) := by
      rw [ht1]
      module
    rw [e1] at hu
    change (refresh ((t, zm.1), zm.2), zm.1) ∈ Ψ
    rw [hΨdef]
    change ∀ᵐ x ∂(κ (refresh ((t, zm.1), zm.2))).prod (κ (refresh ((t, zm.1), zm.2))),
      ⟪ψ (refresh ((t, zm.1), zm.2)) - φ zm.1, x.1 - x.2⟫ = 0
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
      Measure.quasiMeasurePreserving_snd.ae hu] with x hx1 hx2
    rw [e2, real_inner_smul_left, inner_sub_right, hline x.1 x.2 hx1 hx2, sub_self, mul_zero]
  filter_upwards [ae_ae_mem_of_ae_refresh hs q hΨ hd, h₂, h₃] with m hm h2m h3m
  rw [hΨdef] at hm
  have hm' : ∀ᵐ y ∂(m : Measure E), ∀ᵐ x ∂(κ m).prod (κ m),
      ⟪ψ m - φ y, x.1 - x.2⟫ = 0 := hm
  have hset : MeasurableSet {z : E × (H × H) | ⟪ψ m - φ z.1, z.2.1 - z.2.2⟫ = 0} :=
    measurableSet_eq_fun ((measurable_const.sub (hφ.comp measurable_fst)).inner
      (measurable_snd.fst.sub measurable_snd.snd)) measurable_const
  have hsw : ∀ᵐ x ∂(κ m).prod (κ m), ∀ᵐ y ∂(m : Measure E),
      ⟪ψ m - φ y, x.1 - x.2⟫ = 0 :=
    (Measure.ae_ae_comm (p := fun (y : E) (x : H × H) ↦ ⟪ψ m - φ y, x.1 - x.2⟫ = 0) hset).1 hm'
  filter_upwards [hsw, Measure.quasiMeasurePreserving_fst.ae h2m,
    Measure.quasiMeasurePreserving_snd.ae h2m] with x hx hx1 hx2
  have hF : IsClosed {v : H | ⟪ψ m - v, x.1 - x.2⟫ = 0} :=
    isClosed_eq ((continuous_const.sub continuous_id).inner continuous_const) continuous_const
  have hsupp : ((m : Measure E).map φ).support ⊆ {v : H | ⟪ψ m - v, x.1 - x.2⟫ = 0} :=
    Measure.support_subset_of_isClosed hF ((ae_map_iff hφ.aemeasurable hF.measurableSet).2 hx)
  have horth : ∀ y ∈ S, ∀ y' ∈ S, ⟪y - y', x.1 - x.2⟫ = 0 := by
    intro y hy y' hy'
    have z1 : ⟪ψ m - y, x.1 - x.2⟫ = 0 := hsupp (h3m hy)
    have z2 : ⟪ψ m - y', x.1 - x.2⟫ = 0 := hsupp (h3m hy')
    have z3 : y - y' = ψ m - y' - (ψ m - y) := by abel
    rw [z3, inner_sub_left, z1, z2, sub_zero]
  have z4 : ⟪x.1 - x.2, x.1 - x.2⟫ = 0 := by
    rw [inner_sub_right, hx1 (x.1 - x.2) horth, hx2 (x.1 - x.2) horth, sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 z4)

variable [CompleteSpace H]

omit [StandardBorelSpace E] [Nonempty E] in



theorem exists_measurable_ae_eq_of_ae_prod_eq {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (κ : Kernel Z H) [IsMarkovKernel κ] (h : ∀ᵐ z ∂μ, ∀ᵐ x ∂(κ z).prod (κ z), x.1 = x.2) :
    ∃ g : Z → H, Measurable g ∧ ∀ᵐ z ∂μ, ∀ᵐ u ∂κ z, u = g z := by
  refine ⟨fun z ↦ ∫ u, u ∂κ z, (stronglyMeasurable_id.integral_kernel (κ := κ)).measurable, ?_⟩
  filter_upwards [h] with z hz
  obtain ⟨u₀, hu₀⟩ := (Measure.ae_ae_of_ae_prod hz).exists
  have hint : ∫ u, u ∂κ z = u₀ := by
    rw [integral_congr_ae (hu₀.mono fun u hu ↦ hu.symm), integral_const, probReal_univ, one_smul]
  filter_upwards [hu₀] with u hu
  rw [hint, hu]

end Latent

end CovarianceLoss.TransportRegion
