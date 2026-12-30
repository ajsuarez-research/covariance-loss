import CovarianceLoss.GaussianInterval.TerminalLawConvergence
import CovarianceLoss.GaussianInterval.FeatureImages
import CovarianceLoss.GaussianInterval.PooledCriterion
import CovarianceLoss.GaussianInterval.RuleCompactness
import CovarianceLoss.HilbertProjections
import CovarianceLoss.TransportRegion.Triangle






















namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open CovarianceLoss.TransportRegion CovarianceLoss.PrintedSteps
open scoped ENNReal NNReal RealInnerProductSpace

universe u v

variable {E : Type u} [MeasurableSpace E] [Fintype E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

section Compactness

variable (Φ : E → H)

 
theorem ae_terminalFeature_mem_convexHull (ha : 0 < a) (T : HarmonicRule E a) (n : ℕ)
    (x : Fin n → E) : ∀ᵐ y ∂(continuation (T.future n) x),
      T.terminalFeature Φ n x y ∈ convexHull ℝ (Set.range Φ) := by
  have hcl : IsClosed (convexHull ℝ (Set.range Φ)) := (Set.finite_range Φ).isClosed_convexHull ℝ
  filter_upwards [T.tendsto_terminalFeature ha n x (.of_discrete : StronglyMeasurable Φ)
    Integrable.of_finite] with y hy
  refine hcl.mem_of_tendsto hy (Eventually.of_forall fun k => ?_)
  exact (convex_convexHull ℝ _).integral_mem hcl
    (ae_of_all _ fun e => subset_convexHull ℝ _ ⟨e, rfl⟩) Integrable.of_finite

theorem terminalFeatureLaw_compl_convexHull (ha : 0 < a) (T : HarmonicRule E a) (n : ℕ)
    (x : Fin n → E) :
    (terminalFeatureLaw Φ T n x : Measure H) (convexHull ℝ (Set.range Φ))ᶜ = 0 := by
  have hcl : IsClosed (convexHull ℝ (Set.range Φ)) := (Set.finite_range Φ).isClosed_convexHull ℝ
  exact mem_ae_iff.1 ((ae_map_iff
    (T.stronglyMeasurable_terminalFeature .of_discrete n x).measurable.aemeasurable
    hcl.measurableSet).2 (ae_terminalFeature_mem_convexHull Φ ha T n x))



theorem TendsRows.tendsto_terminalFeatureLaw_real {R : ℕ → HarmonicRule E a} {S : HarmonicRule E a}
    (h : TendsRows R S) (ha : 0 < a) (f : E → ℝ) {N : ℕ} (hN : 0 < N)
    (hR : ∀ j, (R j).opinion N = S.opinion N) (z : Fin N → E) :
    Tendsto (fun j => terminalFeatureLaw f (R j) N z) atTop (𝓝 (terminalFeatureLaw f S N z)) := by
  have _ := hN
  have _ := hR
  exact h.tendsto_terminalLaw ha f N z

 
theorem TendsRows.tendsto_terminalFeatureLaw {R : ℕ → HarmonicRule E a} {S : HarmonicRule E a}
    (h : TendsRows R S) (ha : 0 < a) {N : ℕ} (hN : 0 < N)
    (hR : ∀ j, (R j).opinion N = S.opinion N) (z : Fin N → E) :
    Tendsto (fun j => terminalFeatureLaw Φ (R j) N z) atTop (𝓝 (terminalFeatureLaw Φ S N z)) := by
  have _ := hN
  have _ := hR
  exact h.tendsto_terminalLaw ha Φ N z



theorem TendsRows.tendsto_transport_terminal {R : ℕ → HarmonicRule E a} {S : HarmonicRule E a}
    (h : TendsRows R S) (ha : 0 < a) {n k : ℕ} (hN : 0 < n + k)
    (hR : ∀ j, R j ∈ continuationRules S (n + k)) (x : Fin n → E) :
    Tendsto (fun j => quadraticTransportSq (terminalFeatureLaw Φ (R j) n x : Measure H)
      (terminalFeatureLaw Φ S n x : Measure H)) atTop (𝓝 0) := by
  have _ := hN
  have _ := hR
  have hweak := h.tendsto_terminalLaw ha Φ n x
  obtain ⟨C, hC⟩ := ((Set.finite_range Φ).isCompact_convexHull ℝ).isBounded.exists_norm_le
  refine tendsto_quadraticTransportSq_of_fourth (K := (C ^ 4).toNNReal) hweak fun j => ?_
  have h1 : ∀ᵐ u ∂(terminalFeatureLaw Φ (R j) n x : Measure H), u ∈ convexHull ℝ (Set.range Φ) :=
    mem_ae_iff.2 (terminalFeatureLaw_compl_convexHull Φ ha (R j) n x)
  refine (lintegral_mono_ae (h1.mono fun u hu => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg u) (hC u hu) 4))).trans ?_
  rw [lintegral_const, measure_univ, mul_one]
  rfl





theorem iSup_terminal_transport_lt (ha : 0 < a) (R₀ : HarmonicRule E a) {n k : ℕ} (hN : 0 < n + k)
    (x : Fin n → E) (ν : Measure H) {c : ℝ≥0∞}
    (hc : ∀ T ∈ continuationRules R₀ (n + k),
      quadraticTransportSq ν ((continuation (T.future n) x).map (T.terminalFeature Φ n x)) < c) :
    ⨆ T ∈ continuationRules R₀ (n + k),
      quadraticTransportSq ν ((continuation (T.future n) x).map (T.terminalFeature Φ n x)) < c := by
  let W (T : HarmonicRule E a) : ℝ≥0∞ :=
    quadraticTransportSq ν ((continuation (T.future n) x).map (T.terminalFeature Φ n x))
  have hne : (W '' continuationRules R₀ (n + k)).Nonempty :=
    ⟨_, R₀, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_tendsto_sSup hne (OrderTop.bddAbove _)
  choose T hT hTu using hu'
  obtain ⟨S, φ, hφ, hS⟩ := exists_subseq_tendsRows ha.le T
  have hSm : S ∈ continuationRules R₀ (n + k) :=
    TendsRows.prefix_closed R₀ (n + k) _ S (fun j => hT (φ j)) hS
  have hTS (j : ℕ) : T (φ j) ∈ continuationRules S (n + k) :=
    ⟨fun m hm => ((hT (φ j)).1 m hm).trans (hSm.1 m hm).symm,
      fun m hm => ((hT (φ j)).2 m hm).trans (hSm.2 m hm).symm⟩
  have h1 : Tendsto (fun j => W (T (φ j))) atTop (𝓝 (sSup (W '' continuationRules R₀ (n + k)))) :=
    (hu.comp hφ.tendsto_atTop).congr fun j => (hTu (φ j)).symm
  have h2 := hS.tendsto_transport_terminal Φ ha hN hTS x
  have hroot : Continuous fun t : ℝ≥0∞ => t ^ (2 : ℝ)⁻¹ := ENNReal.continuous_rpow_const
  have h3 (j : ℕ) : W (T (φ j)) ^ (2 : ℝ)⁻¹ ≤ W S ^ (2 : ℝ)⁻¹ +
      quadraticTransportSq (terminalFeatureLaw Φ (T (φ j)) n x : Measure H)
        (terminalFeatureLaw Φ S n x : Measure H) ^ (2 : ℝ)⁻¹ := by
    rw [TransportRegion.quadraticTransportSq_comm (terminalFeatureLaw Φ (T (φ j)) n x : Measure H)]
    exact quadraticTransportSq_triangle _ _ _
  have h4 := ((hroot.tendsto _).comp h2).const_add (W S ^ (2 : ℝ)⁻¹)
  rw [ENNReal.zero_rpow_of_pos (by norm_num), add_zero] at h4
  have h5 := le_of_tendsto_of_tendsto' ((hroot.tendsto _).comp h1) h4 h3
  have h6 := (ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)⁻¹) (by norm_num)).1 h5
  have h7 : ⨆ T ∈ continuationRules R₀ (n + k), W T = sSup (W '' continuationRules R₀ (n + k)) :=
    sSup_image.symm
  exact (h7.trans_le h6).trans_lt (hc S hSm)

end Compactness

section Criterion

variable (R : HarmonicRule E a) (ha : 0 < a) (Φ : E → H) {n k : ℕ} (x : Fin n → E)





theorem iSup_pooled_transport_lt_iff (hN : 1 ≤ n + k) :
    ⨆ R' ∈ continuationRules R (n + k),
        quadraticTransportSq (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x)
          ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) <
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) ↔
    ¬ ∀ᵐ z ∂(historyLaw R n k x),
      ∫ y, Φ y ∂(R.opinion (n + k) z) = ∫ y, Φ y ∂(R.opinion n x) := by
  have hΦ : StronglyMeasurable Φ := .of_discrete
  obtain ⟨B, hB⟩ : ∃ B, ∀ e, ‖Φ e‖ ≤ B := by
    obtain ⟨C, hC⟩ := (Set.finite_range fun e => ‖Φ e‖).bddAbove
    exact ⟨C, fun e => hC ⟨e, rfl⟩⟩
  constructor
  · intro h hm
    exact h.ne (R.pooled_minimax_of_mean_eq ha x hN hΦ .of_discrete hm).1
  · intro hm
    refine iSup_terminal_transport_lt Φ ha R hN x _ fun T hT => ?_
    refine lt_of_le_of_ne (R.pooled_transport_le ha x hΦ .of_discrete hT) fun h => hm ?_
    exact (R.exists_pooled_transport_eq_iff ha x hN hΦ hB).1 ⟨T, hT, h⟩

include ha in




theorem pooled_minimax_eq_iff (hN : 1 ≤ n + k) :
    ⨅ (ν : Measure H) (_ : IsProbabilityMeasure ν), ⨆ R' ∈ continuationRules R (n + k),
        quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) =
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) ↔
    ∀ᵐ z ∂(historyLaw R n k x),
      ∫ y, Φ y ∂(R.opinion (n + k) z) = ∫ y, Φ y ∂(R.opinion n x) := by
  have hΦ : StronglyMeasurable Φ := .of_discrete
  constructor
  · intro h
    by_contra hm
    have hk := isMarkovKernel_midpointKernel R ha (n + k) hΦ
    have hp : IsProbabilityMeasure (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x) :=
      inferInstance
    exact ((iInf₂_le _ hp).trans_lt ((R.iSup_pooled_transport_lt_iff ha Φ x hN).2 hm)).ne h
  · exact fun hm => (R.pooled_minimax_of_mean_eq ha x hN hΦ .of_discrete hm).2.1

include ha in



theorem pooled_minimax_lt_iff (hN : 1 ≤ n + k) :
    ⨅ (ν : Measure H) (_ : IsProbabilityMeasure ν), ⨆ R' ∈ continuationRules R (n + k),
        quadraticTransportSq ν ((continuation (R'.future n) x).map (R'.terminalFeature Φ n x)) <
      ⨅ (κ : Kernel (Fin (n + k) → E) H) (_ : IsMarkovKernel κ),
        ⨆ R' ∈ continuationRules R (n + k), expectedCost R' Φ n k x κ ↔
    ¬ ∀ᵐ z ∂(historyLaw R n k x),
      ∫ y, Φ y ∂(R.opinion (n + k) z) = ∫ y, Φ y ∂(R.opinion n x) := by
  have hΦ : StronglyMeasurable Φ := .of_discrete
  have hk := isMarkovKernel_midpointKernel R ha (n + k) hΦ
  have hp : IsProbabilityMeasure (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x) :=
    inferInstance
  have h1 := iSup_expectedCost_midpointKernel R (k := k) x ha hN hΦ (.of_discrete)
  have h2 : ⨅ (κ : Kernel (Fin (n + k) → E) H) (_ : IsMarkovKernel κ),
      ⨆ R' ∈ continuationRules R (n + k), expectedCost R' Φ n k x κ =
        ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
          (4 * (a + (n + k : ℕ) + 1))) :=
    le_antisymm ((iInf₂_le _ hk).trans h1.1.le) (le_iInf fun κ => le_iInf fun _ => h1.2 κ)
  rw [h2]
  constructor
  · exact fun h hm => h.ne ((R.pooled_minimax_eq_iff ha Φ x hN).2 hm)
  · exact fun hm => (iInf₂_le _ hp).trans_lt ((R.iSup_pooled_transport_lt_iff ha Φ x hN).2 hm)

end Criterion

end CovarianceLoss.GaussianInterval.HarmonicRule
