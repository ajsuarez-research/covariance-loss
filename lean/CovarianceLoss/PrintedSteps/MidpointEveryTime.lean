import CovarianceLoss.GaussianInterval.FeatureImages
import CovarianceLoss.PrintedSteps.MidpointRisk
import CovarianceLoss.ReverseRoute.NoLoss
import CovarianceLoss.WeakMeasurability




























namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal

universe u

section Suffix

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) (N : ℕ)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H}

 
theorem splice_zero_stepDeficit [MeasurableSingletonClass E] [CompleteSpace H] (ha : 0 ≤ a) (k : ℕ)
    (z : History (Fin N → E) E k) :
    (splice R N ha le_rfl zero_le_one).stepDeficit Φ N k z = 0 := by
  have hK (y : E) : ((splice R N ha le_rfl zero_le_one).futureSmoothing N k).sectR z y =
      Measure.dirac y := by
    refine (splicedSmoothing_apply R N 0 (Nat.le_add_right N k) (Fin.append z.1 z.2) y).trans ?_
    rw [sub_zero, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul, add_zero]
  simp only [HarmonicRule.stepDeficit, kernelLoss, hK, featureVariance, integral_dirac, sub_self,
    integral_zero]

variable [MeasurableSpace H] [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [BorelSpace H]
  [SecondCountableTopology H]

 
theorem identity_suffix_terminal (ha : 0 < a) (x : Fin N → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) :
    (continuation ((splice R N ha.le le_rfl zero_le_one).future N) x).map
        ((splice R N ha.le le_rfl zero_le_one).terminalFeature Φ N x) =
      (stickLaw (a + N) (by positivity) (R.opinion N x)).map
        (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E)) := by
  have hq : (splice R N ha.le le_rfl zero_le_one).opinion N = R.opinion N :=
    splice_opinion_of_le R N ha.le le_rfl zero_le_one le_rfl
  have h := ReverseRoute.map_terminalFeature_eq_stick N (splice R N ha.le le_rfl zero_le_one) ha x
    hΦ (by rwa [hq]) fun k => ae_of_all _ fun y => splice_zero_stepDeficit R N ha.le k _
  simp only [hq] at h
  exact h

variable {N}

 
theorem stickLaw_mem_class (x : Fin N → E) (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) :
    (stickLaw (a + N) (by positivity) (R.opinion N x)).map
      (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E)) ∈ continuationLaws R Φ N x :=
  ⟨splice R N ha.le le_rfl zero_le_one, fun _ h => splice_opinion_of_le R N ha.le _ _ h,
    fun _ h => splice_smoothing_of_lt R N ha.le _ _ h,
    (identity_suffix_terminal R N ha x hΦ hi).symm⟩

end Suffix

section Criterion

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  {N : ℕ} (x : Fin N → E)





theorem add_transport_le_iSup (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) {𝒦 : Set (Measure H)}
    (hd : Measure.dirac (∫ y, Φ y ∂(R.opinion N x)) ∈ 𝒦)
    (hs : (stickLaw (a + N) (by positivity) (R.opinion N x)).map
      (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E)) ∈ 𝒦)
    (ν : Measure H) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) +
        quadraticTransportSq ν (midpointLaw (a + N) (by positivity) (R.opinion N x) Φ) ≤
      ⨆ L ∈ 𝒦, quadraticTransportSq ν L := by
  have hs' : (0 : ℝ) < a + N := by positivity
  have hf : Measurable fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  have : IsProbabilityMeasure ((stickLaw (a + N) hs' (R.opinion N x)).map
      (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E))) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have h3 := quadraticTransportSq_dirac_add ν ((stickLaw (a + N) hs'
    (R.opinion N x)).map (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E)))
      (∫ y, Φ y ∂(R.opinion N x))
  rw [lintegral_stick_half_sq R x ha hΦ hi, ← midpointLaw_eq_map hs' _ hΦ] at h3
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [mul_add, add_comm, two_mul (⨆ L ∈ 𝒦, quadraticTransportSq ν L), ← h3]
  exact add_le_add (le_iSup₂_of_le _ hd le_rfl) (le_iSup₂_of_le _ hs le_rfl)




theorem iSup_transport_eq_iff_of_extremes (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) {𝒦 : Set (Measure H)}
    (hd : Measure.dirac (∫ y, Φ y ∂(R.opinion N x)) ∈ 𝒦)
    (hs : (stickLaw (a + N) (by positivity) (R.opinion N x)).map
      (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E)) ∈ 𝒦)
    (hK : 𝒦 ⊆ continuationLaws R Φ N x) (ν : Measure H) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) ≤
        ⨆ L ∈ 𝒦, quadraticTransportSq ν L ∧
      (⨆ L ∈ 𝒦, quadraticTransportSq ν L =
          ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) ↔
        ν = midpointLaw (a + N) (by positivity) (R.opinion N x) Φ) := by
  have h1 := add_transport_le_iSup R x ha hΦ hi hd hs ν
  refine ⟨le_self_add.trans h1, fun h => ?_, fun h => ?_⟩
  · rw [h] at h1
    have := isProbabilityMeasure_midpointLaw (by positivity : (0 : ℝ) < a + N) (R.opinion N x) hΦ
    refine eq_of_quadraticTransportSq_eq_zero (nonpos_iff_eq_zero.1 ?_)
    exact ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top (h1.trans (add_zero _).symm.le)
  · refine le_antisymm (iSup₂_le fun L hL => ?_) (le_self_add.trans h1)
    rw [h]
    exact transport_midpointLaw_le_of_mem R x ha hΦ hi (hK hL)



def refreshLaws (ha : 0 ≤ a) (Φ : E → H) (N : ℕ) (x : Fin N → E) : Set (Measure H) :=
  {L | ∃ (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1),
    L = (continuation ((splice R N ha h0 h1).future N) x).map
      ((splice R N ha h0 h1).terminalFeature Φ N x)}




theorem iSup_transport_eq_iff_refresh (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) (ν : Measure H) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) ≤
        ⨆ L ∈ refreshLaws R ha.le Φ N x, quadraticTransportSq ν L ∧
      (⨆ L ∈ refreshLaws R ha.le Φ N x, quadraticTransportSq ν L =
          ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) ↔
        ν = midpointLaw (a + N) (by positivity) (R.opinion N x) Φ) := by
  refine iSup_transport_eq_iff_of_extremes R x ha hΦ hi (𝒦 := refreshLaws R ha.le Φ N x)
    ⟨1, zero_le_one, le_rfl, (splice_one_terminal R N ha.le x).symm⟩
    ⟨0, le_rfl, zero_le_one, (identity_suffix_terminal R N ha x hΦ hi).symm⟩ ?_ ν
  rintro L ⟨u, h0, h1, rfl⟩
  exact ⟨splice R N ha.le h0 h1, fun _ h => splice_opinion_of_le R N ha.le _ _ h,
    fun _ h => splice_smoothing_of_lt R N ha.le _ _ h, rfl⟩

 
theorem iSup_transport_eq_iff_all (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) (ν : Measure H) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) ≤
        ⨆ L ∈ continuationLaws R Φ N x, quadraticTransportSq ν L ∧
      (⨆ L ∈ continuationLaws R Φ N x, quadraticTransportSq ν L =
          ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) ↔
        ν = midpointLaw (a + N) (by positivity) (R.opinion N x) Φ) :=
  iSup_transport_eq_iff_of_extremes R x ha hΦ hi (dirac_mem_continuationLaws R x ha.le)
    (stickLaw_mem_class R x ha hΦ hi) Set.Subset.rfl ν

omit [StandardBorelSpace E] [Nonempty E] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in


theorem half_radius_eq (ha : 0 < a) (hi : MemLp Φ 2 (R.opinion N x)) :
    ENNReal.ofReal (√(featureVariance (R.opinion N x) Φ / (a + N + 1)) / 2) =
      ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) ^ (1 / 2 : ℝ) := by
  have hv : 0 ≤ featureVariance (R.opinion N x) Φ := by
    rw [featureVariance_eq hi]
    exact integral_nonneg fun _ => sq_nonneg _
  have hp : (0 : ℝ) < a + N + 1 := by positivity
  have h : featureVariance (R.opinion N x) Φ / (4 * (a + N + 1)) =
      featureVariance (R.opinion N x) Φ / (a + N + 1) / 2 ^ 2 := by
    field_simp
    norm_num
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, h,
    Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)]



theorem iSup_wassersteinTwo_eq_iff_all (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) (ν : Measure H) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (√(featureVariance (R.opinion N x) Φ / (a + N + 1)) / 2) ≤
        ⨆ L ∈ continuationLaws R Φ N x, wassersteinTwo ν L ∧
      (⨆ L ∈ continuationLaws R Φ N x, wassersteinTwo ν L =
          ENNReal.ofReal (√(featureVariance (R.opinion N x) Φ / (a + N + 1)) / 2) ↔
        ν = midpointLaw (a + N) (by positivity) (R.opinion N x) Φ) := by
  obtain ⟨h1, h2⟩ := iSup_transport_eq_iff_all R x ha hΦ hi ν
  have h3 := iSup_wassersteinTwo_eq (continuationLaws R Φ N x) id ν
  simp only [id_eq] at h3
  rw [h3, half_radius_eq R x ha hi, ← h2]
  exact ⟨ENNReal.rpow_le_rpow h1 (by norm_num),
    (ENNReal.rpow_left_injective (by norm_num : (1 / 2 : ℝ) ≠ 0)).eq_iff⟩

end Criterion

section Measurability

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] {Φ : E → H}

 
theorem measurable_terminalLaw (hΦ : StronglyMeasurable Φ) (N : ℕ) :
    Measurable fun z : Fin N → E =>
      (continuation (R.future N) z).map (R.terminalFeature Φ N z) := by
  have hg : Measurable fun p : (Fin N → E) × (ℕ → E) => R.terminalFeature Φ N p.1 p.2 :=
    (R.stronglyMeasurable_terminalFeature_prod hΦ N).measurable
  have h1 (z : Fin N → E) : (continuation (R.future N) z).map (R.terminalFeature Φ N z) =
      ((Kernel.id ×ₖ continuationKernel (R.future N)).map
        fun p : (Fin N → E) × (ℕ → E) => R.terminalFeature Φ N p.1 p.2) z := by
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hg measurable_prodMk_left, continuationKernel_apply]
    rfl
  simp only [h1]
  exact Kernel.measurable _

variable [SecondCountableTopology H]

omit [InnerProductSpace ℝ H] in
 
theorem measurable_transport_of_measurable {S : Type*} [MeasurableSpace S] {μ ν : S → Measure H}
    (hμ : Measurable μ) (hν : Measurable ν) (hμ1 : ∀ s, IsProbabilityMeasure (μ s))
    (hν1 : ∀ s, IsProbabilityMeasure (ν s)) :
    Measurable fun s => quadraticTransportSq (μ s) (ν s) := by
  have h1 : Measurable fun s => (⟨μ s, hμ1 s⟩ : ProbabilityMeasure H) := hμ.subtype_mk
  have h2 : Measurable fun s => (⟨ν s, hν1 s⟩ : ProbabilityMeasure H) := hν.subtype_mk
  have h3 := (measurable_quadraticTransportSq_pair (H := H)).comp (h1.prodMk h2)
  exact h3



theorem measurable_cost (hΦ : StronglyMeasurable Φ) (N : ℕ) (ν : Kernel (Fin N → E) H)
    [IsMarkovKernel ν] :
    Measurable fun z => quadraticTransportSq (ν z)
      ((continuation (R.future N) z).map (R.terminalFeature Φ N z)) :=
  measurable_transport_of_measurable ν.measurable (measurable_terminalLaw R hΦ N)
    (fun _ => inferInstance) fun z => (Measure.isProbabilityMeasure_map_iff
      (R.stronglyMeasurable_terminalFeature hΦ N z).measurable.aemeasurable).2 inferInstance

end Measurability

section Expected

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  {n k : ℕ} (x : Fin n → E)

 
theorem add_lintegral_le_iSup_expectedCost_all (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (ν : Kernel (Fin (n + k) → E) H) [IsMarkovKernel ν] :
    (∫⁻ z, ENNReal.ofReal (featureVariance (R.opinion (n + k) z) Φ / (4 * (a + (n + k : ℕ) + 1)))
        ∂(historyLaw R n k x)) +
      (∫⁻ z, quadraticTransportSq (ν z) (midpointLaw (a + (n + k : ℕ)) (by positivity)
        (R.opinion (n + k) z) Φ) ∂(historyLaw R n k x)) ≤
      ⨆ R' ∈ continuationRules R (n + k), expectedCost R' Φ n k x ν := by
  rcases Nat.eq_zero_or_pos (n + k) with h | h
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h
    have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
    let _ : Unique (Fin (0 + 0) → E) := Pi.uniqueOfIsEmpty _
    obtain ⟨z, hz⟩ := (ae_memLp_opinion R (k := 0) x ha hΦ hi).exists
    rw [Unique.eq_default z] at hz
    simp only [expectedCost, lintegral_unique, measure_univ, mul_one]
    refine (add_transport_le_iSup R default ha hΦ hz (dirac_mem_continuationLaws R _ ha.le)
      (stickLaw_mem_class R _ ha hΦ hz) (ν default)).trans (iSup₂_le fun L hL => ?_)
    obtain ⟨R', h1, h2, rfl⟩ := hL
    exact le_iSup₂_of_le R' ⟨h1, h2⟩ le_rfl
  · exact add_lintegral_le_iSup_expectedCost R x ha h hΦ hi ν





theorem iSup_expectedCost_midpointKernel_all (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    ⨆ R' ∈ continuationRules R (n + k), expectedCost R' Φ n k x (midpointKernel R ha (n + k) Φ) =
        ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
          (4 * (a + (n + k : ℕ) + 1))) ∧
      ∀ (ν : Kernel (Fin (n + k) → E) H) [IsMarkovKernel ν],
        ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
          (4 * (a + (n + k : ℕ) + 1))) ≤
          ⨆ R' ∈ continuationRules R (n + k), expectedCost R' Φ n k x ν := by
  have h1 (ν : Kernel (Fin (n + k) → E) H) [IsMarkovKernel ν] :
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
          (4 * (a + (n + k : ℕ) + 1))) ≤
        ⨆ R' ∈ continuationRules R (n + k), expectedCost R' Φ n k x ν := by
    rw [← lintegral_value R x ha hΦ hi]
    exact le_self_add.trans (add_lintegral_le_iSup_expectedCost_all R x ha hΦ hi ν)
  have := isMarkovKernel_midpointKernel R ha (n + k) hΦ
  refine ⟨le_antisymm (iSup₂_le fun R' hR => ?_) (h1 _), fun ν _ => h1 ν⟩
  have h2 : (⇑(midpointKernel R ha (n + k) Φ) : (Fin (n + k) → E) → Measure H) =
      fun z => midpointLaw (a + (n + k : ℕ)) (by positivity) (R.opinion (n + k) z) Φ :=
    funext fun z => midpointKernel_apply R ha (n + k) hΦ z
  rw [← lintegral_value R x ha hΦ hi, h2]
  exact expectedCost_midpointLaw_le R x ha hΦ hi hR



theorem iSup_scaled_expectedCost_midpointKernel_all (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    ⨆ R' ∈ continuationRules R (n + k),
        n * expectedCost R' Φ n k x (midpointKernel R ha (n + k) Φ) =
      ENNReal.ofReal (n * (∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) := by
  simp only [← ENNReal.mul_iSup]
  rw [(iSup_expectedCost_midpointKernel_all R x ha hΦ hi).1, mul_div_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]



theorem ae_eq_midpointLaw_of_iSup_expectedCost (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (ν : Kernel (Fin (n + k) → E) H) [IsMarkovKernel ν]
    (h : ⨆ R' ∈ continuationRules R (n + k), expectedCost R' Φ n k x ν =
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1)))) :
    ∀ᵐ z ∂(historyLaw R n k x),
      ν z = midpointLaw (a + (n + k : ℕ)) (by positivity) (R.opinion (n + k) z) Φ := by
  have hs : (0 : ℝ) < a + (n + k : ℕ) := by positivity
  have hp (z : Fin (n + k) → E) :
      IsProbabilityMeasure (midpointLaw (a + (n + k : ℕ)) hs (R.opinion (n + k) z) Φ) :=
    isProbabilityMeasure_midpointLaw hs (R.opinion (n + k) z) hΦ
  have h1 := add_lintegral_le_iSup_expectedCost_all R x ha hΦ hi ν
  rw [h, lintegral_value R x ha hΦ hi] at h1
  have hm : Measurable fun z =>
      midpointLaw (a + (n + k : ℕ)) hs (R.opinion (n + k) z) Φ := by
    simp only [← midpointKernel_apply R ha (n + k) hΦ]
    exact Kernel.measurable _
  have h2 := (lintegral_eq_zero_iff (measurable_transport_of_measurable ν.measurable hm
    (fun _ => inferInstance) hp)).1 (nonpos_iff_eq_zero.1
      (ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top (h1.trans (add_zero _).symm.le)))
  filter_upwards [h2] with z hz
  exact eq_of_quadraticTransportSq_eq_zero hz

end Expected

end CovarianceLoss.PrintedSteps
