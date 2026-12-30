import CovarianceLoss.PrintedSteps.MidpointLaw
import CovarianceLoss.ShiftedCompletion










namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal

universe u

section Risk

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]

 
def continuationRules (N : ℕ) : Set (HarmonicRule E a) :=
  {R' | (∀ n ≤ N, R'.opinion n = R.opinion n) ∧ ∀ n < N, R'.smoothing n = R.smoothing n}

 
noncomputable def historyLaw (n k : ℕ) (x : Fin n → E) : Measure (Fin (n + k) → E) :=
  (continuation (R.future n) x).map (joinedHistory x k)

instance isProbabilityMeasure_historyLaw (n k : ℕ) (x : Fin n → E) :
    IsProbabilityMeasure (historyLaw R n k x) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_joinedHistory x k).aemeasurable).2 inferInstance



noncomputable def expectedCost (Φ : E → H) (n k : ℕ) (x : Fin n → E)
    (ν : (Fin (n + k) → E) → Measure H) : ℝ≥0∞ :=
  ∫⁻ z, quadraticTransportSq (ν z) ((continuation (R.future (n + k)) z).map
    (R.terminalFeature Φ (n + k) z)) ∂(historyLaw R n k x)

omit [MeasurableSpace H] in
 
theorem map_withStart_congr {𝒳 : Type u} [MeasurableSpace 𝒳]
    {q q' : (k : ℕ) → Kernel (History 𝒳 E k) E} [∀ k, IsMarkovKernel (q k)]
    [∀ k, IsMarkovKernel (q' k)] (h : 𝒳) (k : ℕ) (hq : ∀ j < k, q j = q' j) :
    (continuation q h).map (withStart h k) = (continuation q' h).map (withStart h k) := by
  induction k with
  | zero => rw [withStart_zero, withStart_zero]
  | succ k ih =>
    have hf : (withStart h (k + 1) : (ℕ → E) → _) = append ∘ (fun x ↦ (withStart h k x, x k)) :=
      funext (withStart_succ h k)
    have hm : Measurable fun x : ℕ → E => (withStart h k x, x k) :=
      (measurable_withStart h k).prodMk (measurable_pi_apply k)
    rw [hf, ← Measure.map_map measurable_append hm, ← Measure.map_map measurable_append hm,
      (continuation_draw q h k).map_eq, (continuation_draw q' h k).map_eq,
      ih fun j hj => hq j (hj.trans k.lt_succ_self), hq k k.lt_succ_self]

variable {Φ : E → H} {n k : ℕ} (x : Fin n → E)

 
theorem historyLaw_congr {R' : HarmonicRule E a} (h : R' ∈ continuationRules R (n + k)) :
    historyLaw R' n k x = historyLaw R n k x := by
  have h1 : (joinedHistory x k : (ℕ → E) → Fin (n + k) → E) =
      (fun z : History (Fin n → E) E k => Fin.append z.1 z.2) ∘ withStart x k := rfl
  have h2 := map_withStart_congr (q := R'.future n) (q' := R.future n) x k fun j hj => by
    rw [HarmonicRule.future, HarmonicRule.future, h.1 (n + j) (Nat.add_le_add_left hj.le n)]
  rw [historyLaw, historyLaw, h1,
    ← Measure.map_map (measurable_fin_append n k) (measurable_withStart x k),
    ← Measure.map_map (measurable_fin_append n k) (measurable_withStart x k), h2]

theorem mem_continuationLaws_of_rule {R' : HarmonicRule E a} {N : ℕ}
    (h : R' ∈ continuationRules R N) (z : Fin N → E) :
    (continuation (R'.future N) z).map (R'.terminalFeature Φ N z) ∈ continuationLaws R Φ N z :=
  ⟨R', h.1, h.2, rfl⟩

variable [StandardBorelSpace E] [Nonempty E]

 
theorem opinion_comp_historyLaw (ha : 0 < a) :
    R.opinion (n + k) ∘ₘ historyLaw R n k x = R.opinion n x := by
  rw [← R.continuation_forecast_mixture ha n x k]
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _),
    historyLaw, lintegral_map (Kernel.measurable_coe _ hA) (measurable_joinedHistory x k),
    lintegral_map (Kernel.measurable_coe _ hA) (measurable_withStart x k)]
  rfl

variable [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [InnerProductSpace ℝ H] [MeasurableSpace H] [CompleteSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
 
theorem ae_memLp_opinion (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    ∀ᵐ z ∂(historyLaw R n k x), MemLp Φ 2 (R.opinion (n + k) z) := by
  have he : MemLp Φ 2 (R.opinion (n + k) ∘ₘ historyLaw R n k x) := by
    rwa [opinion_comp_historyLaw R x ha]
  filter_upwards [Measure.ae_integrable_of_integrable_comp he.norm.integrable_sq] with z hz
  exact (memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2 hz



theorem expectedCost_midpointLaw_le (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) {R' : HarmonicRule E a}
    (h : R' ∈ continuationRules R (n + k)) :
    expectedCost R' Φ n k x (fun z => midpointLaw (a + (n + k : ℕ)) (by positivity)
        (R.opinion (n + k) z) Φ) ≤
      ∫⁻ z, ENNReal.ofReal (featureVariance (R.opinion (n + k) z) Φ / (4 * (a + (n + k : ℕ) + 1)))
        ∂(historyLaw R n k x) := by
  rw [expectedCost, historyLaw_congr R x h]
  exact lintegral_mono_ae ((ae_memLp_opinion R x ha hΦ hi).mono fun z hz =>
    transport_midpointLaw_le_of_mem R z ha hΦ hz (mem_continuationLaws_of_rule R h z))

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem lintegral_value (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    ∫⁻ z, ENNReal.ofReal (featureVariance (R.opinion (n + k) z) Φ / (4 * (a + (n + k : ℕ) + 1)))
        ∂(historyLaw R n k x) =
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) := by
  have hv := (mixture_featureVariance (opinion_comp_historyLaw R (k := k) x ha) hi).2.1
  have hp : (0 : ℝ) < a + (n + k : ℕ) + 1 := by positivity
  rw [← integral_div]
  refine (ofReal_integral_eq_lintegral_ofReal (hv.div_const _) ?_).symm
  filter_upwards [ae_memLp_opinion R (k := k) x ha hΦ hi] with z hz
  refine div_nonneg ?_ (by positivity)
  rw [featureVariance_eq hz]
  exact integral_nonneg fun _ => sq_nonneg _

 
theorem add_lintegral_le_iSup_expectedCost (ha : 0 < a) (hN : 0 < n + k)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
    (ν : Kernel (Fin (n + k) → E) H) [IsMarkovKernel ν] :
    (∫⁻ z, ENNReal.ofReal (featureVariance (R.opinion (n + k) z) Φ / (4 * (a + (n + k : ℕ) + 1)))
        ∂(historyLaw R n k x)) +
      (∫⁻ z, quadraticTransportSq (ν z) (midpointLaw (a + (n + k : ℕ)) (by positivity)
        (R.opinion (n + k) z) Φ) ∂(historyLaw R n k x)) ≤
      ⨆ R' ∈ continuationRules R (n + k), expectedCost R' Φ n k x ν := by
  set P := historyLaw R n k x with hP
  set S := ⨆ R' ∈ continuationRules R (n + k), expectedCost R' Φ n k x ν with hS
  have hs : (0 : ℝ) < a + (n + k : ℕ) := by positivity
  have hae : ∀ᵐ z ∂P, MemLp Φ 2 (R.opinion (n + k) z) := ae_memLp_opinion R x ha hΦ hi
  have hm : Measurable fun z => ∫ y, Φ y ∂(R.opinion (n + k) z) := (hΦ.integral_kernel).measurable
  have hf : Measurable fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  let D : (Fin (n + k) → E) → Measure H := fun z =>
    (stickLaw (a + (n + k : ℕ)) hs (R.opinion (n + k) z)).map
      (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E))
  let f : (Fin (n + k) → E) → ℝ≥0∞ := fun z => ∫⁻ y, edist y (∫ u, Φ u ∂(R.opinion (n + k) z)) ^ 2
    ∂(ν z)
  have hfm : Measurable f := by
    have h : Measurable fun w : (Fin (n + k) → E) × H =>
        edist w.2 (∫ u, Φ u ∂(R.opinion (n + k) w.1)) ^ 2 :=
      (measurable_snd.edist (hm.comp measurable_fst)).pow_const 2
    exact h.lintegral_kernel_prod_right'
  have h1 : ∫⁻ z, f z ∂P ≤ S := by
    have h : splice R (n + k) ha.le zero_le_one le_rfl ∈ continuationRules R (n + k) :=
      ⟨fun _ h => splice_opinion_of_le R _ ha.le _ _ h,
        fun _ h => splice_smoothing_of_lt R _ ha.le _ _ h⟩
    refine le_iSup₂_of_le _ h (le_of_eq ?_)
    rw [expectedCost, historyLaw_congr R x h]
    refine lintegral_congr fun z => ?_
    rw [splice_one_terminal, quadraticTransportSq_dirac]
  have h2 : ∫⁻ z, quadraticTransportSq (ν z) (D z) ∂P ≤ S := by
    have h : splice R (n + k) ha.le le_rfl zero_le_one ∈ continuationRules R (n + k) :=
      ⟨fun _ h => splice_opinion_of_le R _ ha.le _ _ h,
        fun _ h => splice_smoothing_of_lt R _ ha.le _ _ h⟩
    refine le_iSup₂_of_le _ h (le_of_eq ?_)
    rw [expectedCost, historyLaw_congr R x h]
    refine lintegral_congr_ae (hae.mono fun z hz => ?_)
    simp only [splice_zero_terminal R (n + k) ha hN z hΦ hz, D]
  have hr : AEMeasurable (fun z => 2 * ENNReal.ofReal
      (featureVariance (R.opinion (n + k) z) Φ / (4 * (a + (n + k : ℕ) + 1)))) P :=
    (((mixture_featureVariance (opinion_comp_historyLaw R (k := k) x ha) hi).2.1.div_const
      _).aestronglyMeasurable.aemeasurable.ennreal_ofReal).const_mul 2
  have key : ∀ᵐ z ∂P, f z + quadraticTransportSq (ν z) (D z) =
      2 * quadraticTransportSq (ν z) (midpointLaw (a + (n + k : ℕ)) hs (R.opinion (n + k) z) Φ) +
        2 * ENNReal.ofReal
          (featureVariance (R.opinion (n + k) z) Φ / (4 * (a + (n + k : ℕ) + 1))) := by
    refine hae.mono fun z hz => ?_
    have : IsProbabilityMeasure (D z) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
    have h3 := quadraticTransportSq_dirac_add (ν z) (D z) (∫ u, Φ u ∂(R.opinion (n + k) z))
    have hh : Measurable fun y : H => (1 / 2 : ℝ) • (∫ u, Φ u ∂(R.opinion (n + k) z) + y) := by
      fun_prop
    rw [lintegral_stick_half_sq R z ha hΦ hz, Measure.map_map hh hf,
      quadraticTransportSq_dirac] at h3
    exact h3
  have h4 := lintegral_congr_ae key
  rw [lintegral_add_left hfm, lintegral_add_right' _ hr,
    lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
    lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top] at h4
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [mul_add, add_comm, two_mul S, ← h4]
  exact add_le_add h1 h2

 
noncomputable def midpointKernel (ha : 0 < a) (N : ℕ) (Φ : E → H) : Kernel (Fin N → E) H :=
  (Kernel.id ×ₖ stickKernel (a + N) (by positivity) (R.opinion N)).map
    (fun w => (1 / 2 : ℝ) • (∫ y, Φ y ∂(R.opinion N w.1) + ∫ y, Φ y ∂(w.2 : Measure E)))

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
theorem measurable_midpoint (N : ℕ) (hΦ : StronglyMeasurable Φ) :
    Measurable fun w : (Fin N → E) × ProbabilityMeasure E =>
      (1 / 2 : ℝ) • (∫ y, Φ y ∂(R.opinion N w.1) + ∫ y, Φ y ∂(w.2 : Measure E)) :=
  (((hΦ.integral_kernel (κ := R.opinion N)).measurable.comp measurable_fst).add
    ((hΦ.integral_kernel (κ := evaluation E)).measurable.comp measurable_snd)).const_smul _

omit [CompleteSpace H] in
theorem midpointKernel_apply (ha : 0 < a) (N : ℕ) (hΦ : StronglyMeasurable Φ) (z : Fin N → E) :
    midpointKernel R ha N Φ z = midpointLaw (a + N) (by positivity) (R.opinion N z) Φ := by
  rw [midpointKernel, Kernel.map_apply _ (measurable_midpoint R N hΦ), Kernel.prod_apply,
    Kernel.id_apply, stickKernel_apply, Measure.dirac_prod,
    Measure.map_map (measurable_midpoint R N hΦ) measurable_prodMk_left]
  rfl

omit [CompleteSpace H] in
theorem isMarkovKernel_midpointKernel (ha : 0 < a) (N : ℕ) (hΦ : StronglyMeasurable Φ) :
    IsMarkovKernel (midpointKernel R ha N Φ) :=
  Kernel.IsMarkovKernel.map _ (measurable_midpoint R N hΦ)





theorem iSup_expectedCost_midpointKernel (ha : 0 < a) (hN : 0 < n + k)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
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
    exact le_self_add.trans (add_lintegral_le_iSup_expectedCost R x ha hN hΦ hi ν)
  refine ⟨le_antisymm (iSup₂_le fun R' hR => ?_) ?_, fun ν _ => h1 ν⟩
  · have h2 : (⇑(midpointKernel R ha (n + k) Φ) : (Fin (n + k) → E) → Measure H) =
        fun z => midpointLaw (a + (n + k : ℕ)) (by positivity) (R.opinion (n + k) z) Φ :=
      funext fun z => midpointKernel_apply R ha (n + k) hΦ z
    rw [← lintegral_value R x ha hΦ hi, h2]
    exact expectedCost_midpointLaw_le R x ha hΦ hi hR
  · have := isMarkovKernel_midpointKernel R ha (n + k) hΦ
    exact h1 _

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
 
theorem lintegral_scaled_cost (hn : 0 < n) (ν : (Fin (n + k) → E) → Measure H) (c : H) :
    ∫⁻ z, quadraticTransportSq ((ν z).map fun u => √(n : ℝ) • (u - c))
        (((continuation (R.future (n + k)) z).map (R.terminalFeature Φ (n + k) z)).map
          fun u => √(n : ℝ) • (u - c)) ∂(historyLaw R n k x) =
      n * expectedCost R Φ n k x ν := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ENNReal.ofReal (√(n : ℝ) ^ 2) = n := by
    rw [Real.sq_sqrt hn'.le, ENNReal.ofReal_natCast]
  simp only [quadraticTransportSq_rescale _ _ (Real.sqrt_ne_zero'.2 hn') c, h]
  rw [expectedCost, lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]



theorem iSup_scaled_expectedCost_midpointKernel (ha : 0 < a) (hN : 0 < n + k)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    ⨆ R' ∈ continuationRules R (n + k),
        n * expectedCost R' Φ n k x (midpointKernel R ha (n + k) Φ) =
      ENNReal.ofReal (n * (∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) := by
  simp only [← ENNReal.mul_iSup]
  rw [(iSup_expectedCost_midpointKernel R x ha hN hΦ hi).1, mul_div_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

end Risk

end CovarianceLoss.PrintedSteps
