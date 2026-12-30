import CovarianceLoss.PrintedSteps.MidpointTransport
import CovarianceLoss.PrintedSteps.SplicedRule











namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval
open scoped ENNReal

universe u

section Class

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]



def continuationLaws (Φ : E → H) (N : ℕ) (x : Fin N → E) : Set (Measure H) :=
  {L | ∃ R' : HarmonicRule E a, (∀ n ≤ N, R'.opinion n = R.opinion n) ∧
    (∀ n < N, R'.smoothing n = R.smoothing n) ∧
      L = (continuation (R'.future N) x).map (R'.terminalFeature Φ N x)}

variable {Φ : E → H} {N : ℕ} (x : Fin N → E)

 
theorem dirac_mem_continuationLaws (ha : 0 ≤ a) :
    Measure.dirac (∫ y, Φ y ∂(R.opinion N x)) ∈ continuationLaws R Φ N x :=
  ⟨splice R N ha zero_le_one le_rfl, fun _ h => splice_opinion_of_le R N ha _ _ h,
    fun _ h => splice_smoothing_of_lt R N ha _ _ h, (splice_one_terminal R N ha x).symm⟩

variable [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [BorelSpace H]
  [SecondCountableTopology H]

 
theorem stickLaw_mem_continuationLaws (ha : 0 < a) (hN : 0 < N) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) :
    (stickLaw (a + N) (by positivity) (R.opinion N x)).map
      (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E)) ∈ continuationLaws R Φ N x :=
  ⟨splice R N ha.le le_rfl zero_le_one, fun _ h => splice_opinion_of_le R N ha.le _ _ h,
    fun _ h => splice_smoothing_of_lt R N ha.le _ _ h,
    (splice_zero_terminal R N ha hN x hΦ hi).symm⟩



theorem transport_midpointLaw_le_of_mem (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) {L : Measure H} (hL : L ∈ continuationLaws R Φ N x) :
    quadraticTransportSq (midpointLaw (a + N) (by positivity) (R.opinion N x) Φ) L ≤
      ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) := by
  obtain ⟨R', h1, -, rfl⟩ := hL
  have h2 := quadraticTransportSq_midpointLaw_le R' ha N x hΦ (by rwa [h1 N le_rfl])
  simp only [h1 N le_rfl] at h2
  exact h2

 
theorem lintegral_stick_half_sq (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) :
    ∫⁻ y, ENNReal.ofReal (1 / 2 * ‖y - ∫ z, Φ z ∂(R.opinion N x)‖ ^ 2)
        ∂((stickLaw (a + N) (by positivity) (R.opinion N x)).map
          (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E))) =
      2 * ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) := by
  obtain ⟨Ω, m, m₀, μ, V, hm, hμ, hV, -, h2, h3⟩ := exists_terminal_coupling R ha N x hΦ hi
  have h4 := h2 id measurable_id
  simp only [Function.id_comp] at h4
  have hB : Measurable fun y : H =>
      ENNReal.ofReal (1 / 2 * ‖y - ∫ z, Φ z ∂(R.opinion N x)‖ ^ 2) := by fun_prop
  have h5 : Integrable
      (fun ω => 1 / 2 * ‖V ω - ∫ z, Φ z ∂(R.opinion N x)‖ ^ 2) μ :=
    (hV.sub (memLp_const _)).norm.integrable_sq.const_mul _
  rw [h4, lintegral_map' hB.aemeasurable hV.aestronglyMeasurable.aemeasurable,
    ← ofReal_integral_eq_lintegral_ofReal h5 (ae_of_all _ fun ω => by positivity),
    integral_const_mul, h3, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  have hp : (0 : ℝ) < a + N + 1 := by positivity
  field_simp
  ring



theorem add_transport_midpointLaw_le (ha : 0 < a) (hN : 0 < N) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) (ν : Measure H) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) +
        quadraticTransportSq ν (midpointLaw (a + N) (by positivity) (R.opinion N x) Φ) ≤
      ⨆ L ∈ continuationLaws R Φ N x, quadraticTransportSq ν L := by
  set S := ⨆ L ∈ continuationLaws R Φ N x, quadraticTransportSq ν L with hS
  set m := ∫ z, Φ z ∂(R.opinion N x) with hm
  have hf : Measurable fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E) :=
    (hΦ.integral_kernel (κ := ⟨fun p : ProbabilityMeasure E => (p : Measure E),
      measurable_subtypeVal⟩)).measurable
  have h1 : quadraticTransportSq ν (Measure.dirac m) ≤ S :=
    le_iSup₂_of_le _ (dirac_mem_continuationLaws R x ha.le) le_rfl
  have hs : (0 : ℝ) < a + N := by positivity
  have h2 : quadraticTransportSq ν ((stickLaw (a + N) hs (R.opinion N x)).map
      (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E))) ≤ S :=
    le_iSup₂_of_le _ (stickLaw_mem_continuationLaws R x ha hN hΦ hi) le_rfl
  have : IsProbabilityMeasure ((stickLaw (a + N) hs (R.opinion N x)).map
      (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E))) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have h3 := quadraticTransportSq_dirac_add ν ((stickLaw (a + N) hs
    (R.opinion N x)).map (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E))) m
  have hh : Measurable fun y : H => (1 / 2 : ℝ) • (m + y) := by fun_prop
  rw [lintegral_stick_half_sq R x ha hΦ hi, Measure.map_map hh hf] at h3
  have h4 : 2 * (ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) +
      quadraticTransportSq ν (midpointLaw (a + N) (by positivity) (R.opinion N x) Φ)) ≤ 2 * S := by
    rw [mul_add, add_comm, two_mul S]
    exact h3.symm.le.trans (add_le_add h1 h2)
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h4




theorem iSup_transport_eq_iff (ha : 0 < a) (hN : 0 < N) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) (ν : Measure H) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) ≤
        ⨆ L ∈ continuationLaws R Φ N x, quadraticTransportSq ν L ∧
      (⨆ L ∈ continuationLaws R Φ N x, quadraticTransportSq ν L =
          ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) ↔
        ν = midpointLaw (a + N) (by positivity) (R.opinion N x) Φ) := by
  have h1 := add_transport_midpointLaw_le R x ha hN hΦ hi ν
  refine ⟨le_self_add.trans h1, fun h => ?_, fun h => ?_⟩
  · rw [h] at h1
    have hf : Measurable fun p : ProbabilityMeasure E =>
        (1 / 2 : ℝ) • (∫ y, Φ y ∂(R.opinion N x) + ∫ y, Φ y ∂(p : Measure E)) :=
      ((measurable_const.add (hΦ.integral_kernel (κ := ⟨fun p : ProbabilityMeasure E =>
        (p : Measure E), measurable_subtypeVal⟩)).measurable)).const_smul _
    have : IsProbabilityMeasure (midpointLaw (a + N) (by positivity) (R.opinion N x) Φ) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
    refine eq_of_quadraticTransportSq_eq_zero (nonpos_iff_eq_zero.1 ?_)
    exact ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top (h1.trans (add_zero _).symm.le)
  · refine le_antisymm (iSup₂_le fun L hL => ?_) (le_self_add.trans h1)
    rw [h]
    exact transport_midpointLaw_le_of_mem R x ha hΦ hi hL

omit [InnerProductSpace ℝ H] [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem iSup_wassersteinTwo_eq {ι : Type*} (S : Set ι) (f : ι → Measure H) (ν : Measure H) :
    ⨆ i ∈ S, wassersteinTwo ν (f i) = (⨆ i ∈ S, quadraticTransportSq ν (f i)) ^ (1 / 2 : ℝ) := by
  have h := (ENNReal.orderIsoRpow (1 / 2 : ℝ) (by norm_num)).map_iSup₂
    fun i (_ : i ∈ S) => quadraticTransportSq ν (f i)
  simp only [ENNReal.orderIsoRpow_apply] at h
  exact h.symm




theorem iSup_wassersteinTwo_eq_iff (ha : 0 < a) (hN : 0 < N) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) (ν : Measure H) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (√(featureVariance (R.opinion N x) Φ / (a + N + 1)) / 2) ≤
        ⨆ L ∈ continuationLaws R Φ N x, wassersteinTwo ν L ∧
      (⨆ L ∈ continuationLaws R Φ N x, wassersteinTwo ν L =
          ENNReal.ofReal (√(featureVariance (R.opinion N x) Φ / (a + N + 1)) / 2) ↔
        ν = midpointLaw (a + N) (by positivity) (R.opinion N x) Φ) := by
  have hv : 0 ≤ featureVariance (R.opinion N x) Φ := by
    rw [featureVariance_eq hi]
    exact integral_nonneg fun _ => sq_nonneg _
  have hr : ENNReal.ofReal (√(featureVariance (R.opinion N x) Φ / (a + N + 1)) / 2) =
      ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
    congr 1
    have h4 : featureVariance (R.opinion N x) Φ / (4 * (a + N + 1)) =
        featureVariance (R.opinion N x) Φ / (a + N + 1) / 2 ^ 2 := by
      have hp : (0 : ℝ) < a + N + 1 := by positivity
      field_simp
      norm_num
    rw [h4, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)]
  obtain ⟨h1, h2⟩ := iSup_transport_eq_iff R x ha hN hΦ hi ν
  have h3 := iSup_wassersteinTwo_eq (continuationLaws R Φ N x) id ν
  simp only [id_eq] at h3
  rw [h3, hr, ← h2]
  exact ⟨ENNReal.rpow_le_rpow h1 (by norm_num),
    (ENNReal.rpow_left_injective (by norm_num : (1 / 2 : ℝ) ≠ 0)).eq_iff⟩

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
theorem isProbabilityMeasure_midpointLaw {s : ℝ} (hs : 0 < s) (q : Measure E)
    [IsProbabilityMeasure q] (hΦ : StronglyMeasurable Φ) :
    IsProbabilityMeasure (midpointLaw s hs q Φ) :=
  (Measure.isProbabilityMeasure_map_iff ((measurable_const.add
    (hΦ.integral_kernel (κ := evaluation E)).measurable).const_smul _).aemeasurable).2 inferInstance

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [SecondCountableTopology H] in
 
theorem midpointLaw_eq_map {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (hΦ : StronglyMeasurable Φ) :
    midpointLaw s hs q Φ = ((stickLaw s hs q).map
      (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E))).map
        fun y => (1 / 2 : ℝ) • (∫ y, Φ y ∂q + y) := by
  have hh : Measurable fun y : H => (1 / 2 : ℝ) • (∫ y, Φ y ∂q + y) := by fun_prop
  have hf : Measurable fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  rw [Measure.map_map hh hf]
  rfl

 
theorem transport_midpointLaw_dirac (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) :
    quadraticTransportSq (midpointLaw (a + N) (by positivity) (R.opinion N x) Φ)
        (Measure.dirac (∫ y, Φ y ∂(R.opinion N x))) =
      ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) := by
  have hs : (0 : ℝ) < a + N := by positivity
  have := isProbabilityMeasure_midpointLaw hs (R.opinion N x) hΦ
  set m := ∫ y, Φ y ∂(R.opinion N x) with hm
  have hh : Measurable fun y : H => (1 / 2 : ℝ) • (m + y) := by fun_prop
  have hg : Measurable fun z : H => edist z m ^ 2 :=
    (measurable_id.edist measurable_const).pow_const 2
  have h2 (y : H) : edist ((1 / 2 : ℝ) • (m + y)) m ^ 2 =
      2⁻¹ * ENNReal.ofReal (1 / 2 * ‖y - m‖ ^ 2) := by
    have h3 : (1 / 2 : ℝ) • (m + y) - m = (1 / 2 : ℝ) • (y - m) := by module
    rw [edist_sq_eq_ofReal, h3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [quadraticTransportSq_dirac, midpointLaw_eq_map hs _ hΦ, lintegral_map hg hh]
  simp only [h2]
  rw [lintegral_const_mul' _ _ (by simp), lintegral_stick_half_sq R x ha hΦ hi, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

 
theorem transport_midpointLaw_stick (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion N x)) :
    quadraticTransportSq (midpointLaw (a + N) (by positivity) (R.opinion N x) Φ)
        ((stickLaw (a + N) (by positivity) (R.opinion N x)).map
          (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E))) =
      ENNReal.ofReal (featureVariance (R.opinion N x) Φ / (4 * (a + N + 1))) := by
  have hs : (0 : ℝ) < a + N := by positivity
  have := isProbabilityMeasure_midpointLaw hs (R.opinion N x) hΦ
  have : IsProbabilityMeasure ((stickLaw (a + N) hs (R.opinion N x)).map
      (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E))) :=
    (Measure.isProbabilityMeasure_map_iff
      (hΦ.integral_kernel (κ := evaluation E)).measurable.aemeasurable).2 inferInstance
  have h1 := quadraticTransportSq_dirac_add (midpointLaw (a + N) hs (R.opinion N x) Φ)
    ((stickLaw (a + N) hs (R.opinion N x)).map
      (fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E))) (∫ y, Φ y ∂(R.opinion N x))
  rw [← midpointLaw_eq_map hs _ hΦ, quadraticTransportSq_self, mul_zero, zero_add,
    lintegral_stick_half_sq R x ha hΦ hi, transport_midpointLaw_dirac R x ha hΦ hi, two_mul] at h1
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 h1

end Class

section Average

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] {Φ : E → H}

omit [StandardBorelSpace E] [Nonempty E] in


theorem midpointLaw_eq_map_average {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (hi : Integrable Φ q) :
    midpointLaw s hs q Φ = (stickLaw s hs q).map
      fun p : ProbabilityMeasure E => ∫ y, Φ y ∂((2⁻¹ : ℝ≥0∞) • (q + (p : Measure E))) := by
  have hm : evaluation E ∘ₘ stickLaw s hs q = q :=
    mixture_of_rectangles hs (rectangles_of_beta hs (stickLaw_beta hs q))
  have hi' : Integrable Φ (evaluation E ∘ₘ stickLaw s hs q) := by rwa [hm]
  refine Measure.map_congr ?_
  filter_upwards [Measure.ae_integrable_of_integrable_comp hi'] with p hp
  rw [evaluation_apply] at hp
  rw [integral_smul_measure, integral_add_measure hi hp, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    one_div]

end Average

end CovarianceLoss.PrintedSteps
