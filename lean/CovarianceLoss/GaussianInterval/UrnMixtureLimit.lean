import CovarianceLoss.ExternalHorizon
import CovarianceLoss.GaussianInterval.ClockAverage
import CovarianceLoss.GaussianInterval.TriggerVector
import CovarianceLoss.GaussianInterval.UrnClockLimit
import CovarianceLoss.GaussianInterval.UrnTerminal












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling HarmonicRule
open scoped ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace

universe u

section Target

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [CompleteSpace H] [SecondCountableTopology H] in
 
theorem continuous_integral_sqrt_smul (G : Measure H) [IsProbabilityMeasure G] {f : H → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    Continuous fun v : ℝ => ∫ z, f (√v • z) ∂G := by
  refine continuous_of_dominated (bound := fun _ => C) (fun v => ?_) (fun v => ae_of_all _ fun z =>
    ?_) (integrable_const C) (ae_of_all _ fun z => ?_)
  · exact (hf.comp (continuous_const.smul continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact hC _
  · exact hf.comp (Real.continuous_sqrt.smul continuous_const)

omit [CompleteSpace H] in
theorem integral_vectorMixture (β : Measure ℝ) [IsProbabilityMeasure β] (G : Measure H)
    [IsProbabilityMeasure G] {f : H → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    ∫ z, f z ∂(vectorMixture β G) = ∫ v, ∫ z, f (√v • z) ∂G ∂β := by
  have hm : Measurable fun p : ℝ × H => √p.1 • p.2 := measurable_sqrt_smul
  rw [vectorMixture, integral_map hm.aemeasurable hf.aestronglyMeasurable, integral_prod]
  exact Integrable.of_bound (hf.measurable.comp hm).aestronglyMeasurable C
    (ae_of_all _ fun p => hC _)

 
theorem gaussian_sqrt_smul {G : Measure H} [IsGaussian G] (h0 : ∫ z, z ∂G = 0) {v : ℝ}
    (hv : 0 ≤ v) :
    IsGaussian (G.map fun z => √v • z) ∧ ∫ z, z ∂(G.map fun z => √v • z) = 0 ∧
      featureCovariance (G.map fun z => √v • z) id = v • featureCovariance G id := by
  have h1 : (fun z : H => √v • z) = (√v • ContinuousLinearMap.id ℝ H : H →L[ℝ] H) := rfl
  have h2 : Measurable fun z : H => √v • z := by fun_prop
  have h3 : MemLp (id : H → H) 2 G := IsGaussian.memLp_two_id
  refine ⟨by rw [h1]; infer_instance, ?_, ?_⟩
  · rw [integral_map h2.aemeasurable (by fun_prop), integral_smul, h0, smul_zero]
  · have h4 : featureCovariance (G.map fun z => √v • z) id =
        featureCovariance G fun z => √v • z := by
      rw [featureCovariance, featureCovariance, Measure.map_id]
    have h5 := featureCovariance_affine (Y := fun z : H => √v • z) measurable_id h3 (0 : H) √v
      (ae_of_all _ fun y => by simp)
    rw [h4, h5, Real.sq_sqrt hv]

end Target

section Horizon

 
theorem tendsto_horizon_ratio {b : ℝ} (hb : 0 < b) {n j : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (h : Tendsto (fun i => (j i : ℝ) / (b + n i + j i)) atTop (𝓝 v)) :
    Tendsto (fun i => ((n i : ℝ) + j i) / n i) atTop (𝓝 (1 - v)⁻¹) := by
  have hn' : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h1 : Tendsto (fun i => (1 - (j i : ℝ) / (b + n i + j i))⁻¹) atTop (𝓝 (1 - v)⁻¹) :=
    (h.const_sub 1).inv₀ (sub_pos.2 hv.2).ne'
  have h2 : Tendsto (fun i => b / (n i : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn'
  have h3 := (h1.mul (h2.const_add 1)).sub h2
  rw [add_zero, mul_one, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hn'.eventually_gt_atTop 0] with i hi
  have h4 : (0 : ℝ) ≤ j i := Nat.cast_nonneg _
  have h5 : b + n i + j i ≠ 0 := by positivity
  have h6 : b + n i ≠ 0 := by positivity
  have h7 : 1 - (j i : ℝ) / (b + n i + j i) = (b + n i) / (b + n i + j i) := by
    field_simp
    ring
  rw [h7, inv_div]
  field_simp
  ring

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {P : Measure E}
  [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B) {G : ProbabilityMeasure H}
  [IsGaussian (G : Measure H)] (h0 : ∫ z, z ∂(G : Measure H) = 0)
  (hG : featureCovariance (G : Measure H) id = featureCovariance P Φ)

include hΦ hB h0 hG in



theorem tendsto_scaledHorizonLaw_polyaRule (Q₁ : Measure E) [IsProbabilityMeasure Q₁] {b : ℝ}
    (hb : 0 < b) {n j : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    (hC : Tendsto (fun i => traceNorm (featureCovariance ((polyaRule Q₁ hb).opinion (n i) (x i)) Φ -
      featureCovariance P Φ)) atTop (𝓝 0)) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (h : Tendsto (fun i => (j i : ℝ) / (b + n i + j i)) atTop (𝓝 v)) :
    Tendsto (fun i => (polyaRule Q₁ hb).scaledHorizonLaw Φ (n i) (x i) (j i)) atTop
      (𝓝 ((G : Measure H).map fun z => √v • z).toProbabilityMeasure) := by
  obtain ⟨h1, h2, h3⟩ := gaussian_sqrt_smul (G := (G : Measure H)) h0 hv.1.le
  have hr : 1 ≤ (1 - v)⁻¹ := (one_le_inv₀ (sub_pos.2 hv.2)).2 (by linarith [hv.1])
  have h4 : IsGaussian
      (((G : Measure H).map fun z => √v • z).toProbabilityMeasure : Measure H) := by
    rwa [Measure.coe_toProbabilityMeasure]
  refine ((polyaRule Q₁ hb).horizon_gaussian_iff_prefixLoss hb hΦ hB hn x hr
    (tendsto_horizon_ratio hb hn hv h) hC (by rwa [Measure.coe_toProbabilityMeasure]) ?_).1.2 ?_
  · rw [Measure.coe_toProbabilityMeasure, h3, hG, inv_inv, sub_sub_cancel]
  · refine (polyaRule Q₁ hb).tendsto_prefixLoss_of_total hb hΦ hB ?_
    simp only [featureLoss_polyaRule Q₁ hb hΦ]
    exact tendsto_const_nhds

end Horizon

section Independence

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]



theorem integral_twoUrns_clock {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (q p : Measure E)
    [IsProbabilityMeasure q] [IsProbabilityMeasure p] (j : ℕ) {g : ℕ → (ℕ → E) → ℝ}
    (hg : ∀ m, Measurable (g m)) {C : ℝ} (hC : ∀ m v, |g m v| ≤ C) :
    ∫ t, g (misses t.1.2 j) t.2.2 ∂(twoUrns hs hr q p) =
      ∫ m, ∫ v, g m v ∂(drawSequence E ∘ₘ stickLaw r hr p) ∂(clockLaw s r j) := by
  have := isProbabilityMeasureBeta hs hr
  have h1 : Measurable fun c : (ℕ → E) × ℕ => g c.2 c.1 := measurable_from_prod_countable_left hg
  have h2 : Measurable fun t : (ℝ × (ℕ → Bool)) × (ℕ → E) × (ℕ → E) => (t.2.2, misses t.1.2 j) :=
    measurable_snd.snd.prodMk ((measurable_misses_snd j).comp measurable_fst)
  have h3 : Integrable (fun t : (ℝ × (ℕ → Bool)) × (ℕ → E) × (ℕ → E) => g (misses t.1.2 j) t.2.2)
      (twoUrns hs hr q p) :=
    Integrable.of_bound (h1.comp h2).aestronglyMeasurable C (ae_of_all _ fun t => hC _ _)
  rw [clockLaw, integral_map (measurable_misses_snd j).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  unfold twoUrns at h3 ⊢
  rw [integral_prod _ h3]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  have h4 := integral_fun_snd (μ := drawSequence E ∘ₘ stickLaw s hs q)
    (ν := drawSequence E ∘ₘ stickLaw r hr p) (g (misses c.2 j))
  rwa [probReal_univ, one_smul] at h4

end Independence

section Assembly

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E} [DecidablePred (· ∈ A)]
  (hA : MeasurableSet A) [IsProbabilityMeasure Q₀[|A]] [IsProbabilityMeasure Q₀[|Aᶜ]]
  (hη : 0 < a * Q₀.real A) (hb : 0 < a * Q₀.real Aᶜ) {P : Measure E} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B)

include hΦ hB in
 
theorem integral_scaledFeatureLaw_triggerRule {n : ℕ} {x : Fin n → E} (hx : hitCount A x = 0)
    (j : ℕ) {f : H → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    ∫ z, f z ∂((triggerRule Q₀ ha hA (j + 1)).scaledFeatureLaw Φ n x : Measure H) =
      ∫ t, f (√n • ((polyaRule Q₀ ha).meanFeature Φ (n + (misses t.1.2 j + (j + 1)))
          (joinedHistory x (misses t.1.2 j + (j + 1)) (interleave t.1.2 t.2.1 t.2.2)) -
            (polyaRule Q₀ ha).meanFeature Φ n x))
        ∂(twoUrns hη (by positivity : 0 < a * Q₀.real Aᶜ + n) Q₀[|A]
          ((polyaRule Q₀[|Aᶜ] hb).opinion n x)) := by
  have h1 : (triggerRule Q₀ ha hA (j + 1)).opinion n x = (polyaRule Q₀ ha).opinion n x :=
    triggerRule_opinion_of_lt Q₀ ha hA (by rw [hx]; exact Nat.succ_pos j)
  set c := (polyaRule Q₀ ha).meanFeature Φ n x with hc
  have h2 : Continuous fun z : H => √n • (z - c) := by fun_prop
  have h3 := integral_terminalFeature_triggerRule Q₀ ha hA hη hb hΦ hB hx j
    (φ := fun z => f (√n • (z - c))) (hf.comp h2) fun z => hC _
  refine Eq.trans ?_ h3
  have h4 : ((triggerRule Q₀ ha hA (j + 1)).scaledFeatureLaw Φ n x : Measure H) =
      (continuation ((triggerRule Q₀ ha hA (j + 1)).future n) x).map
        ((fun z : H => √n • (z - c)) ∘ (triggerRule Q₀ ha hA (j + 1)).terminalFeature Φ n x) := by
    rw [scaledFeatureLaw, Measure.coe_toProbabilityMeasure, h1]
    rfl
  rw [h4, integral_map (h2.measurable.comp ((triggerRule Q₀ ha hA
    (j + 1)).stronglyMeasurable_terminalFeature hΦ n x).measurable).aemeasurable
      hf.aestronglyMeasurable]
  rfl

omit [IsProbabilityMeasure Q₀] [DecidablePred (· ∈ A)] [CompleteSpace H]
  [SecondCountableTopology H] in
include hΦ in
 
theorem integral_displacement_eq_clock {n : ℕ} (x : Fin n → E) (j : ℕ) {f : H → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    ∫ t, f (√n • ((polyaRule Q₀[|Aᶜ] hb).meanFeature Φ (n + misses t.1.2 j)
          (joinedHistory x (misses t.1.2 j) t.2.2) - (polyaRule Q₀[|Aᶜ] hb).meanFeature Φ n x))
        ∂(twoUrns hη (by positivity : 0 < a * Q₀.real Aᶜ + n) Q₀[|A]
          ((polyaRule Q₀[|Aᶜ] hb).opinion n x)) =
      ∫ m, ∫ z, f z ∂((polyaRule Q₀[|Aᶜ] hb).scaledHorizonLaw Φ n x m : Measure H)
        ∂(clockLaw (a * Q₀.real A) (a * Q₀.real Aᶜ + n) j) := by
  set R := polyaRule Q₀[|Aᶜ] hb with hR
  have h1 : Continuous fun z : H => √n • (z - ∫ y, Φ y ∂(R.opinion n x)) := by fun_prop
  have h2 (m : ℕ) : Measurable fun v : ℕ → E => R.meanFeature Φ (n + m) (joinedHistory x m v) :=
    (R.stronglyMeasurable_meanFeature hΦ (n + m)).measurable.comp
      ((measurable_fin_append n m).comp (measurable_const.prodMk
        (Measurable.of_eval fun i => measurable_pi_apply i.val)))
  rw [integral_twoUrns_clock hη _ _ _ j
    (g := fun m v => f (√n • (R.meanFeature Φ (n + m) (joinedHistory x m v) - R.meanFeature Φ n x)))
    (fun m => (hf.comp h1).measurable.comp (h2 m)) fun m v => hC _]
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  have h3 : Measurable fun w : History (Fin n → E) E m => ∫ y, Φ y ∂(R.future n m w) :=
    (hΦ.integral_kernel (κ := R.future n m)).measurable
  simp only []
  rw [scaledHorizonLaw, Measure.coe_toProbabilityMeasure,
    Measure.map_map (h1.measurable.comp h3) (measurable_withStart x m),
    integral_map ((h1.measurable.comp h3).comp (measurable_withStart x m)).aemeasurable
      hf.aestronglyMeasurable, continuation_polyaRule_eq]
  rfl

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure Q₀] [DecidablePred (· ∈ A)]
  [IsProbabilityMeasure Q₀[|A]] [IsProbabilityMeasure Q₀[|Aᶜ]] [CompleteSpace H]
  [SecondCountableTopology H] in
include hΦ in


theorem measurable_meanFeature_horizon (R : HarmonicRule E a) {n : ℕ} (x : Fin n → E) (ψ : ℕ → ℕ) :
    Measurable fun c : (ℕ → E) × ℕ =>
      R.meanFeature Φ (n + ψ c.2) (joinedHistory x (ψ c.2) c.1) :=
  measurable_from_prod_countable_left fun m =>
    (R.stronglyMeasurable_meanFeature hΦ (n + ψ m)).measurable.comp
      ((measurable_fin_append n (ψ m)).comp (measurable_const.prodMk
        (Measurable.of_eval fun i => measurable_pi_apply i.val)))

include hη hΦ hB in


theorem abs_integral_scaledFeatureLaw_sub_le {n : ℕ} {x : Fin n → E} (hx : hitCount A x = 0)
    (j : ℕ) {f : H → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    |∫ z, f z ∂((triggerRule Q₀ ha hA (j + 1)).scaledFeatureLaw Φ n x : Measure H) -
        ∫ m, ∫ z, f z ∂((polyaRule Q₀[|Aᶜ] hb).scaledHorizonLaw Φ n x m : Measure H)
          ∂(clockLaw (a * Q₀.real A) (a * Q₀.real Aᶜ + n) j)| ≤
      L * (2 * B * (2 * (a * Q₀.real A) + (j + 1 : ℕ))) * (√n / (a * Q₀.real Aᶜ + n)) := by
  have hf := hL.continuous
  have hr : 0 < a * Q₀.real Aᶜ + n := by positivity
  rw [integral_scaledFeatureLaw_triggerRule Q₀ ha hA hη hb hΦ hB hx j hf hC,
    ← integral_displacement_eq_clock Q₀ hη hb hΦ x j hf hC]
  set M := twoUrns hη hr Q₀[|A] ((polyaRule Q₀[|Aᶜ] hb).opinion n x) with hM
  have hmi : Measurable fun t : (ℝ × (ℕ → Bool)) × (ℕ → E) × (ℕ → E) =>
      (interleave t.1.2 t.2.1 t.2.2, misses t.1.2 j) :=
    (measurable_interleave.comp (measurable_fst.snd.prodMk measurable_snd)).prodMk
      ((measurable_misses_snd j).comp measurable_fst)
  have hmv : Measurable fun t : (ℝ × (ℕ → Bool)) × (ℕ → E) × (ℕ → E) => (t.2.2, misses t.1.2 j) :=
    measurable_snd.snd.prodMk ((measurable_misses_snd j).comp measurable_fst)
  have hsc (c : H) : Continuous fun z : H => f (√n • (z - c)) := by fun_prop
  have h1 := Integrable.of_bound (μ := M)
    ((hsc ((polyaRule Q₀ ha).meanFeature Φ n x)).measurable.comp
      ((measurable_meanFeature_horizon hΦ (polyaRule Q₀ ha) x fun m => m + (j + 1)).comp
        hmi)).aestronglyMeasurable C (ae_of_all _ fun t => hC _)
  have h2 := Integrable.of_bound (μ := M)
    ((hsc ((polyaRule Q₀[|Aᶜ] hb).meanFeature Φ n x)).measurable.comp
      ((measurable_meanFeature_horizon hΦ (polyaRule Q₀[|Aᶜ] hb) x fun m => m).comp
        hmv)).aestronglyMeasurable C (ae_of_all _ fun t => hC _)
  have h3 := (integral_sub h1 h2).symm
  simp only [Function.comp_apply] at h3
  rw [h3, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const
    (C := L * (2 * B * (2 * (a * Q₀.real A) + (j + 1 : ℕ))) * (√n / (a * Q₀.real Aᶜ + n)))
      ?_).trans (by rw [probReal_univ, mul_one])
  filter_upwards [ae_twoUrns hη hr Q₀[|A] ((polyaRule Q₀[|Aᶜ] hb).opinion n x) hA (ae_cond_mem hA)
    (ae_notMem_opinion_compl Q₀ hA hb hx)] with t ht
  have h4 := norm_stopped_displacement_sub_le Q₀ ha hA hb x hΦ hB ht.1 t.2.1 t.2.2 j
  rw [← dist_eq_norm]
  refine (hL.dist_le_mul _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ L.2
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  ring

end Assembly

section Complement

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E} (hA : MeasurableSet A)
  [IsProbabilityMeasure Q₀[|A]] [IsProbabilityMeasure Q₀[|Aᶜ]] (hb : 0 < a * Q₀.real Aᶜ) {n : ℕ}

omit [IsProbabilityMeasure Q₀[|A]] in
include ha hA in


theorem cond_opinion_polyaRule [DecidablePred (· ∈ A)] {x : Fin n → E} (hx : hitCount A x = 0) :
    ((polyaRule Q₀ ha).opinion n x)[|Aᶜ] = (polyaRule Q₀[|Aᶜ] hb).opinion n x := by
  set Q := (polyaRule Q₀ ha).opinion n x with hQ
  set R := (polyaRule Q₀[|Aᶜ] hb).opinion n x with hR
  have hs : 0 < a * Q₀.real Aᶜ + n := by positivity
  have hM : ENNReal.ofReal (a + n) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hR0 : R A = 0 := measure_eq_zero_iff_ae_notMem.2 (ae_notMem_opinion_compl Q₀ hA hb hx)
  have h1 (D : Set E) (hD : MeasurableSet D) :
      ENNReal.ofReal (a + n) * Q (Aᶜ ∩ D) = ENNReal.ofReal (a * Q₀.real Aᶜ + n) * R D := by
    have h2 := congrArg (fun μ : Measure E => μ (Aᶜ ∩ D)) (smul_opinion_eq_add Q₀ ha hA hb x)
    simp only [add_apply, smul_apply, smul_eq_mul] at h2
    have h3 : Q₀[|A] (Aᶜ ∩ D) = 0 := by
      rw [cond_apply hA, ← inter_assoc, inter_compl_self, empty_inter, measure_empty, mul_zero]
    have h4 : R (Aᶜ ∩ D) = R D := by
      rw [inter_comm, ← sdiff_eq, measure_sdiff_null hR0]
    rw [h3, mul_zero, zero_add] at h2
    rw [← h4]
    exact h2
  have h5 := h1 univ MeasurableSet.univ
  rw [inter_univ, measure_univ, mul_one] at h5
  have h6 : Q Aᶜ ≠ 0 := by
    intro h7
    rw [h7, mul_zero] at h5
    exact (ENNReal.ofReal_pos.2 hs).ne h5
  ext D hD
  have h7 : Q (Aᶜ ∩ D) = Q Aᶜ * R D := by
    refine (ENNReal.mul_right_inj hM ENNReal.ofReal_ne_top).1 ?_
    rw [h1 D hD, ← mul_assoc, h5]
  rw [cond_apply hA.compl, h7, ← mul_assoc, ENNReal.inv_mul_cancel h6 (measure_ne_top _ _), one_mul]

include hA in


theorem half_tvDist_opinion_compl_le (x : Fin n → E) :
    tvDist ((polyaRule Q₀ ha).opinion n x) ((polyaRule Q₀[|Aᶜ] hb).opinion n x) / 2 ≤
      a * Q₀.real A / (a + n) := by
  refine half_tvDist_le_of_events _ _ fun D hD => ?_
  have hη : 0 ≤ a * Q₀.real A := by positivity
  have hs : 0 ≤ a * Q₀.real Aᶜ + n := by positivity
  have hM : 0 < a + n := by positivity
  have h1 := congrArg (fun μ : Measure E => μ.real D) (smul_opinion_eq_add Q₀ ha hA hb x)
  have hfin (c : ℝ) (μ : Measure E) [IsProbabilityMeasure μ] : (ENNReal.ofReal c • μ) D ≠ ∞ := by
    rw [smul_apply, smul_eq_mul]
    finiteness
  rw [measureReal_add_apply (hfin _ _) (hfin _ _), measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hM.le,
    ENNReal.toReal_ofReal hη, ENNReal.toReal_ofReal hs] at h1
  have h2 : Q₀.real A + Q₀.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA, probReal_univ]
  have h3 : ((polyaRule Q₀ ha).opinion n x).real D - ((polyaRule Q₀[|Aᶜ] hb).opinion n x).real D =
      a * Q₀.real A / (a + n) *
        ((Q₀[|A]).real D - ((polyaRule Q₀[|Aᶜ] hb).opinion n x).real D) := by
    field_simp
    linear_combination h1 + a * ((polyaRule Q₀[|Aᶜ] hb).opinion n x).real D * h2
  rw [h3, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * Q₀.real A / (a + n))]
  refine mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith [measureReal_nonneg (μ := Q₀[|A]) (s := D), measureReal_le_one (μ := Q₀[|A]) (s := D),
      measureReal_nonneg (μ := (polyaRule Q₀[|Aᶜ] hb).opinion n x) (s := D),
      measureReal_le_one (μ := (polyaRule Q₀[|Aᶜ] hb).opinion n x) (s := D)]

include hA in
 
theorem tendsto_featureVariance_polyaRule_of_compl {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H} (hΦ : StronglyMeasurable Φ) {B : ℝ}
    (hB : ∀ y, ‖Φ y‖ ≤ B) {x : ∀ n, Fin n → E} {σ : ℝ} (hσ : Tendsto (fun n =>
      featureVariance ((polyaRule Q₀[|Aᶜ] hb).opinion n (x n)) Φ) atTop (𝓝 σ)) :
    Tendsto (fun n => featureVariance ((polyaRule Q₀ ha).opinion n (x n)) Φ) atTop (𝓝 σ) := by
  have h5 : Tendsto (fun n : ℕ => 6 * B ^ 2 * (a * Q₀.real A / (a + n))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_add_nat (a := a) (a * Q₀.real A)).const_mul (6 * B ^ 2)
  have h6 : Tendsto (fun n => featureVariance ((polyaRule Q₀ ha).opinion n (x n)) Φ -
      featureVariance ((polyaRule Q₀[|Aᶜ] hb).opinion n (x n)) Φ) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (abs_featureVariance_sub_le _ _ hΦ hB).trans
      (mul_le_mul_of_nonneg_left (half_tvDist_opinion_compl_le Q₀ ha hA hb (x n))
        (by positivity))) h5
  have h7 := h6.add hσ
  simpa only [sub_add_cancel, zero_add] using h7

end Complement

section Limit

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E} [DecidablePred (· ∈ A)]
  (hA : MeasurableSet A) [IsProbabilityMeasure Q₀[|A]] [IsProbabilityMeasure Q₀[|Aᶜ]]
  (hη : 0 < a * Q₀.real A) (hb : 0 < a * Q₀.real Aᶜ) {P : Measure E} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B) {G : ProbabilityMeasure H}
  [IsGaussian (G : Measure H)] (h0 : ∫ z, z ∂(G : Measure H) = 0)
  (hG : featureCovariance (G : Measure H) id = featureCovariance P Φ) (j : ℕ)
  [IsProbabilityMeasure (betaMeasure (j + 1 : ℕ) (a * Q₀.real A))] {x : ∀ n, Fin n → E}
  (hC : Tendsto (fun n => traceNorm (featureCovariance ((polyaRule Q₀[|Aᶜ] hb).opinion n (x n)) Φ -
    featureCovariance P Φ)) atTop (𝓝 0))

include hη hΦ hB h0 hG hC

omit [IsProbabilityMeasure Q₀] [DecidablePred (· ∈ A)] [IsProbabilityMeasure Q₀[|A]] in
 
theorem tendsto_integral_displacement_clock {f : H → ℝ} (hf : Continuous f) {C : ℝ}
    (hfC : ∀ z, |f z| ≤ C) :
    Tendsto (fun n : ℕ => ∫ m, ∫ z, f z
        ∂((polyaRule Q₀[|Aᶜ] hb).scaledHorizonLaw Φ n (x n) m : Measure H)
          ∂(clockLaw (a * Q₀.real A) (a * Q₀.real Aᶜ + n) j)) atTop
      (𝓝 (∫ z, f z
        ∂(vectorMixture (betaMeasure (j + 1 : ℕ) (a * Q₀.real A)) (G : Measure H)))) := by
  have := isProbabilityMeasure_gammaMeasure0 hη.le one_pos
  have := isProbabilityMeasure_gammaMeasure0 (a := ((j + 1 : ℕ) : ℝ)) (by positivity) one_pos
  have hs (n : ℕ) : 0 < a * Q₀.real Aᶜ + n := by positivity
  have (n : ℕ) := isProbabilityMeasureBeta hη (hs n)
  have hs' : Tendsto (fun n : ℕ => a * Q₀.real Aᶜ + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hle (μ : Measure H) [IsProbabilityMeasure μ] {g : H → ℝ} (hg : ∀ z, |g z| ≤ C) :
      |∫ z, g z ∂μ| ≤ C := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := C) (ae_of_all _ hg)
    rwa [probReal_univ, mul_one] at h
  rw [integral_vectorMixture _ _ hf hfC]
  refine tendsto_integral_of_clock (V := fun n m => (m : ℝ) / (a * Q₀.real Aᶜ + n + m))
    (F := fun n m => ∫ z, f z
      ∂((polyaRule Q₀[|Aᶜ] hb).scaledHorizonLaw Φ n (x n) m : Measure H))
    (g := fun v => ∫ z, f (√v • z) ∂(G : Measure H)) (beta_open_interval _ _)
    (tendsto_clock_fraction hη hs hs' j) (fun n m => hle _ hfC)
    (continuous_integral_sqrt_smul _ hf hfC) (fun v => hle _ fun z => hfC _) fun φ m v hφ hv h => ?_
  have h1 := tendsto_scaledHorizonLaw_polyaRule hΦ hB h0 hG Q₀[|Aᶜ] hb hφ.tendsto_atTop
    (fun i => x (φ i)) (hC.comp hφ.tendsto_atTop) hv h
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hfC)
  have h3 : Measurable fun z : H => √v • z := by fun_prop
  rw [Measure.coe_toProbabilityMeasure] at h2
  rwa [show ∫ z, f (√v • z) ∂(G : Measure H) = ∫ z, f z ∂((G : Measure H).map fun z => √v • z) from
    (integral_map h3.aemeasurable hf.aestronglyMeasurable).symm]

variable (hx : ∀ n, hitCount A (x n) = 0)

include hx in




theorem tendsto_scaledFeatureLaw_triggerRule_of_twoUrns :
    Tendsto (fun n => (triggerRule Q₀ ha hA (j + 1)).scaledFeatureLaw Φ n (x n)) atTop
      (𝓝 (vectorMixture (betaMeasure (j + 1 : ℕ) (a * Q₀.real A))
        (G : Measure H)).toProbabilityMeasure) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f ⟨D, hD⟩ ⟨L, hL⟩ => ?_
  have hfC (z : H) : |f z| ≤ |f 0| + D := by
    have h := hD z 0
    rw [Real.dist_eq] at h
    linarith [abs_sub_abs_le_abs_sub (f z) (f 0)]
  have h1 := tendsto_integral_displacement_clock Q₀ hη hb hΦ hB h0 hG j hC hL.continuous hfC
  have h2 := tendsto_const_mul_sqrt_div hb (L * (2 * B * (2 * (a * Q₀.real A) + (j + 1 : ℕ))))
  rw [Measure.coe_toProbabilityMeasure]
  refine h1.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h2)
  rw [dist_comm, Real.dist_eq]
  exact abs_integral_scaledFeatureLaw_sub_le Q₀ ha hA hη hb hΦ hB (hx n) j hL hfC

end Limit

section Upgrade

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B)

include ha hΦ hB in


theorem HarmonicRule.tendsto_transport_loss_of_weak {ν : ProbabilityMeasure H}
    {x : ∀ n, Fin n → E} (hlim : Tendsto (fun n => R.scaledFeatureLaw Φ n (x n)) atTop (𝓝 ν))
    {σ : ℝ} (hσ : Tendsto (fun n => featureVariance (R.opinion n (x n)) Φ) atTop (𝓝 σ)) :
    Tendsto (fun n => wassersteinTwo (R.scaledFeatureLaw Φ n (x n) : Measure H) (ν : Measure H))
        atTop (𝓝 0) ∧
      Tendsto (fun n => R.featureLoss Φ n (x n)) atTop (𝓝 (σ - ∫ z, ‖z‖ ^ 2 ∂(ν : Measure H))) := by
  have h4 (n : ℕ) := (R.scaledFeature_fourth ha n (x n) hΦ hB).1
  refine ⟨tendsto_wassersteinTwo_of_fourth hlim h4, ?_⟩
  have h5 := ((tendsto_nat_div_add ha).mul hσ).sub (tendsto_second_of_fourth hlim h4)
  rw [one_mul] at h5
  refine h5.congr fun n => ?_
  rw [(R.scaledFeature_second ha n (x n) hΦ (memLp_two_of_norm_le hΦ hB _)).1]
  ring

end Upgrade

 
theorem featureVariance_sub_integral_vectorMixture {E : Type u} [MeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
    (hi : MemLp Φ 2 P) {G : Measure H} [IsGaussian G] (h0 : ∫ z, z ∂G = 0)
    (hG : featureCovariance G id = featureCovariance P Φ) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η)
    [IsProbabilityMeasure (betaMeasure κ η)] :
    featureVariance P Φ - ∫ z, ‖z‖ ^ 2 ∂(vectorMixture (betaMeasure κ η) G) =
      η / (κ + η) * featureVariance P Φ := by
  rw [integral_norm_sq_vectorMixture _ (ae_betaMeasure_nonneg _ _), integral_id_betaMeasure hκ hη,
    integral_norm_sq_of_featureCovariance h0 hi hG]
  have h5 : κ + η ≠ 0 := by positivity
  field_simp
  ring






theorem ae_tendsto_transport_loss_triggerRule_of_twoUrns {E : Type u} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {a : ℝ}
    (ha : 0 < a) {A : Set E} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (hQA : 0 < Q₀.real A)
    (hQA' : Q₀.real A < 1) {k : ℕ} (hk : 0 < k) (P : Measure E) [IsProbabilityMeasure P]
    (hPA : P A = 0) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B) {G : ProbabilityMeasure H}
    [IsGaussian (G : Measure H)] (h0 : ∫ z, z ∂(G : Measure H) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance P Φ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => wassersteinTwo ((triggerRule Q₀ ha hA k).scaledFeatureLaw Φ n
        (samplePrefix n ω) : Measure H)
          (vectorMixture (betaMeasure k (a * Q₀.real A)) (G : Measure H))) atTop (𝓝 0) ∧
      Tendsto (fun n => (triggerRule Q₀ ha hA k).featureLoss Φ n (samplePrefix n ω)) atTop
        (𝓝 (a * Q₀.real A / (k + a * Q₀.real A) * featureVariance P Φ)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hA1 : 0 < Q₀.real Aᶜ := by
    rw [probReal_compl_eq_one_sub hA]
    linarith
  have hη : 0 < a * Q₀.real A := mul_pos ha hQA
  have hb : 0 < a * Q₀.real Aᶜ := mul_pos ha hA1
  have := cond_isProbabilityMeasure fun h : Q₀ A = 0 => hQA.ne' ((measureReal_eq_zero_iff).2 h)
  have := cond_isProbabilityMeasure fun h : Q₀ Aᶜ = 0 => hA1.ne' ((measureReal_eq_zero_iff).2 h)
  have := isProbabilityMeasureBeta (by positivity : (0 : ℝ) < (j + 1 : ℕ)) hη
  have hi (q : Measure E) [IsProbabilityMeasure q] := memLp_two_of_norm_le hΦ hB q
  filter_upwards [ae_hitCount_samplePrefix (P := P) hPA,
    ae_tendsto_traceNorm_urn (P := P) Q₀[|Aᶜ] hb hΦ hB] with ω hω hC
  have h1 := tendsto_scaledFeatureLaw_triggerRule_of_twoUrns Q₀ ha hA hη hb hΦ hB h0 hG j hC hω
  have h2 := tendsto_featureVariance_polyaRule_of_compl Q₀ ha hA hb hΦ hB
    (tendsto_featureVariance_of_trace (fun n => hi _) (hi P) hC).1
  have h3 := (triggerRule Q₀ ha hA (j + 1)).tendsto_transport_loss_of_weak ha hΦ hB h1
    (h2.congr fun n => by
      rw [triggerRule_opinion_of_lt Q₀ ha hA ((hω n).trans_lt (Nat.succ_pos j))])
  rw [Measure.coe_toProbabilityMeasure, featureVariance_sub_integral_vectorMixture (hi P) h0 hG
    (by positivity) hη] at h3
  exact h3

end CovarianceLoss.GaussianInterval
