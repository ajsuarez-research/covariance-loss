import CovarianceLoss.GaussianInterval.EmpiricalCoverage
import CovarianceLoss.GaussianInterval.HarmonicCoverage














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u

section Consistency

variable {E : Type*} [MeasurableSpace E] {P : Measure E}



theorem ceiling_of_converges {V : ∀ n, (Fin n → E) → ℝ} {v : ℝ}
    (h : ConvergesInProbability P V v) :
    VanishesInProbability P fun n x => ENNReal.ofReal (V n x - v) :=
  VanishesInProbability.mono h
    (Eventually.of_forall fun _ _ => ENNReal.ofReal_le_ofReal (le_abs_self _))

 
theorem ConvergesInProbability.comp₂ {X Y : ∀ n, (Fin n → E) → ℝ} {c d : ℝ}
    (hX : ConvergesInProbability P X c) (hY : ConvergesInProbability P Y d) {φ : ℝ × ℝ → ℝ}
    (hφ : ContinuousAt φ (c, d)) :
    ConvergesInProbability P (fun n x => φ (X n x, Y n x)) (φ (c, d)) := by
  rw [convergesInProbability_iff, tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousAt_iff.mp hφ ε hε
  have h1 := (hX δ hδ).add (hY δ hδ)
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  rw [mem_ofPred_eq] at hω
  rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  refine not_lt.mpr hω ?_
  rw [← dist_eq_norm_sub]
  refine hδφ ?_
  rw [Prod.dist_eq, dist_eq_norm_sub, dist_eq_norm_sub]
  exact max_lt hcon.1 hcon.2

theorem ConvergesInProbability.congr {X Y : ∀ n, (Fin n → E) → ℝ} {c d : ℝ}
    (hX : ConvergesInProbability P X c) (h : ∀ n x, X n x = Y n x) (hcd : c = d) :
    ConvergesInProbability P Y d := by
  have h1 : X = Y := funext fun n => funext (h n)
  rwa [← h1, ← hcd]

variable [IsProbabilityMeasure P] {Q : ∀ n, Kernel (Fin n → E) E} [∀ n, IsMarkovKernel (Q n)]
  {f : E → ℝ} {B : ℝ}

 
theorem converges_empMean (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    ConvergesInProbability P (empMean f) (∫ y, f y ∂P) := by
  rw [convergesInProbability_iff]
  exact tendstoInMeasure_of_tendsto_ae
    (fun n => ((measurable_empMean hf n).comp (measurable_samplePrefix n)).aestronglyMeasurable)
    (ae_tendsto_empMean hf (integrable_of_abs_le hf hB))

omit [IsProbabilityMeasure P] in
 
theorem converges_variance_of_moments [IsProbabilityMeasure P] (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B)
    (h1 : ConvergesInProbability P (fun n x => ∫ y, f y ∂(Q n x)) (∫ y, f y ∂P))
    (h2 : ConvergesInProbability P (fun n x => ∫ y, f y ^ 2 ∂(Q n x)) (∫ y, f y ^ 2 ∂P)) :
    ConvergesInProbability P (fun n x => Var[f; Q n x]) Var[f; P] := by
  refine (h2.comp₂ h1 (φ := fun p => p.1 - p.2 ^ 2) (by fun_prop)).congr (fun n x => ?_) ?_
  · rw [variance_eq_sub (memLp_two_of_abs_le hf hB)]
    simp only [Pi.pow_apply]
  · rw [variance_eq_sub (memLp_two_of_abs_le hf hB)]
    simp only [Pi.pow_apply]



def WeaklyConsistent [TopologicalSpace E] [OpensMeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] (Q : ∀ n, Kernel (Fin n → E) E) [∀ n, IsMarkovKernel (Q n)] : Prop :=
  ∀ U ∈ 𝓝 P.toProbabilityMeasure, Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
    {ω | (Q n (samplePrefix n ω)).toProbabilityMeasure ∉ U}) atTop (𝓝 0)

theorem WeaklyConsistent.converges_integral [TopologicalSpace E] [OpensMeasurableSpace E]
    (h : WeaklyConsistent P Q) {φ : E → ℝ} (hφ : Continuous φ) (hB : ∀ x, |φ x| ≤ B) :
    ConvergesInProbability P (fun n x => ∫ y, φ y ∂(Q n x)) (∫ y, φ y ∂P) := by
  rw [convergesInProbability_iff, tendstoInMeasure_iff_norm]
  intro ε hε
  set g : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ B
    fun x => by rw [Real.norm_eq_abs]; exact hB x with hg
  have h1 := (ProbabilityMeasure.continuous_integral g).tendsto
    P.toProbabilityMeasure
  have h2 := h _ (h1 (Metric.ball_mem_nhds _ hε))
  refine h2.congr fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, Metric.mem_ball, not_lt, dist_eq_norm_sub]
  rfl



theorem WeaklyConsistent.converges_variance [TopologicalSpace E] [OpensMeasurableSpace E]
    (h : WeaklyConsistent P Q) (hf : Continuous f) (hB : ∀ x, |f x| ≤ B) :
    ConvergesInProbability P (fun n x => Var[f; Q n x]) Var[f; P] := by
  refine converges_variance_of_moments hf.measurable hB (h.converges_integral hf hB)
    (h.converges_integral (B := B ^ 2) (hf.pow 2) fun x => ?_)
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2

end Consistency

section Event

variable {E : Type*} [MeasurableSpace E] {A : Set E}

theorem measurable_event (hA : MeasurableSet A) : Measurable (A.indicator fun _ => (1 : ℝ)) :=
  measurable_const.indicator hA

omit [MeasurableSpace E] in
theorem abs_event_le (A : Set E) (x : E) : |A.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

theorem integral_event (hA : MeasurableSet A) (Q : Measure E) :
    ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂Q = Q.real A := by
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

 
theorem variance_event (hA : MeasurableSet A) (Q : Measure E) [IsProbabilityMeasure Q] :
    Var[A.indicator fun _ => (1 : ℝ); Q] = Q.real A * (1 - Q.real A) := by
  have h1 : (A.indicator fun _ => (1 : ℝ)) ^ 2 = A.indicator fun _ => (1 : ℝ) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [variance_eq_sub (memLp_two_of_abs_le (measurable_event hA) (abs_event_le A)), h1,
    integral_event hA]
  ring

theorem variance_event_pos (hA : MeasurableSet A) {P : Measure E} [IsProbabilityMeasure P]
    (h0 : P A ≠ 0) (h1 : P A ≠ 1) : 0 < Var[A.indicator fun _ => (1 : ℝ); P] := by
  have h2 : 0 < P.real A := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have h3 : P.real A < 1 := by
    refine lt_of_le_of_ne measureReal_le_one fun h => h1 ?_
    rw [measureReal_def] at h
    exact (ENNReal.toReal_eq_one_iff _).mp h
  rw [variance_event hA]
  exact mul_pos h2 (by linarith)

 
theorem converges_variance_event (hA : MeasurableSet A) {P : Measure E} [IsProbabilityMeasure P]
    {Q : ∀ n, Kernel (Fin n → E) E} [∀ n, IsMarkovKernel (Q n)]
    (h : ConvergesInProbability P (fun n x => ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂(Q n x))
      (∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂P)) :
    ConvergesInProbability P (fun n x => Var[A.indicator fun _ => (1 : ℝ); Q n x])
      Var[A.indicator fun _ => (1 : ℝ); P] := by
  refine converges_variance_of_moments (measurable_event hA) (abs_event_le A) h
    (h.congr (fun n x => ?_) ?_) <;>
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ A <;> simp [hy]

end Event

section Coverage

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}
  {B : ℝ} {κ : ∀ n, Kernel (Fin n → E) ℝ} [∀ n, IsMarkovKernel (κ n)] {K : ℝ≥0}




theorem LocalCoverage.converges_mean
    (hK : ∀ n x, ∫⁻ y, ENNReal.ofReal ((√n * (y - ∫ z, z ∂(κ n x))) ^ 4) ∂(κ n x) ≤ K)
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) {D : Set ℝ} (hD : D ⊆ Ioo 0 1)
    (hdense : Ioo 0 1 ⊆ closure D) (hcov : LocalCoverage P f κ D) :
    ConvergesInProbability P (fun n x => ∫ z, z ∂(κ n x)) (∫ y, f y ∂P) := by
  have hs : 0 < √Var[f; P] := Real.sqrt_pos.mpr hv
  have hall := hcov.of_dense hD hdense
  have hYm : ∀ n, Measurable fun x : Fin n → E =>
      √(n : ℝ) / √Var[f; P] * (∫ z, z ∂(κ n x) - ∫ y, f y ∂P) := fun n =>
    ((measurable_kernel_mean (κ n)).sub_const _).const_mul _
  have htight := isTightMeasureSet_of_cover_zero (P := fun n => Measure.pi fun _ : Fin n => P)
    (μ := standardizedLaw Var[f; P] κ hK) hYm (measurable_standardizedLaw hK Var[f; P])
    fun u hu => by
      have h1 := hall 0 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [sub_sub_cancel] at h1
      refine h1.trans (le_of_eq (liminf_congr ?_))
      filter_upwards [eventually_gt_atTop 0] with n hpos
      have h2 := coverage_event_eq hK hf hB hv hpos (h := 0) (by simp) hu
      simp only [localTilt_zero] at h2
      simp only [coverageProb, localTilt_zero]
      rw [h2]
  rw [convergesInProbability_iff, tendstoInMeasure_iff_norm]
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
  obtain ⟨C, hC, hCη⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight η hη
  obtain ⟨M, hM⟩ := hC.isBounded.exists_norm_le
  have hgrow : Tendsto (fun n : ℕ => √(n : ℝ) / √Var[f; P] * ε) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hs).atTop_mul_const
      hε
  filter_upwards [hgrow.eventually_gt_atTop M] with n hn
  have hset : MeasurableSet {x : Fin n → E | ε ≤ ‖∫ z, z ∂(κ n x) - ∫ y, f y ∂P‖} :=
    measurableSet_le measurable_const ((measurable_kernel_mean (κ n)).sub_const _).norm
  have h1 : (Measure.infinitePi fun _ : ℕ => P)
      {ω | ε ≤ ‖∫ z, z ∂(κ n (samplePrefix n ω)) - ∫ y, f y ∂P‖} =
      (Measure.pi fun _ : Fin n => P) {x | ε ≤ ‖∫ z, z ∂(κ n x) - ∫ y, f y ∂P‖} :=
    measure_samplePrefix P hset
  rw [h1]
  refine le_trans ?_ (hCη _ ⟨n, rfl⟩)
  rw [Measure.map_apply (hYm n) hC.measurableSet.compl]
  refine measure_mono fun x hx hx' => ?_
  have h2 := hM _ hx'
  have h3 : 0 ≤ √(n : ℝ) / √Var[f; P] := by positivity
  rw [norm_mul, Real.norm_of_nonneg h3] at h2
  exact absurd (hn.trans_le (mul_le_mul_of_nonneg_left hx h3)) (not_lt.mpr h2)

end Coverage

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {f : E → ℝ} {B : ℝ}

omit [StandardBorelSpace E] [Nonempty E] in
instance isMarkovKernel_opinion (n : ℕ) : IsMarkovKernel (R.opinion n) := R.markov_opinion n

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem measurable_integral_opinion (hf : Measurable f) (n : ℕ) :
    Measurable fun x => ∫ y, f y ∂(R.opinion n x) :=
  (hf.stronglyMeasurable.integral_kernel (κ := R.opinion n)).measurable

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_variance_opinion (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ) :
    Measurable fun x => Var[f; R.opinion n x] := by
  have h1 : (fun x => Var[f; R.opinion n x]) = fun x =>
      ∫ y, f y ^ 2 ∂(R.opinion n x) - (∫ y, f y ∂(R.opinion n x)) ^ 2 := by
    funext x
    rw [variance_eq_sub (memLp_two_of_abs_le hf hB)]
    simp only [Pi.pow_apply]
  rw [h1]
  exact (R.measurable_integral_opinion (hf.pow_const 2) n).sub
    ((R.measurable_integral_opinion hf n).pow_const 2)



theorem measurable_futureLoss (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ) :
    Measurable (R.futureLoss f n) := by
  have : IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf n
  have h1 : R.futureLoss f n = fun x => n / (a + n + 1) * Var[f; R.opinion n x] -
      ∫ z, (√n * (z - ∫ y, f y ∂(R.opinion n x))) ^ 2 ∂(R.terminalLaw f n x) := by
    funext x
    rw [R.covariance_loss_identity ha hf hB]
    ring
  have h2 : Measurable fun p : (Fin n → E) × ℝ =>
      (√n * (p.2 - ∫ y, f y ∂(R.opinion n p.1))) ^ 2 :=
    ((measurable_snd.sub ((R.measurable_integral_opinion hf n).comp measurable_fst)).const_mul
      _).pow_const 2
  rw [h1]
  exact ((R.measurable_variance_opinion hf hB n).const_mul _).sub
    (h2.stronglyMeasurable.integral_kernel_prod_right' (κ := R.terminalLaw f n)).measurable

variable {P : Measure E} [IsProbabilityMeasure P]



theorem local_coverage_converse_of_weaklyConsistent [TopologicalSpace E] [BorelSpace E]
    (ha : 0 < a) (hf : Continuous f) (hB : ∀ x, |f x| ≤ B) (hv : 0 < Var[f; P]) {D : Set ℝ}
    (hD : D ⊆ Ioo 0 1) (hdense : Ioo 0 1 ⊆ closure D) (hQ : WeaklyConsistent P R.opinion) :
    List.TFAE [
      LocalCoverage P f (R.terminalLaw f) D,
      VanishesInProbability P fun n x => wassersteinTwo
        (empiricalErrorLaw (R.terminalLaw f) f n x) (gaussianReal 0 Var[f; P].toNNReal),
      VanishesInProbability P fun n x => wassersteinTwo
        (empiricalErrorLaw (R.terminalLaw f) f n x)
        (empiricalErrorLaw (bootstrapKernel hf.measurable) f n x),
      ConvergesInProbability P
          (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0 ∧
        ConvergesInProbability P (R.futureLoss f) 0 ∧
        ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P]] :=
  (R.local_coverage_converse_ceiling ha hf.measurable hB hv hD hdense
    (ceiling_of_converges (hQ.converges_variance hf hB))).2




theorem local_coverage_converse_event (ha : 0 < a) {A : Set E} (hA : MeasurableSet A)
    (h0 : P A ≠ 0) (h1 : P A ≠ 1) {D : Set ℝ} (hD : D ⊆ Ioo 0 1) (hdense : Ioo 0 1 ⊆ closure D) :
    List.TFAE [
      LocalCoverage P (A.indicator fun _ => (1 : ℝ))
        (R.terminalLaw (A.indicator fun _ => (1 : ℝ))) D,
      VanishesInProbability P fun n x => wassersteinTwo
        (empiricalErrorLaw (R.terminalLaw (A.indicator fun _ => (1 : ℝ)))
          (A.indicator fun _ => (1 : ℝ)) n x)
        (gaussianReal 0 Var[A.indicator fun _ => (1 : ℝ); P].toNNReal),
      VanishesInProbability P fun n x => wassersteinTwo
        (empiricalErrorLaw (R.terminalLaw (A.indicator fun _ => (1 : ℝ)))
          (A.indicator fun _ => (1 : ℝ)) n x)
        (empiricalErrorLaw (bootstrapKernel (measurable_event hA))
          (A.indicator fun _ => (1 : ℝ)) n x),
      ConvergesInProbability P (fun n x => √n *
          ((R.opinion n x).real A - empMean (A.indicator fun _ => (1 : ℝ)) n x)) 0 ∧
        ConvergesInProbability P (R.futureLoss (A.indicator fun _ => (1 : ℝ))) 0] := by
  have hf := measurable_event hA
  have hB := abs_event_le A
  have hv := variance_event_pos hA h0 h1
  have hint : ∀ n (x : Fin n → E), ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂(R.opinion n x) =
      (R.opinion n x).real A := fun n x => integral_event hA _
  set f : E → ℝ := A.indicator fun _ => (1 : ℝ) with hfdef
  have : ∀ n, IsMarkovKernel (R.terminalLaw f n) := R.isMarkovKernel_terminalLaw hf
  have hK := fourth_moment_le_of_terminalBounds fun n x => R.terminalBounds ha hf hB n x
  have hceil : LocalCoverage P f (R.terminalLaw f) D →
      VanishesInProbability P fun n x => ENNReal.ofReal (Var[f; R.opinion n x] - Var[f; P]) := by
    intro hc
    have h2 := hc.converges_mean hK hf hB hv hD hdense
    simp only [R.integral_terminalLaw ha hf hB] at h2
    exact ceiling_of_converges (converges_variance_event hA h2)
  have hb := fun hc => (R.local_coverage_converse_ceiling (P := P) ha hf hB hv hD hdense hc).2
  have hpart := R.local_coverage_converse (P := P) ha hf hB hv hD hdense
  have h21 : (VanishesInProbability P fun n x => wassersteinTwo
      (empiricalErrorLaw (R.terminalLaw f) f n x) (gaussianReal 0 Var[f; P].toNNReal)) →
      LocalCoverage P f (R.terminalLaw f) D := by
    intro h
    have h2 : LocalCoverage P f (R.terminalLaw f) D ∧ VanishesInProbability P fun n x =>
        ENNReal.ofReal (reportedWidth (R.terminalLaw f n x) Var[f; P] n - 1) :=
      (hpart.out 2 1).1 h
    exact h2.1
  simp only [← hint]
  tfae_have 1 → 2 := fun hc => ((hb (hceil hc)).out 1 2).1 hc
  tfae_have 2 → 1 := h21
  tfae_have 2 ↔ 3 := hpart.out 2 3
  tfae_have 2 → 4 := by
    intro h
    have h2 : ConvergesInProbability P
          (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0 ∧
        ConvergesInProbability P (R.futureLoss f) 0 ∧
        ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P] :=
      ((hb (hceil (h21 h))).out 2 4).1 h
    exact ⟨h2.1, h2.2.1⟩
  tfae_have 4 → 2 := by
    rintro ⟨h2, h3⟩
    have hsum : ConvergesInProbability P (fun n x => ∫ y, f y ∂(R.opinion n x))
        (∫ y, f y ∂P) := by
      have hd : ConvergesInProbability P
          (fun n x => ∫ y, f y ∂(R.opinion n x) - empMean f n x) 0 := by
        refine VanishesInProbability.mono h2 ?_
        filter_upwards [eventually_ge_atTop 1] with n hn x
        rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (abs_nonneg _) ?_)
        exact Real.one_le_sqrt.mpr (by exact_mod_cast hn)
      refine (hd.comp₂ (converges_empMean hf hB) (φ := fun p => p.1 + p.2)
        (by fun_prop)).congr (fun n x => by simp) (by simp)
    have hV := converges_variance_event hA hsum
    have h4 : ConvergesInProbability P
          (fun n x => √n * (∫ y, f y ∂(R.opinion n x) - empMean f n x)) 0 ∧
        ConvergesInProbability P (R.futureLoss f) 0 ∧
        ConvergesInProbability P (fun n x => Var[f; R.opinion n x]) Var[f; P] := ⟨h2, h3, hV⟩
    exact ((hb (ceiling_of_converges hV)).out 4 2).1 h4
  tfae_finish

end HarmonicRule

end CovarianceLoss.GaussianInterval
