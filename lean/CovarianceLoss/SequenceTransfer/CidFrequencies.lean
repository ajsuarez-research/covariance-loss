import CovarianceLoss.EmpiricalMartingale
import CovarianceLoss.FixedKernel.Exchangeability
import CovarianceLoss.Interior.UrnSingularity

















namespace CovarianceLoss.SequenceTransfer

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.FixedKernel CovarianceLoss.Interior
open scoped ENNReal Topology

universe u

variable {S : Type u} [MeasurableSpace S] {P Q : Measure (ℕ → S)} {B : Set S}

section Hits

 
noncomputable def hit (B : Set S) (k : ℕ) (ω : ℕ → S) : ℝ := B.indicator 1 (ω k)

omit [MeasurableSpace S] in
theorem hit_nonneg (k : ℕ) (ω : ℕ → S) : 0 ≤ hit B k ω :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

omit [MeasurableSpace S] in
theorem hit_le_one (k : ℕ) (ω : ℕ → S) : hit B k ω ≤ 1 :=
  Set.indicator_le_self' (fun _ _ => zero_le_one) _

omit [MeasurableSpace S] in
theorem abs_hit_le (k : ℕ) (ω : ℕ → S) : |hit B k ω| ≤ 1 := by
  rw [abs_of_nonneg (hit_nonneg k ω)]
  exact hit_le_one k ω

theorem measurable_hit (hB : MeasurableSet B) (k : ℕ) : Measurable (hit B k) :=
  (measurable_one.indicator hB).comp (measurable_pi_apply k)

theorem stronglyMeasurable_hit (hB : MeasurableSet B) {k n : ℕ} (h : k < n) :
    StronglyMeasurable[prefixFiltration S n] (hit B k) :=
  ((measurable_one.indicator hB).comp
    (measurable_snd.comp (measurable_prefix_next h))).stronglyMeasurable

theorem integrable_hit [IsFiniteMeasure P] (hB : MeasurableSet B) (k : ℕ) :
    Integrable (hit B k) P :=
  Integrable.of_bound (measurable_hit hB k).aestronglyMeasurable 1 (ae_of_all _ (abs_hit_le k))

theorem setIntegral_hit (hB : MeasurableSet B) (k : ℕ) (A : Set (ℕ → S)) :
    ∫ ω in A, hit B k ω ∂P = P.real (A ∩ {ω | ω k ∈ B}) := by
  have h1 : hit B k = {ω : ℕ → S | ω k ∈ B}.indicator fun _ => (1 : ℝ) := by
    funext ω
    by_cases h : ω k ∈ B <;> simp [hit, h]
  have h2 : MeasurableSet {ω : ℕ → S | ω k ∈ B} := measurable_pi_apply k hB
  rw [h1, setIntegral_indicator h2, setIntegral_const, smul_eq_mul, mul_one]

omit [MeasurableSpace S] in
 
theorem frequency_eq (n : ℕ) (ω : ℕ → S) :
    frequency B n ω = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, hit B i ω := by
  rw [frequency, empMean, ← Fin.sum_univ_eq_sum_range fun i => hit B i ω]
  rfl

omit [MeasurableSpace S] in
theorem frequency_nonneg (n : ℕ) (ω : ℕ → S) : 0 ≤ frequency B n ω := by
  rw [frequency_eq]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hit_nonneg i ω)

omit [MeasurableSpace S] in
theorem frequency_le_one (n : ℕ) (ω : ℕ → S) : frequency B n ω ≤ 1 := by
  rw [frequency_eq]
  have h1 : ∑ i ∈ Finset.range n, hit B i ω ≤ n := by
    have h2 := Finset.sum_le_card_nsmul (Finset.range n) (fun i => hit B i ω) 1
      fun i _ => hit_le_one i ω
    rwa [Finset.card_range, nsmul_eq_mul, mul_one] at h2
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  exact inv_mul_le_one

omit [MeasurableSpace S] in
theorem limitFrequency_nonneg (ω : ℕ → S) : 0 ≤ limitFrequency B ω :=
  le_limsup_of_frequently_le (Frequently.of_forall fun n => frequency_nonneg n ω)
    ⟨1, eventually_map.2 (Eventually.of_forall fun n => frequency_le_one n ω)⟩

omit [MeasurableSpace S] in
theorem limitFrequency_le_one (ω : ℕ → S) : limitFrequency B ω ≤ 1 :=
  limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le
    ⟨0, eventually_map.2 (Eventually.of_forall fun n => frequency_nonneg n ω)⟩)
    (Eventually.of_forall fun n => frequency_le_one n ω)

theorem stronglyMeasurable_frequency (hB : MeasurableSet B) (n : ℕ) :
    StronglyMeasurable[prefixFiltration S n] (frequency B n) :=
  ((measurable_empMean (measurable_one.indicator hB) n).comp
    (comap_measurable (samplePrefix n))).stronglyMeasurable

theorem measurable_frequency (hB : MeasurableSet B) (n : ℕ) : Measurable (frequency B n) :=
  ((stronglyMeasurable_frequency hB n).mono ((prefixFiltration S).le n)).measurable

theorem integrable_frequency [IsFiniteMeasure P] (hB : MeasurableSet B) (n : ℕ) :
    Integrable (frequency B n) P :=
  Integrable.of_bound (measurable_frequency hB n).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (frequency_nonneg n ω)]
    exact frequency_le_one n ω)

theorem integrable_limitFrequency [IsFiniteMeasure P] (hB : MeasurableSet B) :
    Integrable (limitFrequency B) P :=
  Integrable.of_bound (measurable_limitFrequency hB).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (limitFrequency_nonneg ω)]
      exact limitFrequency_le_one ω)

end Hits

section Definition




theorem isCid_iff_condExp [IsProbabilityMeasure P] :
    IsCid P ↔ ∀ B : Set S, MeasurableSet B → ∀ n k, n ≤ k →
      P[hit B k | prefixFiltration S n] =ᵐ[P] P[hit B n | prefixFiltration S n] := by
  have hpre (n k : ℕ) : Measurable fun ω : ℕ → S => (samplePrefix n ω, ω k) :=
    (measurable_samplePrefix n).prodMk (measurable_pi_apply k)
  constructor
  · intro h B hB n k hnk
    refine ae_eq_condExp_of_forall_setIntegral_eq ((prefixFiltration S).le n)
      (integrable_hit hB n) (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
    rw [setIntegral_condExp ((prefixFiltration S).le n) (integrable_hit hB k) hs,
      setIntegral_hit hB, setIntegral_hit hB]
    obtain ⟨A, hA, rfl⟩ := hs
    have h1 := congrArg (fun m : Measure ((Fin n → S) × S) => m.real (A ×ˢ B)) (h n k hnk)
    beta_reduce at h1
    rwa [map_measureReal_apply (hpre n k) (hA.prod hB),
      map_measureReal_apply (hpre n n) (hA.prod hB)] at h1
  · intro h n k hnk
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply (hpre n k) (hA.prod hB), Measure.map_apply (hpre n n) (hA.prod hB)]
    have hs : MeasurableSet[prefixFiltration S n] (samplePrefix n ⁻¹' A) := ⟨A, hA, rfl⟩
    have h1 : ∫ ω in samplePrefix n ⁻¹' A, hit B k ω ∂P =
        ∫ ω in samplePrefix n ⁻¹' A, hit B n ω ∂P := by
      rw [← setIntegral_condExp ((prefixFiltration S).le n) (integrable_hit hB k) hs,
        ← setIntegral_condExp ((prefixFiltration S).le n) (integrable_hit hB n) hs]
      exact setIntegral_congr_ae ((prefixFiltration S).le n _ hs)
        ((h B hB n k hnk).mono fun ω hω _ => hω)
    rw [setIntegral_hit hB, setIntegral_hit hB] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1

end Definition

section Prediction

 
noncomputable def prediction (P : Measure (ℕ → S)) (B : Set S) (n : ℕ) : (ℕ → S) → ℝ :=
  P[hit B n | prefixFiltration S n]

theorem ae_abs_prediction_le (n : ℕ) : ∀ᵐ ω ∂P, |prediction P B n ω| ≤ 1 :=
  ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all P (abs_hit_le n))

variable [IsProbabilityMeasure P]

 
theorem martingale_prediction (hP : IsCid P) (hB : MeasurableSet B) :
    Martingale (prediction P B) (prefixFiltration S) P := by
  refine martingale_nat (fun n => stronglyMeasurable_condExp) (fun n => integrable_condExp)
    fun n => ?_
  exact (isCid_iff_condExp.1 hP B hB n (n + 1) n.le_succ).symm.trans
    ((prefixFiltration S).condExp_condExp (hit B (n + 1)) n.le_succ).symm

 
theorem boundedMartingale_hit (hB : MeasurableSet B) :
    BoundedMartingale P (prefixFiltration S)
      (fun n ω => ∑ i ∈ Finset.range n, (hit B i ω - prediction P B i ω)) fun _ => 2 where
  start := ae_of_all _ fun ω => by simp
  adapted k := by
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
    have h1 := Finset.mem_range.1 hi
    exact (stronglyMeasurable_hit hB h1).sub
      (stronglyMeasurable_condExp.mono ((prefixFiltration S).mono h1.le))
  bound k := by
    filter_upwards [ae_abs_prediction_le (P := P) (B := B) k] with ω h1
    rw [Finset.sum_range_succ, add_sub_cancel_left, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [abs_hit_le (B := B) k ω])
  centred k := by
    have h1 : (fun ω => ∑ i ∈ Finset.range (k + 1), (hit B i ω - prediction P B i ω) -
        ∑ i ∈ Finset.range k, (hit B i ω - prediction P B i ω)) =
          hit B k - prediction P B k := by
      funext ω
      rw [Finset.sum_range_succ, add_sub_cancel_left, Pi.sub_apply]
    rw [h1]
    refine (condExp_sub (integrable_hit hB k) integrable_condExp _).trans ?_
    rw [condExp_of_stronglyMeasurable ((prefixFiltration S).le k) stronglyMeasurable_condExp
      integrable_condExp]
    exact ae_of_all _ fun ω => sub_self _




theorem ae_tendsto_frequency_of_isCid (hP : IsCid P) (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, Tendsto (fun n => frequency B n ω) atTop (𝓝 (limitFrequency B ω)) ∧
      Tendsto (fun n => prediction P B n ω) atTop (𝓝 (limitFrequency B ω)) := by
  have hbd : ⨆ n, eLpNorm (prediction P B n) 1 P < ∞ := by
    refine (iSup_le fun n => ?_).trans_lt ENNReal.one_lt_top
    have h1 := eLpNorm_le_of_ae_bound (p := 1) (f := prediction P B n)
      ((stronglyMeasurable_condExp.mono ((prefixFiltration S).le n)).aestronglyMeasurable)
      (ae_abs_prediction_le (P := P) (B := B) n)
    simpa using h1
  filter_upwards [(martingale_prediction hP hB).submartingale.ae_tendsto_limitProcess hbd,
    (boundedMartingale_hit (P := P) hB).ae_average] with ω h1 h2
  have h3 := h2.add h1.cesaro
  rw [zero_add] at h3
  have h4 : Tendsto (fun n => frequency B n ω) atTop
      (𝓝 ((prefixFiltration S).limitProcess (prediction P B) P ω)) := by
    refine h3.congr fun n => ?_
    rw [frequency_eq, smul_eq_mul, ← mul_add, ← Finset.sum_add_distrib]
    simp only [sub_add_cancel]
  have h5 : limitFrequency B ω = (prefixFiltration S).limitProcess (prediction P B) P ω :=
    h4.limsup_eq
  rw [h5]
  exact ⟨h4, h1⟩

 
theorem condExp_limitFrequency (hP : IsCid P) (hB : MeasurableSet B) (n : ℕ) :
    P[limitFrequency B | prefixFiltration S n] =ᵐ[P] prediction P B n := by
  have hm := martingale_prediction hP hB
  have h1 : P[limitFrequency B | prefixFiltration S n] =ᵐ[P]
      P[prediction P B n | prefixFiltration S n] := by
    refine tendsto_condExp_unique (fun k => prediction P B (n + k)) (fun _ => prediction P B n)
      _ _ (fun k => hm.integrable _) (fun _ => hm.integrable _) ?_
      (ae_of_all _ fun ω => tendsto_const_nhds) (fun _ => 1) (integrable_const _) (fun _ => 1)
      (integrable_const _) (fun k => ae_abs_prediction_le _) (fun _ => ae_abs_prediction_le _)
      fun k => ?_
    · filter_upwards [ae_tendsto_frequency_of_isCid hP hB] with ω hω
      exact hω.2.comp (tendsto_add_atTop_nat n |>.congr fun k => Nat.add_comm k n)
    · refine (hm.condExp_ae_eq (Nat.le_add_right n k)).trans ?_
      rw [condExp_of_stronglyMeasurable ((prefixFiltration S).le n) (hm.stronglyMeasurable n)
        (hm.integrable n)]
  refine h1.trans ?_
  rw [condExp_of_stronglyMeasurable ((prefixFiltration S).le n) (hm.stronglyMeasurable n)
    (hm.integrable n)]

end Prediction

section Error

 
noncomputable def samplingError (B : Set S) (n : ℕ) (ω : ℕ → S) : ℝ :=
  √n * (frequency B n ω - limitFrequency B ω)

theorem measurable_samplingError (hB : MeasurableSet B) (n : ℕ) : Measurable (samplingError B n) :=
  ((measurable_frequency hB n).sub (measurable_limitFrequency hB)).const_mul _

omit [MeasurableSpace S] in
theorem abs_samplingError_le (n : ℕ) (ω : ℕ → S) : |samplingError B n ω| ≤ √n := by
  rw [samplingError, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
  · linarith [frequency_nonneg (B := B) n ω, limitFrequency_le_one (B := B) ω]
  · linarith [frequency_le_one (B := B) n ω, limitFrequency_nonneg (B := B) ω]

 
theorem condExp_samplingError [IsProbabilityMeasure Q] (hB : MeasurableSet B) (n : ℕ) :
    Q[samplingError B n | prefixFiltration S n] =ᵐ[Q] fun ω =>
      √n * (frequency B n ω - (Q[limitFrequency B | prefixFiltration S n]) ω) := by
  have h1 : samplingError B n = √n • (frequency B n - limitFrequency B) := by
    funext ω
    rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, samplingError]
  rw [h1]
  refine (condExp_smul _ _ _).trans ?_
  filter_upwards [condExp_sub (integrable_frequency (P := Q) hB n)
    (integrable_limitFrequency (P := Q) hB) (prefixFiltration S n)] with ω hω
  rw [Pi.smul_apply, hω, Pi.sub_apply, smul_eq_mul, condExp_of_stronglyMeasurable
    ((prefixFiltration S).le n) (stronglyMeasurable_frequency hB n) (integrable_frequency hB n)]



theorem condExp_samplingError_of_isCid [IsProbabilityMeasure P] (hP : IsCid P)
    (hB : MeasurableSet B) (n : ℕ) :
    P[samplingError B n | prefixFiltration S n] =ᵐ[P] fun ω =>
      √n * (frequency B n ω - prediction P B n ω) := by
  filter_upwards [condExp_samplingError (Q := P) hB n, condExp_limitFrequency hP hB n]
    with ω h1 h2
  rw [h1, h2]

end Error

end CovarianceLoss.SequenceTransfer
