import CovarianceLoss.GaussianInterval.UrnState










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling HarmonicRule
open scoped ENNReal Topology

universe u

section Draws

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

 
theorem ae_forall_mem_stickDraws {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    {D : Set E} (hD : MeasurableSet D) (hq : ∀ᵐ y ∂q, y ∈ D) :
    ∀ᵐ u ∂(drawSequence E ∘ₘ stickLaw s hs q), ∀ i, u i ∈ D := by
  have h1 : evaluation E ∘ₘ stickLaw s hs q = q :=
    mixture_eq_of_mean q fun _ hA => cell_mean hs q hA
  have h2 : ∀ᵐ m ∂(stickLaw s hs q), ∀ᵐ y ∂(evaluation E m), y ∈ D :=
    Measure.ae_ae_of_ae_comp (by rwa [h1])
  have h3 : MeasurableSet {u : ℕ → E | ∀ i, u i ∈ D} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i hD
  refine Measure.ae_comp_of_ae_ae h3 ?_
  filter_upwards [h2] with m hm
  rw [drawSequence_apply]
  exact ae_all_iff.2 fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => (m : Measure E)) i).quasiMeasurePreserving.ae
      hm

theorem measurableSet_infinite_selected :
    MeasurableSet {ξ : ℕ → Bool | {l | ξ l = true}.Infinite} := by
  have h1 : {ξ : ℕ → Bool | {l | ξ l = true}.Infinite} =
      limsup (fun l => {ξ : ℕ → Bool | ξ l = true}) atTop := by
    ext ξ
    rw [mem_limsup_iff_frequently_mem, Nat.frequently_atTop_iff_infinite]
    rfl
  rw [h1]
  exact MeasurableSet.measurableSet_limsup fun l => measurableSet_apply_eq true l



theorem ae_twoUrns {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (q p : Measure E) [IsProbabilityMeasure q]
    [IsProbabilityMeasure p] {A : Set E} (hA : MeasurableSet A) (hq : ∀ᵐ y ∂q, y ∈ A)
    (hp : ∀ᵐ y ∂p, y ∉ A) :
    ∀ᵐ t ∂(twoUrns hs hr q p),
      {l | t.1.2 l = true}.Infinite ∧ (∀ i, t.2.1 i ∈ A) ∧ ∀ i, t.2.2 i ∉ A := by
  have := isProbabilityMeasureBeta hs hr
  have h1 : ∀ᵐ t ∂(betaMeasure s r ⊗ₘ coinSequence), {l | t.2 l = true}.Infinite := by
    refine Measure.ae_compProd_of_ae_ae (measurable_snd measurableSet_infinite_selected) ?_
    filter_upwards [beta_open_interval s r] with w hw
    exact ae_infinite_coinSequence hw.1
  have h2 := ae_forall_mem_stickDraws hs q hA hq
  have h3 := ae_forall_mem_stickDraws hr p hA.compl hp
  unfold twoUrns
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h2),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h3)]
    with t ht1 ht2 ht3
  exact ⟨ht1, ht2, ht3⟩

end Draws

namespace HarmonicRule

section Freeze

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) {S : ∀ n, Set (Fin n → E)}
  (hS : ∀ n, MeasurableSet (S n)) (ha : 0 ≤ a) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

theorem freeze_meanFeature (Φ : E → H) (n : ℕ) (x : Fin n → E) :
    (R.freeze hS ha).meanFeature Φ n x = stopAt S (R.meanFeature Φ) n x := by
  rw [meanFeature, freeze_opinion, frozenOpinion_eq_stopAt]
  exact (stopAt_comp (fun μ : Measure E => ∫ y, Φ y ∂μ) n x).symm

end Freeze

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E} [DecidablePred (· ∈ A)]
  (hA : MeasurableSet A) [IsProbabilityMeasure Q₀[|A]] [IsProbabilityMeasure Q₀[|Aᶜ]]
  (hη : 0 < a * Q₀.real A) (hb : 0 < a * Q₀.real Aᶜ) {n : ℕ} {x : Fin n → E}

omit [DecidablePred (· ∈ A)] in
include hA in
 
theorem continuation_polyaRule_eq_twoUrns :
    continuation ((polyaRule Q₀ ha).future n) x =
      (twoUrns hη (by positivity : 0 < a * Q₀.real Aᶜ + n) Q₀[|A]
        ((polyaRule Q₀[|Aᶜ] hb).opinion n x)).map fun t => interleave t.1.2 t.2.1 t.2.2 := by
  have h1 : a * Q₀.real A + (a * Q₀.real Aᶜ + n) = a + n := by
    have h2 : Q₀.real A + Q₀.real Aᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hA, probReal_univ]
    linear_combination a * h2
  rw [map_interleave_twoUrns hη _ _ _ ((polyaRule Q₀ ha).opinion n x)
    (by rw [h1]; exact smul_opinion_eq_add Q₀ ha hA hb x), continuation_polyaRule_eq]
  rw [stickLaw_congr h1.symm rfl]

omit [IsProbabilityMeasure Q₀] [Nonempty E] [IsProbabilityMeasure Q₀[|A]] in
include hA in
 
theorem ae_notMem_opinion_compl (hx : hitCount A x = 0) :
    ∀ᵐ y ∂((polyaRule Q₀[|Aᶜ] hb).opinion n x), y ∉ A := by
  have h1 : ((polyaRule Q₀[|Aᶜ] hb).opinion n x).real A = 0 := by
    rw [polyaRule_real _ hb hA, hx]
    have h2 : (Q₀[|Aᶜ]).real A = 0 := by
      rw [measureReal_def, cond_apply hA.compl, compl_inter_self, measure_empty, mul_zero,
        ENNReal.toReal_zero]
    rw [h2]
    simp
  have h3 : ((polyaRule Q₀[|Aᶜ] hb).opinion n x) A = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h1
  exact measure_eq_zero_iff_ae_notMem.1 h3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}
  (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B)

include hΦ hB in


theorem integral_terminalFeature_triggerRule (hx : hitCount A x = 0) (j : ℕ) {φ : H → ℝ}
    (hφ : Continuous φ) {C : ℝ} (hC : ∀ z, |φ z| ≤ C) :
    ∫ y, φ ((triggerRule Q₀ ha hA (j + 1)).terminalFeature Φ n x y)
        ∂(continuation ((triggerRule Q₀ ha hA (j + 1)).future n) x) =
      ∫ t, φ ((polyaRule Q₀ ha).meanFeature Φ (n + (misses t.1.2 j + (j + 1)))
          (joinedHistory x (misses t.1.2 j + (j + 1)) (interleave t.1.2 t.2.1 t.2.2)))
        ∂(twoUrns hη (by positivity : 0 < a * Q₀.real Aᶜ + n) Q₀[|A]
          ((polyaRule Q₀[|Aᶜ] hb).opinion n x)) := by
  set T := triggerRule Q₀ ha hA (j + 1) with hT
  set R := polyaRule Q₀ ha with hR
  have hS := measurableSet_visited hA (j + 1)
  set Ψ : ∀ m, (Fin m → E) → ℝ := fun m z => φ (R.meanFeature Φ m z) with hΨ
  have hΨm (m : ℕ) : Measurable (Ψ m) :=
    hφ.measurable.comp (R.stronglyMeasurable_meanFeature hΦ m).measurable
  have hst (m : ℕ) (z : Fin m → E) : |stopAt (visited A (j + 1)) Ψ m z| ≤ C :=
    stopAt_induction (p := fun c : ℝ => |c| ≤ C) (fun x => hC _) (fun m x _ => hC _) m z
  have hjm (K : ℕ) : Measurable fun p : ℕ → E => joinedHistory x K p :=
    (measurable_fin_append n K).comp (measurable_const.prodMk
      (Measurable.of_eval fun i => measurable_pi_apply i.val))
  have hm (K : ℕ) : Measurable fun p : ℕ → E =>
      stopAt (visited A (j + 1)) Ψ (n + K) (joinedHistory x K p) :=
    (measurable_stopAt hS hΨm (n + K)).comp (hjm K)
  have := T.markov_opinion n
  have hi : Integrable Φ (T.opinion n x) :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 : Tendsto (fun K => ∫ p, stopAt (visited A (j + 1)) Ψ (n + K) (joinedHistory x K p)
      ∂(continuation (T.future n) x)) atTop
        (𝓝 (∫ y, φ (T.terminalFeature Φ n x y) ∂(continuation (T.future n) x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun K => (hm K).aestronglyMeasurable) (integrable_const C)
      (fun K => ae_of_all _ fun p => hst _ _) ?_
    filter_upwards [T.tendsto_terminalFeature ha n x hΦ hi] with y hy
    refine ((hφ.tendsto _).comp hy).congr fun K => ?_
    have h2 : ∫ z, Φ z ∂(T.future n K (withStart x K y)) =
        T.meanFeature Φ (n + K) (joinedHistory x K y) := rfl
    rw [Function.comp_apply, h2, hT, triggerRule, freeze_meanFeature]
    exact (stopAt_comp φ (n + K) (joinedHistory x K y)).symm
  have hr : 0 < a * Q₀.real Aᶜ + n := by positivity
  have hq : ∀ᵐ y ∂(Q₀[|A]), y ∈ A := ae_cond_mem hA
  have hmi : Measurable fun t : (ℝ × (ℕ → Bool)) × (ℕ → E) × (ℕ → E) =>
      interleave t.1.2 t.2.1 t.2.2 :=
    measurable_interleave.comp (measurable_fst.snd.prodMk measurable_snd)
  have h3 : Tendsto (fun K => ∫ t, stopAt (visited A (j + 1)) Ψ (n + K)
      (joinedHistory x K (interleave t.1.2 t.2.1 t.2.2)) ∂(twoUrns hη hr Q₀[|A]
        ((polyaRule Q₀[|Aᶜ] hb).opinion n x))) atTop
      (𝓝 (∫ t, φ (R.meanFeature Φ (n + (misses t.1.2 j + (j + 1)))
          (joinedHistory x (misses t.1.2 j + (j + 1)) (interleave t.1.2 t.2.1 t.2.2)))
        ∂(twoUrns hη hr Q₀[|A] ((polyaRule Q₀[|Aᶜ] hb).opinion n x)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun K => ((hm K).comp hmi).aestronglyMeasurable) (integrable_const C)
      (fun K => ae_of_all _ fun t => hst _ _) ?_
    filter_upwards [ae_twoUrns hη hr Q₀[|A] ((polyaRule Q₀[|Aᶜ] hb).opinion n x) hA hq
      (ae_notMem_opinion_compl Q₀ hA hb hx)] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (misses t.1.2 j + (j + 1))] with K hK
    exact (stopAt_visited_interleave (Ψ := Ψ) hx ht.1 ht.2.1 ht.2.2 j hK).symm
  refine tendsto_nhds_unique h1 (h3.congr fun K => ?_)
  rw [R.integral_stopAt_eq_of_opinion_eq (Q := T) hS hΨm
    (fun m z hz => R.frozenOpinion_of_notMem hS hz) (fun m z => hC _) x K,
    continuation_polyaRule_eq_twoUrns Q₀ ha hA hη hb,
    integral_map hmi.aemeasurable (hm K).aestronglyMeasurable]

end HarmonicRule

end CovarianceLoss.GaussianInterval
