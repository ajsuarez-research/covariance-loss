import CovarianceLoss.GaussianInterval.ContinuationMoments













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.Interior
open scoped ENNReal Topology InnerProductSpace

universe u

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H} {B : ℝ}

section Blocks

variable {ν : Measure (ℕ → E)} [IsProbabilityMeasure ν] {n : ℕ} (h : DrawsFrom ν R.opinion n)
  (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)

include h ha hΦ hB

 
theorem sum_localized_increment_le_mul {G : Set (Fin n → E)} (hG : MeasurableSet G) (K : ℕ) :
    ∑ j ∈ Finset.range K, ∫ ω, G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) *
        ‖R.meanIncrement Φ (n + j) ω‖ ^ 2 ∂ν ≤
      B ^ 2 * ν.real {ω | samplePrefix n ω ∈ G} / (a + n + 1) := by
  have hm : MeasurableSet {ω : ℕ → E | samplePrefix n ω ∈ G} := measurable_samplePrefix n hG
  have hu0 (z : Fin n → E) : 0 ≤ G.indicator (fun _ => (1 : ℝ)) z :=
    indicator_nonneg (fun _ _ => zero_le_one) z
  have h1 := R.sum_localized_increment_le h ha hΦ hB hG K
  have h2 : 0 ≤ (∫ ω, G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) *
      featureVariance (R.opinion (n + K) (samplePrefix (n + K) ω)) Φ ∂ν) / (a + n + K + 1) :=
    div_nonneg (integral_nonneg fun ω => mul_nonneg (hu0 _) (featureVariance_nonneg hΦ hB _))
      (by positivity)
  refine (le_add_of_nonneg_right h2).trans (h1.trans ?_)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h3 : ∫ ω, G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) * B ^ 2 ∂ν =
      B ^ 2 * ν.real {ω | samplePrefix n ω ∈ G} := by
    rw [integral_mul_const, mul_comm, ← integral_indicator_one hm]
    rfl
  rw [← h3]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun ω => mul_nonneg (hu0 _) (featureVariance_nonneg hΦ hB _)) ?_
    (ae_of_all _ fun ω => mul_le_mul_of_nonneg_left (featureVariance_le_sq hB) (hu0 _))
  exact ((integrable_const (1 : ℝ)).indicator hm).mul_const _



theorem sum_increment_blocks_le {r N : ℕ} (hr : r ≤ N) {G : Set (Fin (n + r) → E)}
    (hG : MeasurableSet G) (hF : ∀ᵐ ω ∂ν, samplePrefix (n + r) ω ∈ G →
      ∀ k, r ≤ k → k < N → R.meanIncrement Φ (n + k) ω = 0) (K : ℕ) :
    ∑ j ∈ Finset.range K, ∫ ω, ‖R.meanIncrement Φ (n + j) ω‖ ^ 2 ∂ν ≤
      4 * B ^ 2 * r / (a + n + 1) ^ 2 +
        B ^ 2 * ν.real {ω | samplePrefix (n + r) ω ∉ G} / (a + n + r + 1) +
          B ^ 2 / (a + n + N + 1) := by
  set c : ℕ → ℝ := fun j => ∫ ω, ‖R.meanIncrement Φ (n + j) ω‖ ^ 2 ∂ν with hc
  have hc0 (j : ℕ) : 0 ≤ c j := integral_nonneg fun _ => sq_nonneg _
  have hB0 : 0 ≤ B := by
    obtain ⟨ω⟩ : Nonempty (ℕ → E) := nonempty_of_isProbabilityMeasure ν
    exact (norm_nonneg _).trans (hB (ω 0))
  have hs1 : ∑ j ∈ Finset.range r, c j ≤ 4 * B ^ 2 * r / (a + n + 1) ^ 2 := by
    have h1 (j : ℕ) : c j ≤ 4 * B ^ 2 / (a + n + 1) ^ 2 := by
      have h2 (ω : ℕ → E) : ‖R.meanIncrement Φ (n + j) ω‖ ^ 2 ≤ 4 * B ^ 2 / (a + n + 1) ^ 2 := by
        have h3 := R.norm_meanIncrement_le ha hΦ hB (n + j) ω
        have h4 : 2 * B / (a + (n + j : ℕ) + 1) ≤ 2 * B / (a + n + 1) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          push_cast
          linarith
        refine (pow_le_pow_left₀ (norm_nonneg _) (h3.trans h4) 2).trans_eq ?_
        rw [div_pow]
        ring
      have h5 := integral_mono_of_nonneg (μ := ν) (ae_of_all _ fun ω => sq_nonneg _)
        (integrable_const _) (ae_of_all _ h2)
      rwa [integral_const, probReal_univ, one_smul] at h5
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => h1 j).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]
    ring
  have hs2 : ∑ i ∈ Finset.range (N - r), c (r + i) ≤
      B ^ 2 * ν.real {ω | samplePrefix (n + r) ω ∉ G} / (a + n + r + 1) := by
    have h1 := R.sum_localized_increment_le_mul (n := n + r)
      (fun m hm => h m ((Nat.le_add_right n r).trans hm)) ha hΦ hB hG.compl (N - r)
    have h2 : (a + ((n + r : ℕ) : ℝ) + 1) = a + n + r + 1 := by
      push_cast
      ring
    rw [h2] at h1
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) h1
    refine (integral_congr_ae ?_).le
    filter_upwards [hF] with ω hω
    by_cases hg : samplePrefix (n + r) ω ∈ G
    · have h3 := hω hg (r + i) (Nat.le_add_right r i) (by
        have := Finset.mem_range.1 hi
        omega)
      have h4 : (Gᶜ).indicator (fun _ => (1 : ℝ)) (samplePrefix (n + r) ω) = 0 :=
        indicator_of_notMem (notMem_compl_iff.2 hg) _
      rw [h3, h4, norm_zero, zero_mul, zero_pow two_ne_zero]
    · have h4 : (Gᶜ).indicator (fun _ => (1 : ℝ)) (samplePrefix (n + r) ω) = 1 :=
        indicator_of_mem hg _
      rw [h4, one_mul, Nat.add_assoc]
  have hs3 (K : ℕ) : ∑ i ∈ Finset.range K, c (N + i) ≤ B ^ 2 / (a + n + N + 1) := by
    have h1 := R.sum_localized_increment_le_mul (n := n + N)
      (fun m hm => h m ((Nat.le_add_right n N).trans hm)) ha hΦ hB MeasurableSet.univ K
    have h2 : (a + ((n + N : ℕ) : ℝ) + 1) = a + n + N + 1 := by
      push_cast
      ring
    simp only [mem_univ, ofPred_true, probReal_univ, mul_one, indicator_univ, one_mul, h2,
      Nat.add_assoc n N] at h1
    exact h1
  have h1 : ∑ j ∈ Finset.range K, c j ≤ ∑ j ∈ Finset.range (r + ((N - r) + K)), c j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ => hc0 j
  refine h1.trans ?_
  rw [Finset.sum_range_add, Finset.sum_range_add, ← add_assoc]
  refine add_le_add (add_le_add hs1 hs2) ?_
  have h2 (i : ℕ) : r + (N - r + i) = N + i := by omega
  simp only [h2]
  exact hs3 K

end Blocks

section Terminal

variable [StandardBorelSpace E] [Nonempty E] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] (ha : 0 < a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)

include ha hΦ hB

 
theorem integral_sq_terminal_error_le_of_sum (n : ℕ) (x : Fin n → E) {c : ℝ}
    (h : ∀ K, ∑ j ∈ Finset.range K, ∫ ω, ‖R.meanIncrement Φ (n + j) ω‖ ^ 2
      ∂(R.specifiedContinuation n x) ≤ c) :
    ∫ y, ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖ ^ 2
      ∂(continuation (R.future n) x) ≤ c := by
  have hj : Measurable (joinedPath x) := (measurable_joinedPath n).comp measurable_prodMk_left
  have hi : Integrable Φ (R.opinion n x) :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  set F : ℕ → (ℕ → E) → ℝ := fun K y =>
    ‖R.meanFeature Φ (n + K) (joinedHistory x K y) - ∫ z, Φ z ∂R.opinion n x‖ ^ 2 with hFdef
  have hpre (K : ℕ) (y : ℕ → E) : samplePrefix (n + K) (joinedPath x y) = joinedHistory x K y :=
    samplePrefix_joinedPath x y K
  have hmF (K : ℕ) : StronglyMeasurable (F K) := by
    have h1 : Measurable fun y : ℕ → E => joinedHistory x K y := by
      have h2 := (measurable_samplePrefix (n + K)).comp hj
      rwa [show samplePrefix (n + K) ∘ joinedPath x = fun y => joinedHistory x K y from
        funext (hpre K)] at h2
    exact (((R.stronglyMeasurable_meanFeature hΦ (n + K)).comp_measurable h1).sub
      stronglyMeasurable_const).norm.pow 2
  have hbF (K : ℕ) (y : ℕ → E) : ‖F K y‖ ≤ (B + B) ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (R.norm_meanFeature_le hB _ _) (R.norm_meanFeature_le hB n x))) 2
  have hlim : ∀ᵐ y ∂continuation (R.future n) x, Tendsto (fun K => F K y) atTop
      (𝓝 (‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖ ^ 2)) := by
    filter_upwards [R.tendsto_terminalFeature ha n x hΦ hi] with y hy
    exact ((hy.sub_const _).norm).pow 2
  have h1 := tendsto_integral_of_dominated_convergence (fun _ => (B + B) ^ 2)
    (fun K => (hmF K).aestronglyMeasurable) (integrable_const _)
    (fun K => ae_of_all _ (hbF K)) hlim
  refine le_of_tendsto' h1 fun K => ?_
  refine le_trans (le_of_eq ?_) (h K)
  rw [← R.integral_sq_meanFeature_eq_sum (R.drawsFrom_specifiedContinuation n x) ha.le hΦ hB K,
    R.specifiedContinuation_apply, integral_map hj.aemeasurable]
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hpre, samplePrefix_joinedPath_self]
    rfl
  · exact (((((R.stronglyMeasurable_meanFeature hΦ (n + K)).comp_measurable
      (measurable_samplePrefix _)).sub ((R.stronglyMeasurable_meanFeature hΦ n).comp_measurable
        (measurable_samplePrefix _))).norm).pow 2).aestronglyMeasurable



theorem integral_sq_terminal_error_le_blocks {n : ℕ} {x : Fin n → E} {r N : ℕ} (hr : r ≤ N)
    {G : Set (Fin (n + r) → E)} (hG : MeasurableSet G)
    (hF : ∀ y : ℕ → E, joinedHistory x r y ∈ G → ∀ k, r ≤ k → k < N →
      R.opinion (n + (k + 1)) (joinedHistory x (k + 1) y) =
        R.opinion (n + k) (joinedHistory x k y)) :
    ∫ y, ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖ ^ 2
      ∂(continuation (R.future n) x) ≤
      4 * B ^ 2 * r / (a + n + 1) ^ 2 +
        B ^ 2 * (continuation (R.future n) x).real {y | joinedHistory x r y ∉ G} /
          (a + n + r + 1) + B ^ 2 / (a + n + N + 1) := by
  have hj : Measurable (joinedPath x) := (measurable_joinedPath n).comp measurable_prodMk_left
  have hpre (K : ℕ) (y : ℕ → E) : samplePrefix (n + K) (joinedPath x y) = joinedHistory x K y :=
    samplePrefix_joinedPath x y K
  have hm : MeasurableSet {ω : ℕ → E | samplePrefix (n + r) ω ∉ G} :=
    measurable_samplePrefix _ hG.compl
  have h1 : (R.specifiedContinuation n x).real {ω | samplePrefix (n + r) ω ∉ G} =
      (continuation (R.future n) x).real {y | joinedHistory x r y ∉ G} := by
    rw [R.specifiedContinuation_apply, map_measureReal_apply hj hm]
    refine congrArg _ (ext fun y => ?_)
    simp only [mem_preimage, mem_ofPred_eq, hpre]
  refine R.integral_sq_terminal_error_le_of_sum ha hΦ hB n x fun K => ?_
  rw [← h1]
  refine R.sum_increment_blocks_le (R.drawsFrom_specifiedContinuation n x) ha.le hΦ hB hr hG ?_ K
  have h2 : MeasurableSet {ω : ℕ → E | samplePrefix (n + r) ω ∈ G →
      ∀ k, r ≤ k → k < N → R.meanIncrement Φ (n + k) ω = 0} := by
    have h3 (k : ℕ) : MeasurableSet {ω : ℕ → E | R.meanIncrement Φ (n + k) ω = 0} :=
      (((R.stronglyMeasurable_meanFeature hΦ (n + k + 1)).comp_measurable
        (measurable_samplePrefix _)).sub ((R.stronglyMeasurable_meanFeature hΦ
          (n + k)).comp_measurable (measurable_samplePrefix _))).measurable
        (measurableSet_singleton 0)
    have h4 : {ω : ℕ → E | samplePrefix (n + r) ω ∈ G →
        ∀ k, r ≤ k → k < N → R.meanIncrement Φ (n + k) ω = 0} =
        {ω | samplePrefix (n + r) ω ∉ G} ∪ ⋂ k, ⋂ (_ : r ≤ k), ⋂ (_ : k < N),
          {ω | R.meanIncrement Φ (n + k) ω = 0} := by
      ext ω
      simp only [mem_ofPred_eq, mem_union, mem_iInter]
      exact imp_iff_not_or
    rw [h4]
    exact hm.union (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => h3 k)
  rw [R.specifiedContinuation_apply, ae_map_iff hj.aemeasurable h2]
  refine ae_of_all _ fun y hy k hk1 hk2 => ?_
  have h5 := hF y (by rwa [hpre] at hy) k hk1 hk2
  have h6 := hpre (k + 1) y
  have h7 := hpre k y
  change R.meanFeature Φ (n + (k + 1)) (samplePrefix (n + (k + 1)) (joinedPath x y)) -
    R.meanFeature Φ (n + k) (samplePrefix (n + k) (joinedPath x y)) = 0
  rw [h6, h7, meanFeature, meanFeature, h5, sub_self]

end Terminal

section Avoids

variable [StandardBorelSpace E] [Nonempty E]



theorem real_avoids_le {n : ℕ} {x : Fin n → E} {A : Set E} (hA : MeasurableSet A) {δ : ℝ}
    (hδ : δ ≤ 1) {r : ℕ} (h : ∀ k < r, ∀ y : ℕ → E,
      δ ≤ (R.opinion (n + k) (joinedHistory x k y)).real A) :
    (continuation (R.future n) x).real {y | ∀ i < r, y i ∉ A} ≤ (1 - δ) ^ r := by
  classical
  set Ψ : ∀ j, History (Fin n → E) E j → ℝ := fun j w => if ∀ i : Fin j, w.2 i ∉ A then 1 else 0
    with hΨdef
  have hm (j : ℕ) : Measurable (Ψ j) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have h1 : {w : History (Fin n → E) E j | ∀ i : Fin j, w.2 i ∉ A} =
        ⋂ i : Fin j, {w | w.2 i ∉ A} := by
      ext w
      simp
    rw [h1]
    have h2 (i : Fin j) : MeasurableSet ((fun w : History (Fin n → E) E j => w.2 i) ⁻¹' Aᶜ) :=
      ((measurable_pi_apply i).comp measurable_snd) hA.compl
    exact MeasurableSet.iInter h2
  have hb (j : ℕ) (w : History (Fin n → E) E j) : |Ψ j w| ≤ 1 := by
    simp only [hΨdef]
    split_ifs <;> simp
  have h0 (j : ℕ) (w : History (Fin n → E) E j) : 0 ≤ Ψ j w := by
    simp only [hΨdef]
    split_ifs <;> simp
  have hms (j : ℕ) : MeasurableSet {y : ℕ → E | ∀ i < j, y i ∉ A} := by
    have h1 : {y : ℕ → E | ∀ i < j, y i ∉ A} = ⋂ i, ⋂ (_ : i < j), (fun y => y i) ⁻¹' Aᶜ := by
      ext y
      simp
    rw [h1]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurable_pi_apply i hA.compl
  have hreal (j : ℕ) : (continuation (R.future n) x).real {p | ∀ i < j, p i ∉ A} =
      ∫ p, Ψ j (withStart x j p) ∂(continuation (R.future n) x) := by
    rw [← integral_indicator_one (hms j)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have h1 : (∀ i : Fin j, (withStart x j p).2 i ∉ A) ↔ ∀ i < j, p i ∉ A :=
      ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩
    by_cases h : ∀ i < j, p i ∉ A
    · rw [indicator_of_mem h]
      simp only [hΨdef, h1]
      rw [ite_eq_left h]
      rfl
    · rw [indicator_of_notMem h]
      simp only [hΨdef, h1]
      rw [ite_eq_right h]
  induction r with
  | zero => simp
  | succ r ih =>
    have ih' := ih fun k hk => h k (hk.trans (Nat.lt_succ_self r))
    rw [hreal, integral_withStart_succ (R.future n) x r (hm (r + 1)) (hb (r + 1)), pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih' (sub_nonneg.2 hδ))
    rw [hreal, ← integral_mul_const]
    have hsplit (p : ℕ → E) (y : E) : Ψ (r + 1) (append (withStart x r p, y)) =
        Ψ r (withStart x r p) * Aᶜ.indicator 1 y := by
      have h1 : (∀ i : Fin (r + 1), (append (withStart x r p, y)).2 i ∉ A) ↔
          (∀ i : Fin r, (withStart x r p).2 i ∉ A) ∧ y ∉ A := by
        rw [Fin.forall_fin_succ']
        refine and_congr (forall_congr' fun i => ?_) ?_
        · simp [append]
        · simp [append]
      simp only [hΨdef, h1]
      by_cases h2 : ∀ i : Fin r, (withStart x r p).2 i ∉ A <;> by_cases h3 : y ∈ A <;>
        simp [h2, h3]
    simp only [hsplit]
    have hmr : AEStronglyMeasurable (fun p => Ψ r (withStart x r p))
        (continuation (R.future n) x) :=
      ((hm r).comp (measurable_withStart x r)).aestronglyMeasurable
    have hbr (p : ℕ → E) : ‖Ψ r (withStart x r p)‖ ≤ 1 := hb r _
    refine integral_mono_of_nonneg (ae_of_all _ fun p => ?_)
      ((Integrable.of_bound hmr 1 (ae_of_all _ hbr)).mul_const _) (ae_of_all _ fun p => ?_)
    · exact integral_nonneg fun y => mul_nonneg (h0 _ _)
        (indicator_nonneg (fun _ _ => zero_le_one) _)
    · simp only
      rw [integral_const_mul, integral_indicator_one hA.compl]
      refine mul_le_mul_of_nonneg_left ?_ (h0 _ _)
      have := R.markov_opinion (n + r)
      have h2 : (R.future n r) (withStart x r p) = R.opinion (n + r) (joinedHistory x r p) := rfl
      rw [h2, probReal_compl_eq_one_sub hA]
      linarith [h r (Nat.lt_succ_self r) p]

end Avoids

end HarmonicRule

end CovarianceLoss.GaussianInterval
