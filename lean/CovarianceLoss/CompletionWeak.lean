import CovarianceLoss.CompletionMoments
import CovarianceLoss.ConditionalSecond

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology Real

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

theorem memLp_scaledCompletionLaw (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    MemLp id 2 (R.scaledCompletionLaw ha Φ n x k : Measure H) := by
  have hZ := (R.jointLaw_scaled_completion ha n x hΦ hi k).1 k
  rw [R.scaledCompletionLaw_map ha n x hΦ k]
  exact (memLp_map_measure_iff stronglyMeasurable_id.aestronglyMeasurable
    hZ.aestronglyMeasurable.aemeasurable).2 hZ

theorem completion_weak_imp_loss
    (hΦ : StronglyMeasurable Φ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (x : ∀ i, Fin (n i) → E) (hi : ∀ i, MemLp Φ 2 (R.opinion (n i) (x i))) (k : ℕ → ℕ)
    {G : ProbabilityMeasure H} (hg : MemLp id 2 (G : Measure H))
    (hv : Tendsto (fun i ↦ featureVariance (R.opinion (n i) (x i)) Φ)
      atTop (𝓝 (∫ z, ‖z‖ ^ 2 ∂(G : Measure H))))
    (hw : Tendsto (fun i ↦ R.scaledCompletionLaw ha Φ (n i) (x i) (k i)) atTop (𝓝 G)) :
    Tendsto (fun i ↦ R.prefixLoss Φ (n i) (x i) (k i)) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ wassersteinTwo (R.scaledCompletionLaw ha Φ (n i) (x i) (k i) : Measure H)
      (G : Measure H)) atTop (𝓝 0) := by
  have hz (i : ℕ) := R.memLp_scaledCompletionLaw ha (n i) (x i) hΦ (hi i) (k i)
  have hs := ((tendsto_nat_div_add ha).comp hn).mul hv
  rw [one_mul] at hs
  have he := tendsto_second_of_weak_upper hw hg hz hs (fun i ↦ by
    rw [R.scaledCompletion_second ha (n i) (x i) hΦ (hi i) (k i)]
    exact sub_le_self _ ((sq_nonneg _).trans
      (R.completion_transport ha (n i) (x i) hΦ (hi i) (k i)).2.1))
  refine ⟨?_, (tendsto_wassersteinTwo_iff_weak_second hg hz).mpr ⟨hw, he⟩⟩
  have h := hs.sub he
  rw [sub_self] at h
  refine h.congr fun i ↦ ?_
  rw [R.scaledCompletion_second ha (n i) (x i) hΦ (hi i) (k i),
    Function.comp_apply, sub_sub_cancel]

theorem completion_iff_loss_of_weak_stick
    (hΦ : StronglyMeasurable Φ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (x : ∀ i, Fin (n i) → E) (hi : ∀ i, MemLp Φ 2 (R.opinion (n i) (x i))) (k : ℕ → ℕ)
    {G : ProbabilityMeasure H} (hg : MemLp id 2 (G : Measure H))
    (hv : Tendsto (fun i ↦ featureVariance (R.opinion (n i) (x i)) Φ)
      atTop (𝓝 (∫ z, ‖z‖ ^ 2 ∂(G : Measure H))))
    (ht : Tendsto (fun i ↦ R.scaledStickLaw ha Φ (n i) (x i)) atTop (𝓝 G)) :
    let Z := fun i ↦ R.scaledCompletionLaw ha Φ (n i) (x i) (k i)
    let D := fun i ↦ R.prefixLoss Φ (n i) (x i) (k i)
    (Tendsto Z atTop (𝓝 G) ↔ Tendsto D atTop (𝓝 0)) ∧
      (Tendsto (fun i ↦ wassersteinTwo (Z i : Measure H) (G : Measure H)) atTop (𝓝 0) ↔
        Tendsto D atTop (𝓝 0)) := by
  intro Z D
  have hw := R.completion_weak_imp_loss ha hΦ hn x hi k hg hv
  have hZ (hd : Tendsto D atTop (𝓝 0)) : Tendsto Z atTop (𝓝 G) := by
    apply tendsto_weak_of_transport ht
    have h := ENNReal.tendsto_ofReal hd
    rw [ENNReal.ofReal_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le) ?_
    intro i
    obtain ⟨hf, hu, _⟩ := R.completion_transport ha (n i) (x i) hΦ (hi i) (k i)
    rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hu
    exact (ENNReal.ofReal_toReal hf).symm.le.trans (ENNReal.ofReal_le_ofReal hu)
  exact ⟨⟨fun h ↦ (hw h).1, hZ⟩, fun h ↦ (hw (tendsto_weak_of_wassersteinTwo h)).1,
    fun h ↦ (hw (hZ h)).2⟩

end CovarianceLoss.GaussianInterval.HarmonicRule
