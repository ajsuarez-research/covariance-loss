import CovarianceLoss.WeakGraph

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)

noncomputable def specifiedContinuation (n : ℕ) : Kernel (Fin n → E) (ℕ → E) :=
  (Kernel.id ×ₖ continuationKernel (R.future n)).map fun p ↦ joinedPath p.1 p.2

theorem specifiedContinuation_apply (n : ℕ) (x : Fin n → E) :
    R.specifiedContinuation n x = (continuation (R.future n) x).map (joinedPath x) := by
  have hm := measurable_joinedPath (E := E) n
  rw [specifiedContinuation, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    continuationKernel_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl

instance specifiedContinuation_markov (n : ℕ) : IsMarkovKernel (R.specifiedContinuation n) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have hm : Measurable (joinedPath x) :=
    (measurable_joinedPath n).comp measurable_prodMk_left
  rw [R.specifiedContinuation_apply, Measure.map_apply hm MeasurableSet.univ]
  simp

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

noncomputable def startProbability : ProbabilityMeasure E :=
  ⟨R.opinion 0 Fin.elim0, inferInstance⟩

noncomputable def occupation : (ℕ → E) → ProbabilityMeasure E :=
  occupationLimit R.startProbability

theorem measurable_occupation : Measurable R.occupation :=
  measurable_occupationLimit _

omit [StandardBorelSpace E] [Nonempty E] [PolishSpace E] in
theorem occupation_fallback {y : ℕ → E}
    (h : ¬∃ p, Tendsto (fun k ↦ empiricalProbability k y) atTop (𝓝 p)) :
    (R.occupation y : Measure E) = R.opinion 0 Fin.elim0 := by
  rw [occupation, occupationLimit_default _ h]
  rfl

omit [StandardBorelSpace E] [Nonempty E] in
theorem occupation_iid (P : Measure E) [IsProbabilityMeasure P] :
    ∀ᵐ y ∂Measure.infinitePi (fun _ : ℕ ↦ P), (R.occupation y : Measure E) = P := by
  filter_upwards [ae_empiricalProbability_iid P] with y h
  rw [occupation, occupationLimit_eq _ h]
  rfl

noncomputable def occupationPosterior (n : ℕ) : Kernel (Fin n → E) (ProbabilityMeasure E) :=
  (R.specifiedContinuation n).map R.occupation

theorem occupationPosterior_apply (n : ℕ) (x : Fin n → E) :
    R.occupationPosterior n x =
      (continuation (R.future n) x).map (R.occupation ∘ joinedPath x) := by
  have hm : Measurable (joinedPath x) :=
    (measurable_joinedPath n).comp measurable_prodMk_left
  rw [occupationPosterior, Kernel.map_apply _ R.measurable_occupation,
    R.specifiedContinuation_apply, Measure.map_map R.measurable_occupation hm]

instance occupationPosterior_markov (n : ℕ) : IsMarkovKernel (R.occupationPosterior n) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [occupationPosterior, Kernel.map_apply _ R.measurable_occupation,
    Measure.map_apply R.measurable_occupation MeasurableSet.univ]
  simp

variable (ha : 0 < a)

theorem occupation_eq_posteriorMean (n : ℕ) (x : Fin n → E) :
    ∀ᵐ y ∂continuation (R.future n) x,
      (R.occupation (joinedPath x y) : Measure E) = R.posteriorMean ha n x y := by
  filter_upwards [R.ae_weak_limits ha n x] with y h
  rw [occupation, occupationLimit_eq _ h.1]
  rfl

include ha in
theorem occupationPosterior_barycenter (n : ℕ) (x : Fin n → E) :
    evaluation E ∘ₘ R.occupationPosterior n x = R.opinion n x := by
  have hm : Measurable (joinedPath x) :=
    (measurable_joinedPath n).comp measurable_prodMk_left
  rw [R.occupationPosterior_apply, Measure.bind_map (R.measurable_occupation.comp hm).aemeasurable
    (evaluation E).aemeasurable]
  exact (Measure.bind_congr_right (R.occupation_eq_posteriorMean ha n x)).trans
    (R.posteriorMean_barycenter ha n x)

include ha in
theorem occupation_limits (n : ℕ) (x : Fin n → E) :
    ∀ᵐ y ∂continuation (R.future n) x,
      Tendsto (fun k ↦ empiricalProbability k (joinedPath x y)) atTop
        (𝓝 (R.occupation (joinedPath x y))) ∧
      Tendsto (fun k ↦ R.futureProbability n x k y) atTop
        (𝓝 (R.occupation (joinedPath x y))) := by
  filter_upwards [R.ae_weak_limits ha n x] with y h
  have he := occupationLimit_eq R.startProbability h.1
  unfold occupation
  rw [he]
  exact h

include ha in
theorem occupation_feature (n : ℕ) (x : Fin n → E)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    ∀ᵐ y ∂continuation (R.future n) x,
      let q := (R.occupation (joinedPath x y) : Measure E)
      MemLp Φ 2 q ∧ R.terminalFeature Φ n x y = ∫ z, Φ z ∂q ∧
      Tendsto (fun k ↦ ∫ z, Φ z ∂R.future n k (withStart x k y)) atTop (𝓝 (∫ z, Φ z ∂q)) ∧
      ((∃ B, ∀ z, ‖Φ z‖ ≤ B) → empiricalFeature Φ (joinedPath x y) = ∫ z, Φ z ∂q) := by
  have hi' := hi.integrable (by norm_num)
  filter_upwards [R.occupation_eq_posteriorMean ha n x, R.posteriorMean_memLp ha n x hΦ hi,
    R.posteriorMean_feature ha n x hΦ hi', R.posteriorMean_limits ha n x hΦ hi'] with y h hm hf ht
  dsimp only
  rw [h]
  exact ⟨hm, hf.2, ht.2.1, fun hb ↦ (ht.2.2 hb).2⟩

end CovarianceLoss.GaussianInterval.HarmonicRule
