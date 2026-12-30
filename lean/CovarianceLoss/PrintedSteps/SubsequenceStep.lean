import CovarianceLoss.GaussianInterval.WindowJointLimit
















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

section Principle

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]



theorem infinitePi_le_dist_eq {F : Type*} [PseudoMetricSpace F] {X : ∀ n, Ω n → F}
    (hX : ∀ n, StronglyMeasurable (X n)) (x : F) (δ : ℝ) (n : ℕ) :
    Measure.infinitePi μ {ω | δ ≤ dist (X n (ω n)) x} = μ n {ω | δ ≤ dist (X n ω) x} :=
  (measurePreserving_eval_infinitePi μ n).measure_preimage (measurableSet_le measurable_const
    ((hX n).dist stronglyMeasurable_const).measurable).nullMeasurableSet




theorem tendsto_measure_of_forall_seq {F G : Type*} [PseudoMetricSpace F] [PseudoMetricSpace G]
    {W : ∀ n, Ω n → F} (hW : ∀ n, StronglyMeasurable (W n)) {S : Set F} (hS : ∀ n ω, W n ω ∈ S)
    {p : F}
    (hp : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => μ n {ω | δ ≤ dist (W n ω) p}) atTop (𝓝 0))
    {f : ℕ → F → G} (hf : ∀ n, StronglyMeasurable fun ω => f n (W n ω)) {c : G}
    (hlim : ∀ ns : ℕ → ℕ, StrictMono ns → ∀ w : ℕ → F, (∀ i, w i ∈ S) → Tendsto w atTop (𝓝 p) →
      Tendsto (fun i => f (ns i) (w i)) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε ≤ dist (f n (W n ω)) c}) atTop (𝓝 0) := by
  have h1 : TendstoInMeasure (Measure.infinitePi μ) (fun n ω => W n (ω n)) atTop fun _ => p :=
    tendstoInMeasure_iff_dist.2 fun δ hδ =>
      (hp δ hδ).congr fun n => (infinitePi_le_dist_eq hW p δ n).symm
  have h2 : TendstoInMeasure (Measure.infinitePi μ) (fun n ω => f n (W n (ω n))) atTop
      fun _ => c := by
    refine (exists_seq_tendstoInMeasure_atTop_iff fun n =>
      ((hf n).comp_measurable (measurable_pi_apply n)).aestronglyMeasurable).2 fun ns hns => ?_
    obtain ⟨ks, hks, hae⟩ := (h1.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ks, hks, ?_⟩
    filter_upwards [hae] with ω hω
    exact hlim (ns ∘ ks) (hns.comp hks) _ (fun i => hS _ _) hω
  exact (tendstoInMeasure_iff_dist.1 h2 ε hε).congr fun n => infinitePi_le_dist_eq hf c ε n

end Principle

section Counts

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {P : Measure E} [IsProbabilityMeasure P]
  {J : ℕ} {c : E → Fin (J + 1)}






theorem tendsto_measure_multinomialCharFun_of_subsequences (hc : Measurable c)
    (v : Fin (J + 1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => HarmonicRule.latentLaw Q₀ ha P n
      {p | ε ≤ ‖multinomialCharFun n (cellVector c p.2.1) v -
        (Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) v)) : ℂ)‖}) atTop (𝓝 0) := by
  have h := tendsto_measure_of_forall_seq (μ := fun n => HarmonicRule.latentLaw Q₀ ha P n)
    (W := fun n p => cellVector c p.2.1) (S := {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1})
    (p := fun j => P.real (c ⁻¹' {j})) (f := fun n w => multinomialCharFun n w v)
    (c := (Real.exp (-(1 / 2 * cellForm (fun j => P.real (c ⁻¹' {j})) v)) : ℂ))
    (fun n => ((measurable_cellVector hc).comp measurable_snd.fst).stronglyMeasurable)
    (fun n p => ⟨cellVector_nonneg c p.2.1, sum_cellVector hc p.2.1⟩)
    (fun δ hδ => HarmonicRule.tendsto_measure_cellVector Q₀ ha hc hδ)
    (fun n => (HarmonicRule.stronglyMeasurable_multinomialCharFun hc v n).comp_measurable
      measurable_snd.fst)
    (fun ns hns w hw hwp => tendsto_multinomialCharFun hns.tendsto_atTop (fun i => (hw i).1)
      (fun i => (hw i).2) hwp v) hε
  simpa only [dist_eq_norm] using h

end Counts

end CovarianceLoss.PrintedSteps
