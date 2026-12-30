import CovarianceLoss.FeatureLaws
import CovarianceLoss.TransportWeak

open MeasureTheory Filter Topology
open CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

theorem scaled_transport_le_loss (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    quadraticTransportSq (R.scaledFeatureLaw Φ n x : Measure H)
        (R.scaledStickLaw ha Φ n x : Measure H) ≤
      ENNReal.ofReal (R.featureLoss Φ n x) := by
  obtain ⟨hfin, h, _⟩ := R.observed_transport ha n x hΦ hi
  rw [Real.sq_sqrt ENNReal.toReal_nonneg] at h
  exact (ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal h)

theorem common_limit_iff_loss (ha : 0 < a) (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (n : ℕ → ℕ) (x : ∀ i, Fin (n i) → E) {P : ProbabilityMeasure H}
    (ht : Tendsto (fun i ↦ R.scaledStickLaw ha Φ (n i) (x i)) atTop (𝓝 P)) :
    let Z := fun i ↦ R.scaledFeatureLaw Φ (n i) (x i)
    let r := fun i ↦ R.featureLoss Φ (n i) (x i)
    (Tendsto Z atTop (𝓝 P) ↔ Tendsto r atTop (𝓝 0)) ∧
    (Tendsto (fun i ↦ wassersteinTwo (Z i : Measure H) (P : Measure H)) atTop (𝓝 0) ↔
      Tendsto r atTop (𝓝 0)) := by
  intro Z r
  let T := fun i ↦ R.scaledStickLaw ha Φ (n i) (x i)
  let K : ℝ≥0 := ⟨3 * B ^ 4, by positivity⟩
  have hi (i : ℕ) : MemLp Φ 2 (R.opinion (n i) (x i)) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hZ (i : ℕ) : (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(Z i : Measure H)) ≤ K :=
    (R.scaledFeature_fourth ha _ _ hΦ hb).1
  have hT (i : ℕ) : (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(T i : Measure H)) ≤ K :=
    (R.scaledFeature_fourth ha _ _ hΦ hb).2
  have he : Tendsto Z atTop (𝓝 P) ↔ Tendsto r atTop (𝓝 0) := by
    constructor
    · intro hz
      have h := (tendsto_second_of_fourth ht hT).sub (tendsto_second_of_fourth hz hZ)
      rw [sub_self] at h
      refine h.congr ?_
      intro i
      obtain ⟨h₁, h₂⟩ := R.scaledFeature_second ha (n i) (x i) hΦ (hi i)
      exact (congrArg₂ (· - ·) h₂ h₁).trans (sub_sub_cancel _ _)
    · intro hr
      apply tendsto_weak_of_transport ht
      have h := ENNReal.tendsto_ofReal hr
      rw [ENNReal.ofReal_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le)
        (fun i ↦ R.scaled_transport_le_loss ha (n i) (x i) hΦ (hi i))
  exact ⟨he, fun h ↦ he.mp (tendsto_weak_of_wassersteinTwo h),
    fun h ↦ tendsto_wassersteinTwo_of_fourth (he.mpr h) hZ⟩

end CovarianceLoss.GaussianInterval.HarmonicRule
