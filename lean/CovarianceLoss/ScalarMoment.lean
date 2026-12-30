import CovarianceLoss.HarmonicProjection

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace CovarianceLoss.HilbertCoupling

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {q : Measure E} [IsProbabilityMeasure q] {M : Kernel Ω E} [IsMarkovKernel M]
  {Φ : E → ℝ}

theorem scalar_harmonic_moment (ℱ : Filtration ℕ m₀) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (Q : ℕ → Kernel Ω E) [∀ j, IsMarkovKernel (Q j)]
    (R : ℕ → Ω → Kernel E E) [∀ j ω, IsMarkovKernel (R j ω)] (Y : ℕ → Ω → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q)
    (h₀ : ∀ᵐ ω ∂μ, Q n ω = q)
    (hQ : ∀ k, Measurable[ℱ k] (fun ω ↦ Q (n + k) ω))
    (hR : ∀ k, Measurable[(ℱ k).prod inferInstance] (fun z : Ω × E ↦ R (n + k) z.1 z.2))
    (hY : ∀ k, AEMeasurable (Y (n + k + 1)) μ)
    (hlaw : ∀ k, ∀ᵐ ω ∂μ,
      @condDistrib Ω Ω E _ _ _ m₀ (ℱ k) (Y (n + k + 1)) id μ _ ω = Q (n + k) ω)
    (hinv : ∀ k, ∀ᵐ ω ∂μ, R (n + k) ω ∘ₘ Q (n + k) ω = Q (n + k) ω)
    (hset : ∀ k A, MeasurableSet A →
      (fun ω ↦ (Q (n + k) ω A).toReal) =ᵐ[μ] μ[fun ω ↦ (M ω A).toReal | ℱ k])
    (hupdate : ∀ k, ∀ᵐ ω ∂μ,
      let g := (a + (n + k : ℕ) + 1)⁻¹
      Q (n + k + 1) ω = ENNReal.ofReal (1 - g) • Q (n + k) ω +
        ENNReal.ofReal g • R (n + k) ω (Y (n + k + 1) ω))
    (hβ : BetaMarginals μ M q (a + n)) :
    let V := fun ω ↦ ∫ y, Φ y ∂M ω
    let Θ := μ[V | ⨆ k, ℱ k]
    let ν := μ.map Θ
    let D := fun j ω ↦ kernelLoss (Q j ω) (R j ω) Φ
    let r := n * ∑' k : ℕ, (∫ ω, D (n + k) ω ∂μ) /
      ((a + (n + k : ℕ) + 1) * (a + (n + k : ℕ) + 2))
    (∫ z, z ∂ν) = (∫ x, Φ x ∂q) ∧ 0 ≤ r ∧
    (∫ y, (√n * (y - ∫ z, z ∂ν)) ^ 2 ∂ν) =
      n / (a + n + 1) * featureVariance q Φ - r := by
  intro V Θ ν D r
  have hs := harmonic_projection ℱ n ha Q R Y hΦ hi h₀ hQ hR hY hlaw hinv hset hupdate hβ
  have hm := mixture_of_rectangles (by positivity) (rectangles_of_beta (by positivity) hβ)
  have hiM : MemLp Φ 2 (M ∘ₘ μ) := by rwa [hm]
  have ht : MemLp Θ 2 μ := (memLp_feature_mean hiM).condExp (by norm_num)
  have haΘ := ht.aestronglyMeasurable.aemeasurable
  have he : (∫ z, z ∂ν) = (∫ x, Φ x ∂q) := by
    have hi' := setIntegral_feature_mean (hiM.integrable (by norm_num)) Set.univ
    rw [Measure.restrict_univ, hm] at hi'
    unfold ν
    exact (integral_map haΘ measurable_id.aestronglyMeasurable).trans
      ((integral_condExp (iSup_le ℱ.le)).trans hi')
  refine ⟨he, ?_, ?_⟩
  · exact (integral_nonneg fun _ ↦ sq_nonneg _).trans_eq hs.2.2.2.2.2.1
  · rw [he]
    have hf : Measurable (fun y : ℝ ↦ (√n * (y - ∫ x, Φ x ∂q)) ^ 2) := by fun_prop
    unfold ν
    rw [integral_map haΘ hf.aestronglyMeasurable]
    simpa only [Real.norm_eq_abs, sq_abs, smul_eq_mul] using hs.2.2.2.2.1

end CovarianceLoss.HilbertCoupling
