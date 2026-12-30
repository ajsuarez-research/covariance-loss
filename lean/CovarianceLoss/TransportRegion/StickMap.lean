import CovarianceLoss.StickMarginals
import CovarianceLoss.TransportRegion.Triangle
import CovarianceLoss.QuadraticTransport
import CovarianceLoss.KernelVariance














open MeasureTheory ProbabilityTheory
open CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.TransportRegion

section Relabel

variable {E S : Type*} [MeasurableSpace E] [MeasurableSpace S] {φ : E → S}

 
def relabel (φ : E → S) (ω : ℕ → ℝ × E) (k : ℕ) : ℝ × S := ((ω k).1, φ (ω k).2)

theorem measurable_relabel (hφ : Measurable φ) : Measurable (relabel φ) := by
  refine Measurable.of_eval fun k ↦ ?_
  have hk : Measurable fun ω : ℕ → ℝ × E ↦ ω k := measurable_pi_apply k
  exact hk.fst.prodMk (hφ.comp hk.snd)

omit [MeasurableSpace E] [MeasurableSpace S] in
theorem stickWeight_relabel (φ : E → S) (ω : ℕ → ℝ × E) (k : ℕ) :
    stickWeight (relabel φ ω) k = stickWeight ω k := rfl

theorem rawStick_relabel (hφ : Measurable φ) (ω : ℕ → ℝ × E) :
    rawStick (relabel φ ω) = (rawStick ω).map φ := by
  ext A hA
  rw [rawStick_apply _ hA, Measure.map_apply hφ hA, rawStick_apply _ (hφ hA)]
  refine tsum_congr fun k ↦ ?_
  rw [stickWeight_relabel, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hφ hA)]
  rfl

theorem stick_relabel (hφ : Measurable φ) (ω : ℕ → ℝ × E) :
    stick (relabel φ ω) = pushProbability hφ (stick ω) := by
  apply Subtype.ext
  change (stick (relabel φ ω) : Measure S) = (stick ω : Measure E).map φ
  have hmass : rawStick (relabel φ ω) Set.univ = rawStick ω Set.univ := by
    rw [rawStick_relabel hφ, Measure.map_apply hφ .univ, Set.preimage_univ]
  by_cases h : rawStick ω Set.univ = 1
  · rw [stick_eq (hmass.trans h), stick_eq h, rawStick_relabel hφ]
  · have h' : ¬rawStick (relabel φ ω) Set.univ = 1 := fun h' ↦ h (hmass ▸ h')
    have e₁ : (stick ω : Measure E) = Measure.dirac (ω 0).2 := by simp [stick, h]
    have e₂ : (stick (relabel φ ω) : Measure S) = Measure.dirac (φ (ω 0).2) := by
      simp [stick, h', relabel]
    rw [e₁, e₂, Measure.map_dirac' hφ]

 
theorem stickLaw_push {s : ℝ} (hs : 0 < s) (hφ : Measurable φ) (γ : Measure E)
    [IsProbabilityMeasure γ] (q : Measure S) [IsProbabilityMeasure q] (h : γ.map φ = q) :
    (stickLaw s hs γ).map (pushProbability hφ) = stickLaw s hs q := by
  subst h
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  have hp : (Measure.infinitePi fun _ : ℕ ↦ (betaMeasure s 1).prod γ).map (relabel φ) =
      Measure.infinitePi fun _ : ℕ ↦ (betaMeasure s 1).prod (γ.map φ) := by
    have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ (betaMeasure s 1).prod γ)
      (f := fun _ ↦ Prod.map id φ) (fun _ ↦ measurable_id.prodMap hφ)
    have e : ((betaMeasure s 1).prod γ).map (Prod.map id φ) =
        (betaMeasure s 1).prod (γ.map φ) := by
      rw [← Measure.map_prod_map _ _ measurable_id hφ, Measure.map_id]
    simp only [e] at h
    exact h
  change ((Measure.infinitePi fun _ : ℕ ↦ (betaMeasure s 1).prod γ).map stick).map
      (pushProbability hφ) =
    (Measure.infinitePi fun _ : ℕ ↦ (betaMeasure s 1).prod (γ.map φ)).map stick
  rw [Measure.map_map (measurable_pushProbability hφ) measurable_stick, ← hp,
    Measure.map_map measurable_stick (measurable_relabel hφ)]
  congr 1
  exact funext fun ω ↦ (stick_relabel hφ ω).symm

end Relabel

variable {E₁ E₂ H : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]




theorem stick_coupling_cost {s : ℝ} (hs : 0 < s) (γ : Measure (E₁ × E₂))
    [IsProbabilityMeasure γ] (q₁ : Measure E₁) [IsProbabilityMeasure q₁] (q₂ : Measure E₂)
    [IsProbabilityMeasure q₂] (h₁ : γ.map Prod.fst = q₁) (h₂ : γ.map Prod.snd = q₂)
    {Ψ₁ : E₁ → H} {Ψ₂ : E₂ → H} (hΨ₁ : StronglyMeasurable Ψ₁) (hΨ₂ : StronglyMeasurable Ψ₂)
    {B : ℝ} (hB₁ : ∀ e, ‖Ψ₁ e‖ ≤ B) (hB₂ : ∀ e, ‖Ψ₂ e‖ ≤ B) (c : ℝ) :
    quadraticTransportSq
        ((stickLaw s hs q₁).map fun p : ProbabilityMeasure E₁ ↦
          c • ∫ e, Ψ₁ e ∂(p : Measure E₁))
        ((stickLaw s hs q₂).map fun p : ProbabilityMeasure E₂ ↦
          c • ∫ e, Ψ₂ e ∂(p : Measure E₂)) ≤
      ENNReal.ofReal (c ^ 2 * ∫ e, ‖Ψ₁ e.1 - Ψ₂ e.2‖ ^ 2 ∂γ) := by
  let μ : Measure (ProbabilityMeasure (E₁ × E₂)) := stickLaw s hs γ
  have hbar : evaluation (E₁ × E₂) ∘ₘ μ = γ :=
    mixture_of_rectangles hs (rectangles_of_beta hs (stickLaw_beta hs γ))
  have hG₁ : Measurable fun p : ProbabilityMeasure E₁ ↦ c • ∫ e, Ψ₁ e ∂(p : Measure E₁) :=
    (hΨ₁.integral_kernel (κ := evaluation E₁)).measurable.const_smul c
  have hG₂ : Measurable fun p : ProbabilityMeasure E₂ ↦ c • ∫ e, Ψ₂ e ∂(p : Measure E₂) :=
    (hΨ₂.integral_kernel (κ := evaluation E₂)).measurable.const_smul c
  have hΨ₁' : StronglyMeasurable fun e : E₁ × E₂ ↦ Ψ₁ e.1 := hΨ₁.comp_measurable measurable_fst
  have hΨ₂' : StronglyMeasurable fun e : E₁ × E₂ ↦ Ψ₂ e.2 := hΨ₂.comp_measurable measurable_snd
  let U : ProbabilityMeasure (E₁ × E₂) → H := fun M ↦ c • ∫ e, Ψ₁ e.1 ∂(M : Measure (E₁ × E₂))
  let V : ProbabilityMeasure (E₁ × E₂) → H := fun M ↦ c • ∫ e, Ψ₂ e.2 ∂(M : Measure (E₁ × E₂))
  have hUm : Measurable U :=
    (hΨ₁'.integral_kernel (κ := evaluation (E₁ × E₂))).measurable.const_smul c
  have hVm : Measurable V :=
    (hΨ₂'.integral_kernel (κ := evaluation (E₁ × E₂))).measurable.const_smul c
  have hU : μ.map U = (stickLaw s hs q₁).map fun p : ProbabilityMeasure E₁ ↦
      c • ∫ e, Ψ₁ e ∂(p : Measure E₁) := by
    rw [← stickLaw_push hs measurable_fst γ q₁ h₁,
      Measure.map_map hG₁ (measurable_pushProbability measurable_fst)]
    congr 1
    funext M
    change c • _ = c • ∫ e, Ψ₁ e ∂((M : Measure (E₁ × E₂)).map Prod.fst)
    rw [integral_map measurable_fst.aemeasurable hΨ₁.aestronglyMeasurable]
  have hV : μ.map V = (stickLaw s hs q₂).map fun p : ProbabilityMeasure E₂ ↦
      c • ∫ e, Ψ₂ e ∂(p : Measure E₂) := by
    rw [← stickLaw_push hs measurable_snd γ q₂ h₂,
      Measure.map_map hG₂ (measurable_pushProbability measurable_snd)]
    congr 1
    funext M
    change c • _ = c • ∫ e, Ψ₂ e ∂((M : Measure (E₁ × E₂)).map Prod.snd)
    rw [integral_map measurable_snd.aemeasurable hΨ₂.aestronglyMeasurable]
  have hbound {Ψ : E₁ × E₂ → H} (hΨ : ∀ e, ‖Ψ e‖ ≤ B) (M : ProbabilityMeasure (E₁ × E₂)) :
      ‖c • ∫ e, Ψ e ∂(M : Measure (E₁ × E₂))‖ ≤ |c| * B := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    have h := norm_integral_le_of_norm_le_const (μ := (M : Measure (E₁ × E₂))) (ae_of_all _ hΨ)
    rwa [probReal_univ, mul_one] at h
  have hUL : MemLp U 2 μ :=
    MemLp.of_bound hUm.aestronglyMeasurable _ (ae_of_all _ (hbound fun e ↦ hB₁ e.1))
  have hVL : MemLp V 2 μ :=
    MemLp.of_bound hVm.aestronglyMeasurable _ (ae_of_all _ (hbound fun e ↦ hB₂ e.2))
  rw [← hU, ← hV]
  refine (quadraticTransportSq_upper hUL hVL).trans (ENNReal.ofReal_le_ofReal ?_)
  let h : E₁ × E₂ → H := fun e ↦ Ψ₁ e.1 - Ψ₂ e.2
  have hh : StronglyMeasurable h := hΨ₁'.sub hΨ₂'
  have hhB : ∀ e, ‖h e‖ ≤ 2 * B := fun e ↦
    (norm_sub_le _ _).trans (by linarith [hB₁ e.1, hB₂ e.2])
  have hL (ν : Measure (E₁ × E₂)) [IsProbabilityMeasure ν] : MemLp h 2 ν :=
    MemLp.of_bound hh.aestronglyMeasurable _ (ae_of_all _ hhB)
  have hsq : Integrable (fun e ↦ ‖h e‖ ^ 2) (evaluation (E₁ × E₂) ∘ₘ μ) := by
    rw [hbar]
    exact (hL γ).norm.integrable_sq
  have hpt (M : ProbabilityMeasure (E₁ × E₂)) :
      ‖U M - V M‖ ^ 2 ≤ c ^ 2 * ∫ e, ‖h e‖ ^ 2 ∂(M : Measure (E₁ × E₂)) := by
    have hi₁ : Integrable (fun e : E₁ × E₂ ↦ Ψ₁ e.1) (M : Measure (E₁ × E₂)) :=
      Integrable.of_bound hΨ₁'.aestronglyMeasurable B (ae_of_all _ fun e ↦ hB₁ e.1)
    have hi₂ : Integrable (fun e : E₁ × E₂ ↦ Ψ₂ e.2) (M : Measure (E₁ × E₂)) :=
      Integrable.of_bound hΨ₂'.aestronglyMeasurable B (ae_of_all _ fun e ↦ hB₂ e.2)
    have hsub : U M - V M = c • ∫ e, h e ∂(M : Measure (E₁ × E₂)) := by
      change c • _ - c • _ = c • ∫ e, (Ψ₁ e.1 - Ψ₂ e.2) ∂(M : Measure (E₁ × E₂))
      rw [integral_sub hi₁ hi₂, smul_sub]
    have hv : 0 ≤ featureVariance (M : Measure (E₁ × E₂)) h := by
      rw [featureVariance_eq (hL _)]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    unfold featureVariance at hv
    rw [hsub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c)
  have hmean := setIntegral_feature_mean (M := evaluation (E₁ × E₂)) (μ := μ) hsq Set.univ
  simp only [Measure.restrict_univ, hbar, evaluation_apply] at hmean
  calc ∫ M, ‖U M - V M‖ ^ 2 ∂μ
      ≤ ∫ M, c ^ 2 * ∫ e, ‖h e‖ ^ 2 ∂(M : Measure (E₁ × E₂)) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          ((integrable_feature_mean hsq).const_mul _) (ae_of_all _ hpt)
    _ = c ^ 2 * ∫ e, ‖Ψ₁ e.1 - Ψ₂ e.2‖ ^ 2 ∂γ := by
        rw [integral_const_mul, hmean]

end CovarianceLoss.TransportRegion
