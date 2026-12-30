import CovarianceLoss.FeatureKernel
import CovarianceLoss.GaussianInterval.MassCoupling
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.Dirichlet CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open CovarianceLoss.Intervention

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : F → ℝ}

 
theorem exists_affine_minorant (hc : ConvexOn ℝ univ φ) (hφ : Continuous φ) :
    ∃ (l : F →L[ℝ] ℝ) (c : ℝ), ∀ x, l x + c ≤ φ x := by
  obtain ⟨l, c, h, -⟩ := hc.exists_affine_le_of_lt (𝕜 := ℝ) (mem_univ (0 : F))
    (sub_one_lt (φ 0)) isClosed_univ (lowerSemicontinuousOn_univ_iff.2 hφ.lowerSemicontinuous)
  exact ⟨l, c, fun x => by simpa using h ⟨x, mem_univ x⟩⟩

variable [CompleteSpace F]



theorem integral_comp_condExp_le {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V : Ω → F} (hm : m ≤ m₀) (hV : Integrable V μ)
    (hU : U =ᵐ[μ] μ[V | m]) (hc : ConvexOn ℝ univ φ) (hφ : Continuous φ)
    (hi : Integrable (fun ω => φ (V ω)) μ) :
    Integrable (fun ω => φ (U ω)) μ ∧ ∫ ω, φ (U ω) ∂μ ≤ ∫ ω, φ (V ω) ∂μ := by
  have hUi : Integrable U μ := integrable_condExp.congr hU.symm
  have hj : ∀ᵐ ω ∂μ, φ (U ω) ≤ μ[φ ∘ V | m] ω := by
    filter_upwards [hU, hc.map_condExp_le_univ hm hφ.lowerSemicontinuous hV hi] with ω h1 h2
    rw [h1]
    exact h2
  obtain ⟨l, c, hl⟩ := exists_affine_minorant hc hφ
  have hiU : Integrable (fun ω => φ (U ω)) μ := by
    refine (((l.integrable_comp hUi).add (integrable_const c)).abs.add
      (integrable_condExp (m := m) (f := φ ∘ V) (μ := μ)).abs).mono'
        (hφ.comp_aestronglyMeasurable hUi.1) ?_
    filter_upwards [hj] with ω h
    have h1 := hl (U ω)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h2 := neg_abs_le (l (U ω) + c)
      have h3 := abs_nonneg (μ[φ ∘ V | m] ω)
      change -(|l (U ω) + c| + |μ[φ ∘ V | m] ω|) ≤ _
      linarith
    · have h2 := abs_nonneg (l (U ω) + c)
      have h3 := le_abs_self (μ[φ ∘ V | m] ω)
      change _ ≤ |l (U ω) + c| + |μ[φ ∘ V | m] ω|
      linarith
  refine ⟨hiU, (integral_mono_ae hiU integrable_condExp hj).trans ?_⟩
  exact (integral_condExp (μ := μ) (f := φ ∘ V) hm).le

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {q : Measure E}
  [IsProbabilityMeasure q] {s t : ℝ} {Φ : E → F}

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem condExp_mean_of_projects {π : Measure (ProbabilityMeasure E × ProbabilityMeasure E)}
    [IsProbabilityMeasure π] (hs : 0 < s) (h2 : π.map Prod.snd = stickLaw s hs q)
    (hπ : ∀ A, MeasurableSet A → Projects π Prod.fst (fun p => (p.2 : Measure E) A)
      (fun p => (p.1 : Measure E) A)) (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ q) :
    Integrable (fun p => ∫ y, Φ y ∂(p.2 : Measure E)) π ∧
      (fun p => ∫ y, Φ y ∂(p.1 : Measure E)) =ᵐ[π]
        π[fun p => ∫ y, Φ y ∂(p.2 : Measure E) | MeasurableSpace.comap Prod.fst inferInstance] := by
  let K₁ : Kernel (ProbabilityMeasure E × ProbabilityMeasure E) E :=
    (evaluation E).comap Prod.fst measurable_fst
  let K₂ : Kernel (ProbabilityMeasure E × ProbabilityMeasure E) E :=
    (evaluation E).comap Prod.snd measurable_snd
  have hA {A : Set E} (hA : MeasurableSet A) :
      Measurable fun M : ProbabilityMeasure E => (M : Measure E) A :=
    (Measure.measurable_coe hA).comp measurable_subtypeVal
  have hmix : K₂ ∘ₘ π = q := by
    refine mixture_eq_of_mean (M := K₂) q fun A hA' => ?_
    have h3 := cell_mean hs q hA'
    rw [← h2, integral_map measurable_snd.aemeasurable
      (measurable_cell hA').aestronglyMeasurable] at h3
    exact h3
  have hi2 : Integrable Φ (K₂ ∘ₘ π) := hmix.symm ▸ hi
  refine ⟨integrable_feature_mean hi2, feature_condExp (M := K₂) (Q := K₁)
    measurable_fst.comap_le ?_ (fun A hA' => ?_) hΦ hi2⟩
  · exact measurable_subtypeVal.comp (comap_measurable Prod.fst)
  · exact (hπ A hA').condExp measurable_fst ((hA hA').comp measurable_snd) (hA hA')
      (fun p => prob_le_one) (fun M => prob_le_one)





theorem convexOrder_mass (hs : 0 < s) (hst : s ≤ t) (hΦ : Integrable Φ q)
    (hc : ConvexOn ℝ univ φ) (hφ : Continuous φ)
    (hi : Integrable (fun M : ProbabilityMeasure E => φ (∫ y, Φ y ∂(M : Measure E)))
      (stickLaw s hs q)) :
    Integrable (fun M : ProbabilityMeasure E => φ (∫ y, Φ y ∂(M : Measure E)))
        (stickLaw t (hs.trans_le hst) q) ∧
      ∫ M : ProbabilityMeasure E, φ (∫ y, Φ y ∂(M : Measure E))
          ∂(stickLaw t (hs.trans_le hst) q) ≤
        ∫ M : ProbabilityMeasure E, φ (∫ y, Φ y ∂(M : Measure E)) ∂(stickLaw s hs q) := by
  obtain ⟨Ψ, hΨ, hae⟩ := hΦ.1
  have hiΨ : Integrable Ψ q := hΦ.congr hae
  have hcongr {r : ℝ} (hr : 0 < r) :
      (fun M : ProbabilityMeasure E => φ (∫ y, Φ y ∂(M : Measure E))) =ᵐ[stickLaw r hr q]
        fun M : ProbabilityMeasure E => φ (∫ y, Ψ y ∂(M : Measure E)) := by
    filter_upwards [ae_stickLaw_ae hr q (A := {y | Φ y = Ψ y}) hae] with M hM
    exact congrArg φ (integral_congr_ae hM)
  have hmeas : StronglyMeasurable fun M : ProbabilityMeasure E => φ (∫ y, Ψ y ∂(M : Measure E)) :=
    hφ.comp_stronglyMeasurable (hΨ.integral_kernel (κ := evaluation E))
  obtain ⟨π, hπ, h1, h2, h3⟩ := exists_mass_coupling q hs hst
  obtain ⟨hV, hU⟩ := condExp_mean_of_projects hs h2 h3 hΨ hiΨ
  have hi2 : Integrable (fun p : ProbabilityMeasure E × ProbabilityMeasure E =>
      φ (∫ y, Ψ y ∂(p.2 : Measure E))) π := by
    have h4 := hi.congr (hcongr hs)
    rw [← h2] at h4
    exact h4.comp_measurable measurable_snd
  obtain ⟨h4, h5⟩ := integral_comp_condExp_le measurable_fst.comap_le hV hU hc hφ hi2
  have h6 : Integrable (fun M : ProbabilityMeasure E => φ (∫ y, Ψ y ∂(M : Measure E)))
      (stickLaw t (hs.trans_le hst) q) := by
    rw [← h1]
    exact (integrable_map_measure hmeas.aestronglyMeasurable measurable_fst.aemeasurable).2 h4
  refine ⟨h6.congr (hcongr _).symm, ?_⟩
  rw [integral_congr_ae (hcongr hs), integral_congr_ae (hcongr (hs.trans_le hst)), ← h1, ← h2,
    integral_map measurable_fst.aemeasurable hmeas.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hmeas.aestronglyMeasurable]
  exact h5



theorem convexOrder_mass_finiteDimensional {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ψ : V → ℝ} (α : Measure V)
    [IsProbabilityMeasure α] (hs : 0 < s) (hst : s ≤ t) (hα : Integrable id α)
    (hc : ConvexOn ℝ univ ψ)
    (hi : Integrable (fun M : ProbabilityMeasure V => ψ (∫ x, x ∂(M : Measure V)))
      (stickLaw s hs α)) :
    Integrable (fun M : ProbabilityMeasure V => ψ (∫ x, x ∂(M : Measure V)))
        (stickLaw t (hs.trans_le hst) α) ∧
      ∫ M : ProbabilityMeasure V, ψ (∫ x, x ∂(M : Measure V))
          ∂(stickLaw t (hs.trans_le hst) α) ≤
        ∫ M : ProbabilityMeasure V, ψ (∫ x, x ∂(M : Measure V)) ∂(stickLaw s hs α) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : ProperSpace V := FiniteDimensional.proper_real V
  exact convexOrder_mass hs hst hα hc hc.locallyLipschitz.continuous hi

end CovarianceLoss.GaussianInterval
