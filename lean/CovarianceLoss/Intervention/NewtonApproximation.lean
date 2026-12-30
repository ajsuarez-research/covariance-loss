import CovarianceLoss.Intervention.FeatureStability
import CovarianceLoss.Intervention.NewtonParameter
import CovarianceLoss.Intervention.StickBerryEsseen













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit
open scoped Topology ENNReal

universe u

section Approximation

variable {Θ E : Type u} [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace E]
  [StandardBorelSpace E] [Nonempty E] (F : Kernel Θ E) [IsMarkovKernel F] (H₀ : Measure Θ)
  [IsProbabilityMeasure H₀] {a : ℝ} {ψ φ : Θ → ℝ} {B C ε : ℝ}

omit [StandardBorelSpace Θ] in


theorem exists_finite_range_approx (hψ : Measurable ψ) (hB : ∀ θ, |ψ θ| ≤ B) (hε : 0 < ε) :
    ∃ χ : Θ → ℝ, Measurable χ ∧ (Set.range χ).Finite ∧ (∀ θ, |χ θ| ≤ B) ∧
      ∀ θ, |ψ θ - χ θ| ≤ ε := by
  obtain ⟨K, c, g, hc, hg, hd⟩ := exists_finite_approx hψ hB
    ((abs_nonneg _).trans (hB (Classical.arbitrary Θ))) hε
  refine ⟨fun θ => g (c θ), (measurable_of_countable g).comp hc,
    (Set.finite_range g).subset (Set.range_comp_subset_range c g), fun θ => hg _, fun θ => ?_⟩
  rw [abs_sub_comm]
  exact hd θ

omit [Nonempty E] in
 
theorem abs_sqrt_posteriorVariance_sub_le {X : Type*} [MeasurableSpace X] (H : Kernel X Θ)
    [IsMarkovKernel H] (hψ : Measurable ψ) (hB : ∀ θ, |ψ θ| ≤ B) (hφ : Measurable φ)
    (hC : ∀ θ, |φ θ| ≤ C) (hε : ∀ θ, |ψ θ - φ θ| ≤ ε) (x : X) :
    |√(posteriorVariance F H ψ x) - √(posteriorVariance F H φ x)| ≤ ε := by
  have h1 {χ : Θ → ℝ} (hχ : Measurable χ) {D : ℝ} (hD : ∀ θ, |χ θ| ≤ D) :
      MemLp (fun y => ∫ θ, χ θ ∂(posteriorKernel F H (x, y))) 2 ((F ∘ₖ H) x) :=
    memLp_two_of_abs_le ((hχ.stronglyMeasurable.integral_kernel
      (κ := posteriorKernel F H)).measurable.comp measurable_prodMk_left)
        fun y => abs_integral_le_of_abs_le hD
  refine abs_sqrt_variance_sub_le (h1 hψ hB) (h1 hφ hC)
    ((abs_nonneg _).trans (hε (Classical.arbitrary Θ))) (ae_of_all _ fun y => ?_)
  rw [← integral_sub (integrable_of_abs_le hψ hB) (integrable_of_abs_le hφ hC)]
  exact abs_integral_le_of_abs_le hε

omit [Nonempty E] in


theorem mixingErrorLaw_eq_errorLaw (ha : 0 ≤ a) (hψ : Measurable ψ) (n : ℕ) (x : Fin n → E) :
    mixingErrorLaw F H₀ ha ψ n x = errorLaw (pairRule F H₀ ha) (fun q => ψ q.2) n n
      fun i => (x i, Classical.arbitrary Θ) := by
  have h := errorLaw_pairRule F H₀ ha hψ n fun i => (x i, Classical.arbitrary Θ)
  simp only at h
  exact h.symm

omit [Nonempty E] in
theorem isProbabilityMeasure_mixingErrorLaw (ha : 0 ≤ a) (hψ : Measurable ψ) (n : ℕ)
    (x : Fin n → E) : IsProbabilityMeasure (mixingErrorLaw F H₀ ha ψ n x) := by
  rw [mixingErrorLaw_eq_errorLaw F H₀ ha hψ]
  exact isProbabilityMeasure_errorLaw _ (hψ.comp measurable_snd).stronglyMeasurable _ _ _




theorem integral_sq_mixingErrorLaw_le (ha : 0 < a) (hψ : Measurable ψ) (hε : ∀ θ, |ψ θ| ≤ ε)
    (n : ℕ) (x : Fin n → E) :
    ∫ u, u ^ 2 ∂(mixingErrorLaw F H₀ ha.le ψ n x) ≤
      ε ^ 2 * (n * ∑' i : ℕ, ((a + n + i + 1) ^ 2)⁻¹) := by
  have hf : Measurable fun q : E × Θ => ψ q.2 := hψ.comp measurable_snd
  rw [mixingErrorLaw_eq_errorLaw F H₀ ha.le hψ, errorLaw, integral_map
    (measurable_scaledError _ hf.stronglyMeasurable n n _).aemeasurable (by fun_prop)]
  exact integral_sq_scaledError_le (pairRule F H₀ ha.le) ha hf (fun q => hε q.2) n _

 
theorem wassersteinTwo_mixingErrorLaw_le (ha : 0 < a) (hψ : Measurable ψ) (hB : ∀ θ, |ψ θ| ≤ B)
    (hφ : Measurable φ) (hC : ∀ θ, |φ θ| ≤ C) (hε : ∀ θ, |ψ θ - φ θ| ≤ ε) (n : ℕ)
    (x : Fin n → E) :
    wassersteinTwo (mixingErrorLaw F H₀ ha.le ψ n x) (mixingErrorLaw F H₀ ha.le φ n x) ≤
      ENNReal.ofReal ε := by
  rw [mixingErrorLaw_eq_errorLaw F H₀ ha.le hψ, mixingErrorLaw_eq_errorLaw F H₀ ha.le hφ]
  exact wassersteinTwo_errorLaw_le (pairRule F H₀ ha.le) ha (hψ.comp measurable_snd)
    (fun q => hB q.2) (hφ.comp measurable_snd) (fun q => hC q.2) (fun q => hε q.2) n _




theorem ae_tendsto_of_finite_range (ha : 0 < a)
    (hfin : ∀ χ : Θ → ℝ, Measurable χ → (Set.range χ).Finite →
      ∀ᵐ ω ∂(newtonRule F H₀ ha.le).workingLaw, Tendsto (fun n => wassersteinTwo
        (mixingErrorLaw F H₀ ha.le χ n (samplePrefix n ω))
        (gaussianReal 0 (posteriorVariance F (newtonLimit F H₀ ha.le) χ ω).toNNReal)) atTop
          (𝓝 0)) (hψ : Measurable ψ) (hB : ∀ θ, |ψ θ| ≤ B) :
    ∀ᵐ ω ∂(newtonRule F H₀ ha.le).workingLaw, Tendsto (fun n => wassersteinTwo
      (mixingErrorLaw F H₀ ha.le ψ n (samplePrefix n ω))
      (gaussianReal 0 (posteriorVariance F (newtonLimit F H₀ ha.le) ψ ω).toNNReal)) atTop
        (𝓝 0) := by
  choose χ hm hf hb hd' using fun m : ℕ =>
    exists_finite_range_approx hψ hB (ε := 1 / ((m : ℝ) + 1)) (by positivity)
  filter_upwards [ae_all_iff.2 fun m => hfin (χ m) (hm m) (hf m)] with ω h
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (3 * r) ≤ δ := by
    obtain ⟨s, hs, hsδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
    refine ⟨s / 3, div_pos (by exact_mod_cast hs) (by norm_num), ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), ENNReal.ofReal_coe_nnreal]
    exact hsδ.le
  obtain ⟨m, hmr⟩ := exists_nat_one_div_lt hr0
  have hd (θ : Θ) : |ψ θ - χ m θ| ≤ r := (hd' m θ).trans hmr.le
  have hV {ξ : Θ → ℝ} : 0 ≤ posteriorVariance F (newtonLimit F H₀ ha.le) ξ ω := variance_nonneg _ _
  have hv : wassersteinTwo
      (gaussianReal 0 (posteriorVariance F (newtonLimit F H₀ ha.le) (χ m) ω).toNNReal)
      (gaussianReal 0 (posteriorVariance F (newtonLimit F H₀ ha.le) ψ ω).toNNReal) ≤
        ENNReal.ofReal r := by
    refine (wassersteinTwo_gaussianReal_le hV hV).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_sub_comm]
    exact abs_sqrt_posteriorVariance_sub_le F (newtonLimit F H₀ ha.le) hψ hB (hm m)
      (hb m) hd ω
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (h m)) (ENNReal.ofReal r)
    (ENNReal.ofReal_pos.2 hr0)] with n hn
  have h1 := isProbabilityMeasure_mixingErrorLaw F H₀ ha.le hψ n (samplePrefix n ω)
  have h2 := isProbabilityMeasure_mixingErrorLaw F H₀ ha.le (hm m) n (samplePrefix n ω)
  refine ((wassersteinTwo_triangle _ (mixingErrorLaw F H₀ ha.le (χ m) n
    (samplePrefix n ω)) _).trans (add_le_add (wassersteinTwo_mixingErrorLaw_le F H₀ ha hψ hB (hm m)
      (hb m) hd n _) ((wassersteinTwo_triangle _ (gaussianReal 0
        (posteriorVariance F (newtonLimit F H₀ ha.le) (χ m) ω).toNNReal) _).trans
          (add_le_add hn hv)))).trans (le_trans (le_of_eq ?_) hr)
  rw [← ENNReal.ofReal_add hr0.le hr0.le, ← ENNReal.ofReal_add hr0.le (by positivity)]
  congr 1
  ring

 
theorem ae_tendsto_finite_range (ha : 0 < a) {χ : Θ → ℝ} (hχ : Measurable χ)
    (h : (Set.range χ).Finite) :
    ∀ᵐ ω ∂(newtonRule F H₀ ha.le).workingLaw, Tendsto (fun n => wassersteinTwo
      (mixingErrorLaw F H₀ ha.le χ n (samplePrefix n ω))
      (gaussianReal 0 (posteriorVariance F (newtonLimit F H₀ ha.le) χ ω).toNNReal)) atTop
        (𝓝 0) := by
  obtain ⟨D, hD⟩ := (h.image fun z => |z|).bddAbove
  exact ae_tendsto_mixingErrorLaw F H₀ ha hχ (B := D) fun θ => hD ⟨χ θ, ⟨θ, rfl⟩, rfl⟩



theorem centredErrorLaw_newtonRule (ha : 0 < a) {f : E → ℝ} (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) (n : ℕ) (x : Fin n → E) :
    centredErrorLaw ((newtonRule F H₀ ha.le).terminalLaw f) n x =
      mixingErrorLaw F H₀ ha.le (fun θ => ∫ z, f z ∂(F θ)) n x := by
  have h1 (m : ℕ) (z : Fin m → E) : ∫ y, f y ∂((newtonRule F H₀ ha.le).opinion m z) =
      ∫ θ, ∫ y, f y ∂(F θ) ∂(newtonMixing F H₀ ha.le m z) :=
    Kernel.integral_comp (integrable_of_abs_le hf hB)
  rw [centredErrorLaw_terminalLaw _ ha hf hB, errorLaw_self _ hf.stronglyMeasurable, errorLaw,
    mixingErrorLaw]
  refine congrArg (fun g => (continuation ((newtonRule F H₀ ha.le).future n) x).map g)
    (funext fun y => ?_)
  rw [mixingError, smul_eq_mul, HarmonicRule.terminalFeature, h1]
  congr 3
  exact funext fun k => h1 (n + k) _



theorem newton_conditional_limit_of_finite_range (ha : 0 < a)
    (hfin : ∀ χ : Θ → ℝ, Measurable χ → (Set.range χ).Finite →
      ∀ᵐ ω ∂(newtonRule F H₀ ha.le).workingLaw, Tendsto (fun n => wassersteinTwo
        (mixingErrorLaw F H₀ ha.le χ n (samplePrefix n ω))
        (gaussianReal 0 (posteriorVariance F (newtonLimit F H₀ ha.le) χ ω).toNNReal)) atTop
          (𝓝 0)) {f : E → ℝ} (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂(newtonRule F H₀ ha.le).workingLaw, Tendsto (fun n => wassersteinTwo
      (centredErrorLaw ((newtonRule F H₀ ha.le).terminalLaw f) n (samplePrefix n ω))
      (gaussianReal 0 (mixtureVariance F (newtonLimit F H₀ ha.le) f ω).toNNReal)) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_of_finite_range F H₀ ha hfin
    (hf.stronglyMeasurable.integral_kernel (κ := F)).measurable
      fun θ => abs_integral_le_of_abs_le hB] with ω hω
  rw [mixtureVariance_eq F _ hf hB]
  exact hω.congr fun n => by rw [centredErrorLaw_newtonRule F H₀ ha hf hB]

end Approximation

end CovarianceLoss.Intervention
