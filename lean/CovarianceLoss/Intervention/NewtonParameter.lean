import CovarianceLoss.Intervention.NewtonLimit
import CovarianceLoss.Intervention.RuleImage
















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit
open scoped Topology ENNReal

universe u

section Average

variable {X : Type*} {Θ E : Type u} [MeasurableSpace X] [MeasurableSpace Θ] [StandardBorelSpace Θ]
  [Nonempty Θ] [MeasurableSpace E] [StandardBorelSpace E] (F : Kernel Θ E) [IsMarkovKernel F]
  (H : Kernel X Θ) [IsMarkovKernel H]

 
theorem posteriorKernel_average (x : X) :
    (posteriorKernel F H).sectR x ∘ₘ (F ∘ₖ H) x = H x := by
  rw [Kernel.comp_apply, ← Measure.snd_compProd, compProd_sectR_posteriorKernel,
    ← observationLaw_apply, Measure.snd, ← Kernel.snd_apply, snd_observationLaw]



theorem lintegral_observationLaw_average (x : X) {g : E × Θ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, ∫⁻ r, g r ∂(observationLaw F (posteriorKernel F H) (x, q.1)) ∂(observationLaw F H x) =
      ∫⁻ r, g r ∂(observationLaw F H x) := by
  obtain ⟨h, hh⟩ : ∃ h : Θ → ℝ≥0∞, h = fun θ => ∫⁻ y, g (y, θ) ∂(F θ) := ⟨_, rfl⟩
  have hhm : Measurable h := by
    rw [hh]
    exact (hg.comp measurable_swap).lintegral_kernel_prod_right' (κ := F)
  have h1 (y : E) : ∫⁻ r, g r ∂(observationLaw F (posteriorKernel F H) (x, y)) =
      ∫⁻ θ, h θ ∂(posteriorKernel F H (x, y)) := by
    rw [lintegral_observationLaw F _ _ hg, hh]
  have h2 : Measurable fun y => ∫⁻ θ, h θ ∂(posteriorKernel F H (x, y)) :=
    (hhm.lintegral_kernel (κ := posteriorKernel F H)).comp measurable_prodMk_left
  have h3 : (observationLaw F H x).map Prod.fst = (F ∘ₖ H) x := by
    rw [← Kernel.fst_apply, fst_observationLaw]
  simp only [h1]
  rw [← lintegral_map h2 measurable_fst, h3, lintegral_observationLaw F _ _ hg, ← hh]
  conv_rhs => rw [← posteriorKernel_average F H x]
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hhm.aemeasurable]
  rfl

end Average

section PairRule

variable {Θ E : Type u} [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace E]
  [StandardBorelSpace E] (F : Kernel Θ E) [IsMarkovKernel F] (H₀ : Measure Θ)
  [IsProbabilityMeasure H₀] {a : ℝ}

omit [StandardBorelSpace Θ] [Nonempty Θ] [StandardBorelSpace E] in
theorem measurable_firsts (n : ℕ) : Measurable fun (x : Fin n → E × Θ) i => (x i).1 :=
  Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)



noncomputable def pairRule (ha : 0 ≤ a) : HarmonicRule (E × Θ) a where
  opinion n := (observationLaw F (newtonMixing F H₀ ha n)).comap (fun x i => (x i).1)
    (measurable_firsts n)
  smoothing n := (observationLaw F (posteriorKernel F (newtonMixing F H₀ ha n))).comap
    (fun q => ((fun i => (q.1 i).1), q.2.1))
      (((measurable_firsts n).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  markov_opinion _ := inferInstance
  markov_smoothing _ := inferInstance
  invariant n x := by
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
    exact lintegral_observationLaw_average F (newtonMixing F H₀ ha n) (fun i => (x i).1) hg
  update n x y := by
    have h1 : (fun i => (Fin.snoc (α := fun _ => E × Θ) x y i).1) =
        Fin.snoc (α := fun _ => E) (fun i => (x i).1) y.1 := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, Fin.snoc_last]
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply, observationLaw_apply,
      observationLaw_apply, observationLaw_apply, h1, newtonMixing_snoc, Measure.comp_add,
      Measure.comp_smul, Measure.comp_smul]

theorem pairRule_opinion (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E × Θ) :
    (pairRule F H₀ ha).opinion n x = observationLaw F (newtonMixing F H₀ ha n) fun i => (x i).1 :=
  rfl

theorem pairRule_smoothing (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E × Θ) (q : E × Θ) :
    (pairRule F H₀ ha).smoothing n (x, q) =
      observationLaw F (posteriorKernel F (newtonMixing F H₀ ha n)) ((fun i => (x i).1), q.1) :=
  rfl

 
theorem map_fst_continuation_pairRule (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E × Θ) :
    (continuation ((pairRule F H₀ ha).future n) x).map (fun y k => (y k).1) =
      continuation ((newtonRule F H₀ ha).future n) fun i => (x i).1 := by
  refine map_continuation _ _ measurable_fst (fun m z => ?_) n x
  rw [pairRule_opinion, ← Kernel.fst_apply, fst_observationLaw, newtonRule_opinion]

omit [StandardBorelSpace Θ] [Nonempty Θ] [StandardBorelSpace E] in
 
theorem integral_parameter {X : Type*} [MeasurableSpace X] (H : Kernel X Θ) (x : X) {ψ : Θ → ℝ}
    (hψ : Measurable ψ) : ∫ q, ψ q.2 ∂(observationLaw F H x) = ∫ θ, ψ θ ∂(H x) := by
  have h1 : (observationLaw F H x).map Prod.snd = H x := by
    rw [← Kernel.snd_apply, snd_observationLaw]
  conv_rhs => rw [← h1]
  rw [integral_map measurable_snd.aemeasurable hψ.aestronglyMeasurable]

 
theorem smoothedVariance_pairRule (ha : 0 ≤ a) {ψ : Θ → ℝ} (hψ : Measurable ψ) (n : ℕ)
    (x : Fin n → E × Θ) : smoothedVariance (pairRule F H₀ ha) (fun q => ψ q.2) n x =
      posteriorVariance F (newtonMixing F H₀ ha n) ψ fun i => (x i).1 := by
  obtain ⟨g, hg⟩ : ∃ g : E → ℝ, g = fun y => ∫ θ, ψ θ
    ∂(posteriorKernel F (newtonMixing F H₀ ha n) ((fun i => (x i).1), y)) := ⟨_, rfl⟩
  have hgm : Measurable g := by
    rw [hg]
    exact (hψ.stronglyMeasurable.integral_kernel (κ := posteriorKernel F _)).measurable.comp
      measurable_prodMk_left
  have h1 : (observationLaw F (newtonMixing F H₀ ha n) fun i => (x i).1).map Prod.fst =
      (F ∘ₖ newtonMixing F H₀ ha n) fun i => (x i).1 := by
    rw [← Kernel.fst_apply, fst_observationLaw]
  have h2 := variance_map (X := g) (Y := Prod.fst)
    (μ := observationLaw F (newtonMixing F H₀ ha n) fun i => (x i).1) hgm.aemeasurable
      measurable_fst.aemeasurable
  rw [h1] at h2
  rw [smoothedVariance, posteriorVariance, ← hg, h2, pairRule_opinion]
  congr 1
  funext q
  rw [pairRule_smoothing, integral_parameter F _ _ hψ, hg]
  rfl

end PairRule

section Limit

variable {Θ E : Type u} [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace E]
  [StandardBorelSpace E] [Nonempty E] (F : Kernel Θ E) [IsMarkovKernel F] (H₀ : Measure Θ)
  [IsProbabilityMeasure H₀] {a : ℝ}



noncomputable def mixingError (ha : 0 ≤ a) (ψ : Θ → ℝ) (n : ℕ) (x : Fin n → E) (y : ℕ → E) : ℝ :=
  √n * (limUnder atTop (fun k => ∫ θ, ψ θ
    ∂(newtonMixing F H₀ ha (n + k) (Fin.append x (samplePrefix k y)))) -
      ∫ θ, ψ θ ∂(newtonMixing F H₀ ha n x))

 
noncomputable def mixingErrorLaw (ha : 0 ≤ a) (ψ : Θ → ℝ) (n : ℕ) (x : Fin n → E) : Measure ℝ :=
  (continuation ((newtonRule F H₀ ha).future n) x).map (mixingError F H₀ ha ψ n x)

omit [Nonempty E] in
theorem measurable_mixingError (ha : 0 ≤ a) {ψ : Θ → ℝ} (hψ : Measurable ψ) (n : ℕ)
    (x : Fin n → E) : Measurable (mixingError F H₀ ha ψ n x) := by
  refine (Measurable.sub_const ?_ _).const_mul _
  refine (StronglyMeasurable.limUnder fun k => ?_).measurable
  exact (hψ.stronglyMeasurable.integral_kernel (κ := newtonMixing F H₀ ha (n + k))).comp_measurable
    (((measurable_fin_append n k).comp measurable_prodMk_left).comp (measurable_samplePrefix k))

omit [Nonempty E] in
 
theorem errorLaw_pairRule (ha : 0 ≤ a) {ψ : Θ → ℝ} (hψ : Measurable ψ) (n : ℕ)
    (x : Fin n → E × Θ) : errorLaw (pairRule F H₀ ha) (fun q => ψ q.2) n n x =
      mixingErrorLaw F H₀ ha ψ n fun i => (x i).1 := by
  have hm : Measurable fun (y : ℕ → E × Θ) k => (y k).1 :=
    Measurable.of_eval fun k => measurable_fst.comp (measurable_pi_apply k)
  have h1 (y : ℕ → E × Θ) (k : ℕ) :
      ∫ q, ψ q.2 ∂((pairRule F H₀ ha).future n k (withStart x k y)) =
        ∫ θ, ψ θ ∂(newtonMixing F H₀ ha (n + k)
          (Fin.append (fun i => (x i).1) (samplePrefix k fun k => (y k).1))) := by
    have h2 : (pairRule F H₀ ha).future n k (withStart x k y) =
        (pairRule F H₀ ha).opinion (n + k) (Fin.append x (samplePrefix k y)) := rfl
    rw [h2, pairRule_opinion, integral_parameter F _ _ hψ, comp_fin_append]
    rfl
  have h3 (y : ℕ → E × Θ) : √(n : ℝ) • ((pairRule F H₀ ha).terminalFeature (fun q => ψ q.2) n x y -
      ∫ q, ψ q.2 ∂(pairRule F H₀ ha).opinion n x) =
        mixingError F H₀ ha ψ n (fun i => (x i).1) fun k => (y k).1 := by
    rw [mixingError, smul_eq_mul, HarmonicRule.terminalFeature, pairRule_opinion,
      integral_parameter F _ _ hψ]
    simp only [h1]
  rw [mixingErrorLaw, ← map_fst_continuation_pairRule,
    Measure.map_map (measurable_mixingError F H₀ ha hψ n _) hm, errorLaw]
  exact congrArg (fun g => (continuation ((pairRule F H₀ ha).future n) x).map g) (funext h3)

omit [Nonempty E] in


theorem integral_smoothedVariance_pairRule (ha : 0 ≤ a) {ψ : Θ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ θ, |ψ θ| ≤ B) (n k : ℕ) (x : Fin n → E × Θ) (V : ℝ) :
    ∫ y, |smoothedVariance (pairRule F H₀ ha) (fun q => ψ q.2) (n + k)
        (Fin.append x (samplePrefix k y)) - V| ∂(continuation ((pairRule F H₀ ha).future n) x) =
      ∫ y, |posteriorVariance F (newtonMixing F H₀ ha (n + k)) ψ
        (Fin.append (fun i => (x i).1) (samplePrefix k y)) - V|
          ∂(continuation ((newtonRule F H₀ ha).future n) fun i => (x i).1) := by
  have hm : Measurable fun (y : ℕ → E × Θ) k => (y k).1 :=
    Measurable.of_eval fun k => measurable_fst.comp (measurable_pi_apply k)
  obtain ⟨g, hg⟩ : ∃ g : (Fin (n + k) → E) → ℝ, g = fun z =>
    |posteriorVariance F (newtonMixing F H₀ ha (n + k)) ψ z - V| := ⟨_, rfl⟩
  have hgm : Measurable g := by
    rw [hg]
    exact ((measurable_posteriorVariance F _ hψ hB).sub_const _).norm
  have h1 (y : ℕ → E × Θ) : |smoothedVariance (pairRule F H₀ ha) (fun q => ψ q.2) (n + k)
      (Fin.append x (samplePrefix k y)) - V| =
        g (Fin.append (fun i => (x i).1) (samplePrefix k fun k => (y k).1)) := by
    rw [smoothedVariance_pairRule F H₀ ha hψ, comp_fin_append, hg]
    rfl
  have h2 (y : ℕ → E) : |posteriorVariance F (newtonMixing F H₀ ha (n + k)) ψ
      (Fin.append (fun i => (x i).1) (samplePrefix k y)) - V| =
        g (Fin.append (fun i => (x i).1) (samplePrefix k y)) := by
    rw [hg]
  have h3 : Measurable fun y : ℕ → E => g (Fin.append (fun i => (x i).1) (samplePrefix k y)) :=
    hgm.comp (((measurable_fin_append n k).comp
      (measurable_prodMk_left (x := fun i => (x i).1))).comp (measurable_samplePrefix k))
  simp only [h1, h2]
  rw [← map_fst_continuation_pairRule, integral_map hm.aemeasurable h3.aestronglyMeasurable]





theorem ae_tendsto_mixingErrorLaw (ha : 0 < a) {ψ : Θ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ θ, |ψ θ| ≤ B) :
    ∀ᵐ ω ∂(newtonRule F H₀ ha.le).workingLaw, Tendsto (fun n => wassersteinTwo
      (mixingErrorLaw F H₀ ha.le ψ n (samplePrefix n ω))
      (gaussianReal 0 (posteriorVariance F (newtonLimit F H₀ ha.le) ψ ω).toNNReal)) atTop
        (𝓝 0) := by
  have hV := ae_tendsto_posteriorVariance (F := F) (H₀ := H₀) (ha := ha.le) hψ hB
  filter_upwards [ae_eventually_integral_abs_sub_le (newtonRule F H₀ ha.le)
    (fun n => measurable_posteriorVariance F (newtonMixing F H₀ ha.le n) hψ hB)
    (fun n => abs_posteriorVariance_le F (newtonMixing F H₀ ha.le n) hψ hB) hV] with ω h2
  have hf : Measurable fun q : E × Θ => ψ q.2 := hψ.comp measurable_snd
  have h0 : 0 ≤ posteriorVariance F (newtonLimit F H₀ ha.le) ψ ω := variance_nonneg _ _
  have h4 := tendsto_wassersteinTwo_errorLaw_of_mean (pairRule F H₀ ha.le) ha hf (fun q => hB q.2)
    (fun n i => (samplePrefix n ω i, Classical.arbitrary Θ)) h0
    ((le_abs_self _).trans (abs_posteriorVariance_le F (newtonLimit F H₀ ha.le) hψ hB ω))
    fun ε hε => (h2 ε hε).mono fun n hn k =>
      (integral_smoothedVariance_pairRule F H₀ ha.le hψ hB n k _ _).trans_le (hn k)
  refine h4.congr fun n => ?_
  rw [errorLaw_pairRule F H₀ ha.le hψ]

end Limit

end CovarianceLoss.Intervention
