import CovarianceLoss.GaussianInterval.PolyaPosterior
import CovarianceLoss.GaussianInterval.RandomStart
import CovarianceLoss.Intervention.NewtonRule











namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal

universe u

variable {Θ E : Type u} [MeasurableSpace Θ] [MeasurableSpace E]




theorem lintegral_mixture_swap (F : Kernel Θ E) [IsMarkovKernel F] {H : Measure Θ}
    [IsProbabilityMeasure H] {post : Kernel E Θ} [IsMarkovKernel post]
    (hpost : (F ∘ₘ H) ⊗ₘ post = (F ×ₖ Kernel.id) ∘ₘ H) (c d : ℝ≥0∞) {g : E × Θ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ θ, ∫⁻ y, g (y, θ) ∂(c • (F ∘ₘ H) + d • F θ) ∂H =
      ∫⁻ y, ∫⁻ θ, g (y, θ) ∂(c • H + d • post y) ∂(F ∘ₘ H) := by
  have hg' : Measurable fun p : Θ × E => g (p.2, p.1) := hg.comp measurable_swap
  have h1 : Measurable fun θ => ∫⁻ y, g (y, θ) ∂(F ∘ₘ H) := hg'.lintegral_prod_right'
  have h2 : Measurable fun θ => ∫⁻ y, g (y, θ) ∂(F θ) := hg'.lintegral_kernel_prod_right'
  have h3 : Measurable fun y => ∫⁻ θ, g (y, θ) ∂H := hg.lintegral_prod_right'
  have h4 : Measurable fun y => ∫⁻ θ, g (y, θ) ∂(post y) := hg.lintegral_kernel_prod_right'
  simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_add_left (h1.const_mul c), lintegral_add_left (h3.const_mul c),
    lintegral_const_mul c h1, lintegral_const_mul d h2, lintegral_const_mul c h3,
    lintegral_const_mul d h4]
  congr 2
  · exact lintegral_lintegral_swap hg'.aemeasurable
  · rw [← Measure.lintegral_compProd hg, hpost, Measure.lintegral_bind (Kernel.aemeasurable _)
      hg.aemeasurable]
    exact lintegral_congr fun θ => (Kernel.lintegral_prod_id hg F θ).symm

section Latent

variable [StandardBorelSpace Θ] [Nonempty Θ] [StandardBorelSpace E] [Nonempty E]
  (F : Kernel Θ E) [IsMarkovKernel F] (H₀ : Measure Θ) [IsProbabilityMeasure H₀] {a : ℝ}
  (ha : 0 ≤ a)

 
noncomputable def latentDraw (n : ℕ) : Kernel (History Θ E n) E :=
  blend (fun _ => (a + n + 1)⁻¹) measurable_const
    ((F ∘ₖ newtonMixing F H₀ ha n).comap Prod.snd measurable_snd)
    (F.comap Prod.fst measurable_fst)

instance (n : ℕ) : IsMarkovKernel (latentDraw F H₀ ha n) :=
  isMarkovKernel_blend _ (fun _ => (Policy.gain_mem ha n).1) (fun _ => (Policy.gain_mem ha n).2) _ _

omit [Nonempty E] in
theorem latentDraw_apply (n : ℕ) (θ : Θ) (x : Fin n → E) :
    latentDraw F H₀ ha n (θ, x) = ENNReal.ofReal (1 - (a + n + 1)⁻¹) •
      (F ∘ₘ newtonMixing F H₀ ha n x) + ENNReal.ofReal (a + n + 1)⁻¹ • F θ := by
  rw [latentDraw, blend_apply, Kernel.comap_apply, Kernel.comap_apply, Kernel.comp_apply]

 
noncomputable def latentLaw : Measure (Θ × (ℕ → E)) :=
  H₀ ⊗ₘ continuationKernel (latentDraw F H₀ ha)

instance : IsProbabilityMeasure (latentLaw F H₀ ha) := by
  unfold latentLaw
  infer_instance

theorem latentLaw_draw (n : ℕ) {g : (Θ × (Fin n → E)) × E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g ((p.1, samplePrefix n p.2), p.2 n) ∂(latentLaw F H₀ ha) =
      ∫⁻ p, ∫⁻ y, g ((p.1, samplePrefix n p.2), y)
        ∂(latentDraw F H₀ ha n (p.1, samplePrefix n p.2)) ∂(latentLaw F H₀ ha) := by
  exact test_conditional (hasCondDistrib_start H₀ (latentDraw F H₀ ha) n) hg




theorem latentLaw_prefix (n : ℕ) :
    (latentLaw F H₀ ha).map (fun p => (samplePrefix n p.2, p.1)) =
      ((newtonRule F H₀ ha).workingLaw.map (samplePrefix n)) ⊗ₘ newtonMixing F H₀ ha n := by
  have hm (k : ℕ) : Measurable fun p : Θ × (ℕ → E) => (samplePrefix k p.2, p.1) :=
    ((measurable_samplePrefix k).comp measurable_snd).prodMk measurable_fst
  induction n with
  | zero =>
    refine Measure.ext_of_lintegral _ fun h hh => ?_
    rw [lintegral_map hh (hm 0), Measure.lintegral_compProd hh, lintegral_map
      hh.lintegral_kernel_prod_right' (measurable_samplePrefix 0)]
    have h1 (x : ℕ → E) : samplePrefix 0 x = Fin.elim0 := Subsingleton.elim _ _
    simp only [h1, newtonMixing_zero, lintegral_const, measure_univ, mul_one]
    have h2 : Measurable fun p : Θ × (ℕ → E) => h (Fin.elim0, p.1) :=
      hh.comp (measurable_const.prodMk measurable_fst)
    rw [latentLaw, Measure.lintegral_compProd h2]
    simp only [lintegral_const, measure_univ, mul_one]
  | succ n ih =>
    refine Measure.ext_of_lintegral _ fun h hh => ?_
    have hs : Measurable (HarmonicRule.prefixStep (E := E) n) :=
      HarmonicRule.measurable_prefixStep n
    obtain ⟨g, hg⟩ : ∃ g : (Θ × (Fin n → E)) × E → ℝ≥0∞,
      g = fun z => h (HarmonicRule.prefixStep n (z.1.2, z.2), z.1.1) := ⟨_, rfl⟩
    have hgm : Measurable g := by
      rw [hg]
      exact hh.comp ((hs.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_fst.comp measurable_fst))
    obtain ⟨u, hu⟩ : ∃ u : (Fin n → E) × Θ → ℝ≥0∞,
      u = fun q => ∫⁻ y, g ((q.2, q.1), y) ∂(latentDraw F H₀ ha n (q.2, q.1)) := ⟨_, rfl⟩
    have hum : Measurable u := by
      rw [hu]
      exact (hgm.lintegral_kernel_prod_right' (κ := latentDraw F H₀ ha n)).comp measurable_swap
    have hwm : Measurable fun z : Fin (n + 1) → E =>
        ∫⁻ θ, h (z, θ) ∂(newtonMixing F H₀ ha (n + 1) z) := hh.lintegral_kernel_prod_right'
    have h1 : ∫⁻ p, h (samplePrefix (n + 1) p.2, p.1) ∂(latentLaw F H₀ ha) =
        ∫⁻ p, u (samplePrefix n p.2, p.1) ∂(latentLaw F H₀ ha) := by
      have h2 := latentLaw_draw F H₀ ha n hgm
      have h3 (p : Θ × (ℕ → E)) : g ((p.1, samplePrefix n p.2), p.2 n) =
          h (samplePrefix (n + 1) p.2, p.1) := by
        rw [hg, samplePrefix_succ]
        rfl
      simp only [h3] at h2
      rw [h2, hu]
    rw [lintegral_map hh (hm (n + 1)), h1, ← lintegral_map hum (hm n), ih,
      Measure.lintegral_compProd hum, Measure.lintegral_compProd hh,
      (newtonRule F H₀ ha).workingPrefix_step n,
      Measure.lintegral_bind (Kernel.aemeasurable _) hwm.aemeasurable]
    refine lintegral_congr fun x => ?_
    have h6 : Measurable fun q : (Fin n → E) × E => ∫⁻ θ, h (HarmonicRule.prefixStep n q, θ)
        ∂(newtonMixing F H₀ ha (n + 1) (HarmonicRule.prefixStep n q)) := hwm.comp hs
    rw [HarmonicRule.opinionStep, Kernel.map_apply _ hs, lintegral_map hwm hs,
      Kernel.lintegral_id_prod h6, newtonRule_opinion, Kernel.comp_apply, hu]
    have h4 : Measurable fun q : E × Θ => h (HarmonicRule.prefixStep n (x, q.1), q.2) :=
      hh.comp ((hs.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    have h5 := lintegral_mixture_swap F
      (compProd_sectR_posteriorKernel F (newtonMixing F H₀ ha n) x)
      (ENNReal.ofReal (1 - (a + n + 1)⁻¹)) (ENNReal.ofReal (a + n + 1)⁻¹) h4
    simp only [latentDraw_apply]
    rw [hg]
    refine h5.trans (lintegral_congr fun y => ?_)
    rw [Kernel.sectR_apply, ← newtonMixing_snoc]
    rfl

 
theorem snd_latentLaw : (latentLaw F H₀ ha).map Prod.snd = (newtonRule F H₀ ha).workingLaw := by
  refine eq_of_map_samplePrefix fun n => ?_
  have h1 : Measurable fun p : Θ × (ℕ → E) => (samplePrefix n p.2, p.1) :=
    ((measurable_samplePrefix n).comp measurable_snd).prodMk measurable_fst
  have h2 := congrArg Measure.fst (latentLaw_prefix F H₀ ha n)
  rw [Measure.fst_compProd, Measure.fst, Measure.map_map measurable_fst h1] at h2
  rw [← h2, Measure.map_map (measurable_samplePrefix n) measurable_snd]
  rfl



noncomputable def newtonLimit : Kernel (ℕ → E) Θ :=
  condDistrib Prod.fst Prod.snd (latentLaw F H₀ ha)

instance : IsMarkovKernel (newtonLimit F H₀ ha) := by
  unfold newtonLimit
  infer_instance

theorem compProd_newtonLimit : (newtonRule F H₀ ha).workingLaw ⊗ₘ newtonLimit F H₀ ha =
    (latentLaw F H₀ ha).map Prod.swap := by
  rw [← snd_latentLaw, newtonLimit,
    compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable]
  rfl



theorem map_compProd_newtonLimit (n : ℕ) :
    ((newtonRule F H₀ ha).workingLaw ⊗ₘ newtonLimit F H₀ ha).map (Prod.map (samplePrefix n) id) =
      ((newtonRule F H₀ ha).workingLaw.map (samplePrefix n)) ⊗ₘ newtonMixing F H₀ ha n := by
  rw [compProd_newtonLimit, Measure.map_map ((measurable_samplePrefix n).prodMap measurable_id)
    measurable_swap, ← latentLaw_prefix]
  rfl

end Latent

end CovarianceLoss.Intervention
