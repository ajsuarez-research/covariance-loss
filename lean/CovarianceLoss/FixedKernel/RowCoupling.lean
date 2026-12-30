import CovarianceLoss.FixedKernel.DrawRows
import CovarianceLoss.FixedKernel.IndependentDraws
import CovarianceLoss.StickFeatureMoments



















namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal

universe u

section Split

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} [IsProbabilityMeasure μ] {κ : Kernel A B} {η : Kernel A C} [IsMarkovKernel κ]
  [IsMarkovKernel η]

theorem lintegral_compProd_prod {f : A × B × C → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(μ ⊗ₘ (κ ×ₖ η)) = ∫⁻ a, ∫⁻ b, ∫⁻ c, f (a, b, c) ∂η a ∂κ a ∂μ := by
  rw [Measure.lintegral_compProd hf]
  refine lintegral_congr fun a => ?_
  have h : Measurable fun p : B × C => f (a, p) := hf.comp measurable_prodMk_left
  rw [Kernel.prod_apply, lintegral_prod _ h.aemeasurable]

theorem map_compProd_prod_fst :
    (μ ⊗ₘ (κ ×ₖ η)).map (fun p => (p.1, p.2.1)) = μ ⊗ₘ κ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable fun p : A × B × C => (p.1, p.2.1) :=
    measurable_fst.prodMk measurable_snd.fst
  have h : Measurable fun p : A × B × C => f (p.1, p.2.1) := hf.comp hm
  rw [lintegral_map hf hm, lintegral_compProd_prod h, Measure.lintegral_compProd hf]
  simp only [lintegral_const, measure_univ, mul_one]

theorem map_compProd_prod_snd :
    (μ ⊗ₘ (κ ×ₖ η)).map (fun p => (p.1, p.2.2)) = μ ⊗ₘ η := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable fun p : A × B × C => (p.1, p.2.2) :=
    measurable_fst.prodMk measurable_snd.snd
  have h : Measurable fun p : A × B × C => f (p.1, p.2.2) := hf.comp hm
  rw [lintegral_map hf hm, lintegral_compProd_prod h, Measure.lintegral_compProd hf]
  simp only [lintegral_const, measure_univ, mul_one]

 
theorem hasCondDistrib_compProd_prod :
    HasCondDistrib (fun p : A × B × C => p.2.2) (fun p => (p.1, p.2.1))
      (Kernel.prodMkRight B η) (μ ⊗ₘ (κ ×ₖ η)) := by
  have hm : Measurable fun p : A × B × C => (p.1, p.2.1) :=
    measurable_fst.prodMk measurable_snd.fst
  have hm2 : Measurable fun p : A × B × C => ((p.1, p.2.1), p.2.2) :=
    hm.prodMk measurable_snd.snd
  refine ⟨hm2.aemeasurable, ?_⟩
  rw [map_compProd_prod_fst]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h : Measurable fun p : A × B × C => f ((p.1, p.2.1), p.2.2) := hf.comp hm2
  have h2 : Measurable fun r : A × B => ∫⁻ c, f (r, c) ∂(Kernel.prodMkRight B η) r :=
    Measurable.lintegral_kernel_prod_right' hf
  rw [lintegral_map hf hm2, lintegral_compProd_prod h, Measure.lintegral_compProd hf,
    Measure.lintegral_compProd h2]
  simp only [Kernel.prodMkRight_apply]

end Split

section Coupling

variable {E : Type u} [MeasurableSpace E]



noncomputable def stickSource (s : ℝ) (q : Measure E) : Measure (ℕ → ℝ × E) :=
  Measure.infinitePi fun _ : ℕ => (betaMeasure s 1).prod q

theorem isProbabilityMeasure_stickSource {s : ℝ} (hs : 0 < s) (q : Measure E)
    [IsProbabilityMeasure q] : IsProbabilityMeasure (stickSource s q) := by
  have := isProbabilityMeasureBeta hs (zero_lt_one' ℝ)
  unfold stickSource
  infer_instance

 
noncomputable def atomDraw (ω : ℕ → ℝ × E) (y : ℕ → E) : ProbabilityMeasure E :=
  stick fun j => ((ω j).1, y j)

theorem measurable_atomDraw :
    Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) => atomDraw p.1 p.2 :=
  measurable_stick.comp (Measurable.of_eval fun j =>
    ((measurable_pi_apply j).comp measurable_fst).fst.prodMk
      ((measurable_pi_apply j).comp measurable_snd))

variable (K : Kernel E E) [IsMarkovKernel K]

 
noncomputable def directing (ω : ℕ → ℝ × E) : ProbabilityMeasure E := rowMix K (stick ω)

theorem measurable_directing : Measurable (directing K) :=
  (measurable_rowMix K).comp measurable_stick

 
theorem rowStickLaw_eq_map_directing {s : ℝ} (hs : 0 < s) (q : Measure E)
    [IsProbabilityMeasure q] : rowStickLaw K s hs q = (stickSource s q).map (directing K) :=
  (rowStickLaw_eq_series K hs q).1

theorem evaluation_comp_stickLaw {F : Type*} [MeasurableSpace F] {s : ℝ} (hs : 0 < s)
    (q : Measure F) [IsProbabilityMeasure q] : evaluation F ∘ₘ stickLaw s hs q = q :=
  mixture_eq_of_mean (M := evaluation F) (μ := stickLaw s hs q) q fun _ hA => cell_mean hs q hA

 
theorem evaluation_comp_rowStickLaw {s : ℝ} (hs : 0 < s) (q : Measure E)
    [IsProbabilityMeasure q] (hq : K ∘ₘ q = q) : evaluation E ∘ₘ rowStickLaw K s hs q = q := by
  have h1 : evaluation E ∘ₘ rowStickLaw K s hs q = (K ∘ₖ evaluation E) ∘ₘ stickLaw s hs q := by
    rw [rowStickLaw, Measure.bind_map (measurable_rowMix K).aemeasurable
      (evaluation E).aemeasurable]
    refine congrArg (fun g => (stickLaw s hs q).bind g) (funext fun m => ?_)
    rw [Kernel.comp_apply]
    rfl
  rw [h1, ← Measure.comp_assoc, evaluation_comp_stickLaw, hq]

variable [StandardBorelSpace E] [Nonempty E]




noncomputable def rowCoupling (s : ℝ) (q : Measure E) :
    Measure ((ℕ → ℝ × E) × (ℕ → E) × (ℕ → E)) :=
  stickSource s q ⊗ₘ ((drawSequence E).comap (directing K) (measurable_directing K) ×ₖ
    drawRows (K.comap Prod.snd measurable_snd))

theorem isProbabilityMeasure_rowCoupling {s : ℝ} (hs : 0 < s) (q : Measure E)
    [IsProbabilityMeasure q] : IsProbabilityMeasure (rowCoupling K s q) := by
  have := isProbabilityMeasure_stickSource hs q
  unfold rowCoupling
  infer_instance

variable {K} {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]

include hs in
 
theorem map_directing : (rowCoupling K s q).map (fun p => directing K p.1) =
    rowStickLaw K s hs q := by
  have := isProbabilityMeasure_stickSource hs q
  have h1 : (rowCoupling K s q).map Prod.fst = stickSource s q := Measure.fst_compProd _ _
  have h2 := Measure.map_map (μ := rowCoupling K s q) (measurable_directing K) measurable_fst
  rw [h1] at h2
  exact h2.symm.trans (rowStickLaw_eq_map_directing K hs q).symm

include hs in
 
theorem map_draws : (rowCoupling K s q).map (fun p => p.2.1) =
    drawSequence E ∘ₘ rowStickLaw K s hs q := by
  have := isProbabilityMeasure_stickSource hs q
  have hm : Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => (p.1, p.2.1) :=
    measurable_fst.prodMk measurable_snd.fst
  have h1 : (rowCoupling K s q).map (fun p => (p.1, p.2.1)) =
      stickSource s q ⊗ₘ (drawSequence E).comap (directing K) (measurable_directing K) :=
    map_compProd_prod_fst
  have h2 := Measure.map_map (μ := rowCoupling K s q) measurable_snd hm
  rw [h1] at h2
  have h3 : (stickSource s q ⊗ₘ (drawSequence E).comap (directing K) (measurable_directing K)).map
      Prod.snd = (drawSequence E).comap (directing K) (measurable_directing K) ∘ₘ stickSource s q :=
    Measure.snd_compProd _ _
  refine h2.symm.trans (h3.trans ?_)
  rw [rowStickLaw_eq_map_directing,
    Measure.bind_map (measurable_directing K).aemeasurable (Kernel.aemeasurable _)]
  rfl

 
noncomputable def pairDraw (ω : ℕ → ℝ × E) (y : ℕ → E) : ProbabilityMeasure (E × E) :=
  stick fun j => ((ω j).1, ((ω j).2, y j))

omit [StandardBorelSpace E] [Nonempty E] in
theorem atomDraw_eq (ω : ℕ → ℝ × E) (y : ℕ → E) :
    atomDraw ω y = pushProbability measurable_snd (pairDraw ω y) :=
  stick_map (E := E × E) measurable_snd fun j => ((ω j).1, ((ω j).2, y j))

omit [StandardBorelSpace E] [Nonempty E] in
theorem stick_eq_pairDraw (ω : ℕ → ℝ × E) (y : ℕ → E) :
    stick ω = pushProbability measurable_fst (pairDraw ω y) :=
  stick_map (E := E × E) measurable_fst fun j => ((ω j).1, ((ω j).2, y j))

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_pairDraw :
    Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) => pairDraw p.1 p.2 :=
  measurable_stick.comp (Measurable.of_eval fun j =>
    ((measurable_pi_apply j).comp measurable_fst).fst.prodMk
      (((measurable_pi_apply j).comp measurable_fst).snd.prodMk
        ((measurable_pi_apply j).comp measurable_snd)))

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_pairDraw_last :
    Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => pairDraw p.1 p.2.2 :=
  measurable_stick.comp (Measurable.of_eval fun j =>
    ((measurable_pi_apply j).comp measurable_fst).fst.prodMk
      (((measurable_pi_apply j).comp measurable_fst).snd.prodMk
        ((measurable_pi_apply j).comp measurable_snd.snd)))

include hs in
 
theorem map_pairDraw : (rowCoupling K s q).map (fun p => pairDraw p.1 p.2.2) =
    stickLaw s hs (q ⊗ₘ K) := by
  have := isProbabilityMeasure_stickSource hs q
  have := isProbabilityMeasureBeta hs (zero_lt_one' ℝ)
  have hm : Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => (p.1, p.2.2) :=
    measurable_fst.prodMk measurable_snd.snd
  have h1 : (rowCoupling K s q).map (fun p => (p.1, p.2.2)) =
      stickSource s q ⊗ₘ drawRows (K.comap Prod.snd measurable_snd) := map_compProd_prod_snd
  have hpair : Measurable fun (p : (ℕ → ℝ × E) × (ℕ → E)) (j : ℕ) => (p.1 j, p.2 j) :=
    Measurable.of_eval fun j => ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  have h2 := map_pair_drawRows (K.comap (Prod.snd : ℝ × E → E) measurable_snd)
    ((betaMeasure s 1).prod q)
  have hT : Measurable fun r : (ℝ × E) × E => (r.1.1, (r.1.2, r.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have h3 : ((betaMeasure s 1).prod q ⊗ₘ K.comap Prod.snd measurable_snd).map
      (fun r => (r.1.1, (r.1.2, r.2))) = (betaMeasure s 1).prod (q ⊗ₘ K) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hf1 : Measurable fun r : (ℝ × E) × E => f (r.1.1, (r.1.2, r.2)) := hf.comp hT
    have hf2 : Measurable fun r : ℝ × E =>
        ∫⁻ y, f (r.1, (r.2, y)) ∂(K.comap Prod.snd measurable_snd) r :=
      Measurable.lintegral_kernel_prod_right' hf1
    rw [lintegral_map hf hT, Measure.lintegral_compProd hf1, lintegral_prod _ hf2.aemeasurable,
      lintegral_prod _ hf.aemeasurable]
    refine lintegral_congr fun w => ?_
    have hf3 : Measurable fun r : E × E => f (w, r) := hf.comp measurable_prodMk_left
    rw [Measure.lintegral_compProd hf3]
    rfl
  have h4 := Measure.infinitePi_map_pi
    (fun _ : ℕ => (betaMeasure s 1).prod q ⊗ₘ K.comap Prod.snd measurable_snd)
    (f := fun _ r => (r.1.1, (r.1.2, r.2))) fun _ => hT
  have hT' : Measurable fun (x : ℕ → (ℝ × E) × E) (j : ℕ) => ((x j).1.1, ((x j).1.2, (x j).2)) :=
    Measurable.of_eval fun j => hT.comp (measurable_pi_apply j)
  simp only [h3] at h4
  have h5 := Measure.map_map (μ := rowCoupling K s q) (measurable_pairDraw (E := E)) hm
  rw [h1] at h5
  have h6 : (stickSource s q ⊗ₘ drawRows (K.comap Prod.snd measurable_snd)).map
      (fun (p : (ℕ → ℝ × E) × (ℕ → E)) (j : ℕ) => ((p.1 j).1, ((p.1 j).2, p.2 j))) =
        Measure.infinitePi fun _ : ℕ => (betaMeasure s 1).prod (q ⊗ₘ K) := by
    rw [← h4, ← h2, Measure.map_map hT' hpair]
    rfl
  have h7 : stickLaw s hs (q ⊗ₘ K) =
      (Measure.infinitePi fun _ : ℕ => (betaMeasure s 1).prod (q ⊗ₘ K)).map stick := rfl
  have hTp : Measurable fun (p : (ℕ → ℝ × E) × (ℕ → E)) (j : ℕ) =>
      ((p.1 j).1, ((p.1 j).2, p.2 j)) := hT'.comp hpair
  refine h5.symm.trans ?_
  rw [h7, ← h6, Measure.map_map measurable_stick hTp]
  rfl

include hs in
 
theorem map_atomDraw (hq : K ∘ₘ q = q) :
    (rowCoupling K s q).map (fun p => atomDraw p.1 p.2.2) = stickLaw s hs q := by
  have hm := measurable_pairDraw_last (E := E)
  have h1 := Measure.map_map (μ := rowCoupling K s q)
    (measurable_pushProbability (measurable_snd (α := E) (β := E))) hm
  rw [map_pairDraw hs q, map_pushProbability_stickLaw hs _ measurable_snd] at h1
  have h2 : (q ⊗ₘ K).map Prod.snd = q := (Measure.snd_compProd _ _).trans hq
  rw [stickLaw_congr (hr := hs) rfl h2] at h1
  rw [h1]
  exact congrArg (fun g => (rowCoupling K s q).map g) (funext fun p => atomDraw_eq p.1 p.2.2)

section Feature

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

 
noncomputable def residual (K : Kernel E E) (Φ : E → H) (r : E × E) : H :=
  Φ r.2 - ∫ y, Φ y ∂K r.1

omit [StandardBorelSpace E] [Nonempty E] [IsMarkovKernel K] [CompleteSpace H] in
theorem stronglyMeasurable_residual (hΦ : StronglyMeasurable Φ) :
    StronglyMeasurable (residual K Φ) :=
  (hΦ.comp_measurable measurable_snd).sub (hΦ.integral_kernel.comp_measurable measurable_fst)

variable {q}

omit [StandardBorelSpace E] [Nonempty E] [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem memLp_snd (hq : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    MemLp (fun r : E × E => Φ r.2) 2 (q ⊗ₘ K) := by
  have h2 : (q ⊗ₘ K).map Prod.snd = q := (Measure.snd_compProd _ _).trans hq
  have h3 : MemLp Φ 2 ((q ⊗ₘ K).map Prod.snd) := by rwa [h2]
  exact (memLp_map_measure_iff hΦ.aestronglyMeasurable measurable_snd.aemeasurable).1 h3

omit [StandardBorelSpace E] [Nonempty E] in
theorem memLp_fst (hq : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    MemLp (fun r : E × E => ∫ y, Φ y ∂K r.1) 2 (q ⊗ₘ K) := by
  have h1 : MemLp (fun x => ∫ y, Φ y ∂K x) 2 q := memLp_feature_mean (by rwa [hq])
  have h2 : (q ⊗ₘ K).map Prod.fst = q := Measure.fst_compProd _ _
  have h3 : MemLp (fun x => ∫ y, Φ y ∂K x) 2 ((q ⊗ₘ K).map Prod.fst) := by rwa [h2]
  exact (memLp_map_measure_iff hΦ.integral_kernel.aestronglyMeasurable
    measurable_fst.aemeasurable).1 h3

omit [StandardBorelSpace E] [Nonempty E] in
theorem integral_residual (hq : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    ∫ r, residual K Φ r ∂(q ⊗ₘ K) = 0 := by
  have h1 := (memLp_snd hq hΦ hi).integrable (by norm_num)
  have h2 := (memLp_fst hq hΦ hi).integrable (by norm_num)
  have h3 : (q ⊗ₘ K).map Prod.snd = q := (Measure.snd_compProd _ _).trans hq
  have h4 : (q ⊗ₘ K).map Prod.fst = q := Measure.fst_compProd _ _
  have h5 : ∫ r : E × E, Φ r.2 ∂(q ⊗ₘ K) = ∫ y, Φ y ∂q := by
    rw [← integral_map measurable_snd.aemeasurable hΦ.aestronglyMeasurable, h3]
  have h6 : ∫ r : E × E, (∫ y, Φ y ∂K r.1) ∂(q ⊗ₘ K) = ∫ x, ∫ y, Φ y ∂K x ∂q := by
    rw [← integral_map (f := fun x => ∫ y, Φ y ∂K x) measurable_fst.aemeasurable
      hΦ.integral_kernel.aestronglyMeasurable, h4]
  simp only [residual]
  rw [integral_sub h1 h2, h5, h6, invariant_average hq (hi.integrable (by norm_num)), sub_self]

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem integral_norm_sq_residual (hq : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 q) : ∫ r, ‖residual K Φ r‖ ^ 2 ∂(q ⊗ₘ K) = kernelLoss q K Φ := by
  have h1 : MemLp (residual K Φ) 2 (q ⊗ₘ K) := (memLp_snd hq hΦ hi).sub (memLp_fst hq hΦ hi)
  rw [Measure.integral_compProd h1.norm.integrable_sq, kernelLoss]
  have h2 : MemLp Φ 2 (K ∘ₘ q) := by rwa [hq]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_integrable_of_integrable_comp h2.norm.integrable_sq] with x hx
  exact (featureVariance_eq
    ((memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2 hx)).symm

include hs in


theorem ae_sub_eq (hq : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    ∀ᵐ p ∂(rowCoupling K s q),
      Integrable Φ (atomDraw p.1 p.2.2 : Measure E) ∧ Integrable Φ (directing K p.1 : Measure E) ∧
      ∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E) - ∫ z, Φ z ∂(directing K p.1 : Measure E) =
        ∫ r, residual K Φ r ∂(pairDraw p.1 p.2.2 : Measure (E × E)) := by
  have hm := measurable_pairDraw_last (E := E)
  have h1 : Integrable (fun r : E × E => Φ r.2) (evaluation (E × E) ∘ₘ stickLaw s hs (q ⊗ₘ K)) := by
    rw [evaluation_comp_stickLaw]
    exact (memLp_snd hq hΦ hi).integrable (by norm_num)
  have h2 : Integrable (fun r : E × E => ∫ y, Φ y ∂K r.1)
      (evaluation (E × E) ∘ₘ stickLaw s hs (q ⊗ₘ K)) := by
    rw [evaluation_comp_stickLaw]
    exact (memLp_fst hq hΦ hi).integrable (by norm_num)
  have h3 : Integrable Φ (evaluation E ∘ₘ rowStickLaw K s hs q) := by
    rw [evaluation_comp_rowStickLaw K hs q hq]
    exact hi.integrable (by norm_num)
  have h4 : ∀ᵐ (m : ProbabilityMeasure (E × E))
      ∂((rowCoupling K s q).map fun p => pairDraw p.1 p.2.2),
      Integrable (fun r : E × E => Φ r.2) (m : Measure (E × E)) ∧
        Integrable (fun r : E × E => ∫ y, Φ y ∂K r.1) (m : Measure (E × E)) := by
    rw [map_pairDraw hs q]
    exact (Measure.ae_integrable_of_integrable_comp h1).and
      (Measure.ae_integrable_of_integrable_comp h2)
  have h5 : ∀ᵐ (m : ProbabilityMeasure E) ∂((rowCoupling K s q).map fun p => directing K p.1),
      Integrable Φ (m : Measure E) := by
    rw [map_directing hs q]
    exact Measure.ae_integrable_of_integrable_comp h3
  have hd : Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => directing K p.1 :=
    (measurable_directing K).comp measurable_fst
  filter_upwards [ae_of_ae_map hm.aemeasurable h4, ae_of_ae_map hd.aemeasurable h5]
    with p hp1 hp2
  set m : Measure (E × E) := (pairDraw p.1 p.2.2 : Measure (E × E)) with hmdef
  have e1 : (atomDraw p.1 p.2.2 : Measure E) = m.map Prod.snd :=
    congrArg (fun r : ProbabilityMeasure E => (r : Measure E)) (atomDraw_eq p.1 p.2.2)
  have e2 : (stick p.1 : Measure E) = m.map Prod.fst :=
    congrArg (fun r : ProbabilityMeasure E => (r : Measure E)) (stick_eq_pairDraw p.1 p.2.2)
  have e3 : (directing K p.1 : Measure E) = K ∘ₘ (stick p.1 : Measure E) := rfl
  refine ⟨?_, hp2, ?_⟩
  · rw [e1, integrable_map_measure hΦ.aestronglyMeasurable measurable_snd.aemeasurable]
    exact hp1.1
  · have h6 := setIntegral_feature_mean (M := K) (μ := (stick p.1 : Measure E)) hp2 Set.univ
    rw [Measure.restrict_univ] at h6
    rw [e3, ← h6, e1, e2, integral_map measurable_snd.aemeasurable hΦ.aestronglyMeasurable,
      integral_map (f := fun x => ∫ y, Φ y ∂K x) measurable_fst.aemeasurable
        hΦ.integral_kernel.aestronglyMeasurable, ← integral_sub hp1.1 hp1.2]
    rfl

include hs in
 
theorem integral_norm_sq_coupling (hq : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 q) :
    ∫ p, ‖∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E) - ∫ z, Φ z ∂(directing K p.1 : Measure E)‖ ^ 2
      ∂(rowCoupling K s q) = kernelLoss q K Φ / (s + 1) := by
  have hm := measurable_pairDraw_last (E := E)
  have hr := stronglyMeasurable_residual (K := K) hΦ
  have hr2 : MemLp (residual K Φ) 2 (q ⊗ₘ K) := (memLp_snd hq hΦ hi).sub (memLp_fst hq hΦ hi)
  have h1 := stick_centered_second (q := q ⊗ₘ K) hs hr hr2 (integral_residual hq hΦ hi)
  have h2 : StronglyMeasurable fun m : ProbabilityMeasure (E × E) =>
      ‖∫ r, residual K Φ r ∂(m : Measure (E × E))‖ ^ 2 :=
    ((hr.integral_kernel (κ := evaluation (E × E))).norm).pow 2
  rw [← map_pairDraw hs q, integral_map hm.aemeasurable h2.aestronglyMeasurable,
    integral_norm_sq_residual hq hΦ hi] at h1
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [ae_sub_eq hs hq hΦ hi] with p hp
  rw [hp.2.2]

end Feature

end Coupling

end CovarianceLoss.FixedKernel
