import CovarianceLoss.FixedKernel.RowCoupling












namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {K : Kernel E E}
  [IsMarkovKernel K]

section Mean

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurable_atomDraw_left (ω : ℕ → ℝ × E) : Measurable (atomDraw ω) :=
  measurable_stick.comp (Measurable.of_eval fun j =>
    measurable_const.prodMk (measurable_pi_apply j))

omit [StandardBorelSpace E] [Nonempty E] in
theorem atomDraw_apply {ω : ℕ → ℝ × E} (hω : rawStick ω Set.univ = 1) (y : ℕ → E) {A : Set E}
    (hA : MeasurableSet A) : (atomDraw ω y : Measure E) A =
      ∑' k, stickWeight ω k * Measure.dirac (y k) A := by
  have h1 : rawStick (fun j => ((ω j).1, y j)) Set.univ = rawStick ω Set.univ := by
    rw [rawStick_apply _ MeasurableSet.univ, rawStick_apply _ MeasurableSet.univ]
    refine tsum_congr fun k => ?_
    simp only [measure_univ]
    rfl
  rw [atomDraw, stick_eq (h1.trans hω), rawStick_apply _ hA]
  rfl

 
theorem evaluation_comp_atomDraw {ω : ℕ → ℝ × E} (hω : rawStick ω Set.univ = 1) :
    evaluation E ∘ₘ (drawRows (K.comap Prod.snd measurable_snd) ω).map (atomDraw ω) =
      (directing K ω : Measure E) := by
  have hm := measurable_atomDraw_left ω
  have h1 : (directing K ω : Measure E) = K ∘ₘ rawStick ω := by
    change K ∘ₘ (stick ω : Measure E) = _
    rw [stick_eq hω]
  ext A hA
  rw [Measure.bind_apply hA (evaluation E).aemeasurable,
    lintegral_map ((evaluation E).measurable_coe hA) hm, h1, comp_rawStick, Measure.sum_apply _ hA]
  simp only [evaluation_apply, atomDraw_apply hω _ hA, smul_apply, smul_eq_mul]
  have h2 (k : ℕ) : Measurable fun y : ℕ → E => Measure.dirac (y k) A :=
    (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (measurable_pi_apply k))
  rw [lintegral_tsum fun k => ((h2 k).const_mul _).aemeasurable]
  refine tsum_congr fun k => ?_
  rw [lintegral_const_mul _ (h2 k)]
  congr 1
  have h3 : (drawRows (K.comap Prod.snd measurable_snd) ω).map (fun y : ℕ → E => y k) =
      K (ω k).2 := by
    rw [drawRows_apply, Measure.infinitePi_map_eval, Kernel.comap_apply]
  have h4 := lintegral_map (μ := drawRows (K.comap Prod.snd measurable_snd) ω)
    (f := fun e : E => Measure.dirac e A) (g := fun y : ℕ → E => y k)
    ((Measure.measurable_coe hA).comp Measure.measurable_dirac) (measurable_pi_apply k)
  rw [h3] at h4
  rw [← h4]
  simp only [Measure.dirac_apply' _ hA]
  exact lintegral_indicator_one hA

end Mean

section CondExp

variable {s : ℝ} (hs : 0 < s) {q : Measure E} [IsProbabilityMeasure q] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}

omit [CompleteSpace H] in
include hs in
theorem integrable_atomDraw (hq : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    Integrable (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) =>
      ∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E)) (rowCoupling K s q) := by
  have hm : Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => atomDraw p.1 p.2.2 :=
    measurable_stick.comp (Measurable.of_eval fun j =>
      ((measurable_pi_apply j).comp measurable_fst).fst.prodMk
        ((measurable_pi_apply j).comp measurable_snd.snd))
  have h1 : Integrable Φ (evaluation E ∘ₘ stickLaw s hs q) := by
    rw [evaluation_comp_stickLaw]
    exact hi.integrable (by norm_num)
  have h2 : Integrable (fun m : ProbabilityMeasure E => ∫ z, Φ z ∂(evaluation E m))
      (stickLaw s hs q) := integrable_feature_mean h1
  rw [← map_atomDraw hs q hq] at h2
  exact (integrable_map_measure (hΦ.integral_kernel (κ := evaluation E)).aestronglyMeasurable
    hm.aemeasurable).1 h2

include hs in
 
theorem condExp_atomDraw (hq : K ∘ₘ q = q) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    (rowCoupling K s q)[fun p => ∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E) |
        MeasurableSpace.comap (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => (p.1, p.2.1))
          inferInstance] =ᵐ[rowCoupling K s q]
      fun p => ∫ z, Φ z ∂(directing K p.1 : Measure E) := by
  have := isProbabilityMeasure_stickSource hs q
  have := isProbabilityMeasure_rowCoupling (K := K) hs q
  have hX : Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => (p.1, p.2.1) :=
    measurable_fst.prodMk measurable_snd.fst
  have hY : Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => p.2.2 := measurable_snd.snd
  have ha : Measurable fun r : ((ℕ → ℝ × E) × (ℕ → E)) × (ℕ → E) => atomDraw r.1.1 r.2 :=
    measurable_stick.comp (Measurable.of_eval fun j =>
      ((measurable_pi_apply j).comp measurable_fst.fst).fst.prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  have hf : StronglyMeasurable fun r : ((ℕ → ℝ × E) × (ℕ → E)) × (ℕ → E) =>
      ∫ z, Φ z ∂(evaluation E (atomDraw r.1.1 r.2)) :=
    (hΦ.integral_kernel (κ := evaluation E)).comp_measurable ha
  have h1 := condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable hf
    (integrable_atomDraw hs hq hΦ hi)
  have h2 := ae_of_ae_map hX.aemeasurable
    ((hasCondDistrib_iff_condDistrib_ae_eq hX.aemeasurable hY.aemeasurable).mp
      (hasCondDistrib_compProd_prod (μ := stickSource s q)
        (κ := (drawSequence E).comap (directing K) (measurable_directing K))
        (η := drawRows (K.comap Prod.snd measurable_snd))))
  have h3 : ∀ᵐ p ∂(rowCoupling K s q), rawStick p.1 Set.univ = 1 := by
    have h4 : ∀ᵐ ω ∂((rowCoupling K s q).map Prod.fst), rawStick ω Set.univ = 1 := by
      rw [show (rowCoupling K s q).map Prod.fst = stickSource s q from Measure.fst_compProd _ _]
      exact ae_rawStick_univ hs q
    exact ae_of_ae_map measurable_fst.aemeasurable h4
  refine h1.trans ?_
  filter_upwards [h2, h3, ae_sub_eq hs hq hΦ hi] with p e1 e2 e3
  rw [show condDistrib (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => p.2.2) (fun p => (p.1, p.2.1))
    (rowCoupling K s q) (p.1, p.2.1) = drawRows (K.comap Prod.snd measurable_snd) p.1 from e1]
  have hm := measurable_atomDraw_left p.1
  have e4 := evaluation_comp_atomDraw (K := K) e2
  have e5 : Integrable Φ (evaluation E ∘ₘ
      (drawRows (K.comap Prod.snd measurable_snd) p.1).map (atomDraw p.1)) := by
    rw [e4]
    exact e3.2.1
  have e6 := setIntegral_feature_mean e5 Set.univ
  rw [Measure.restrict_univ, e4, integral_map hm.aemeasurable
    (hΦ.integral_kernel (κ := evaluation E)).aestronglyMeasurable] at e6
  exact e6

end CondExp

section Rule

variable [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

 
theorem measurable_occupation_joinedPath {b : ℝ} (R : HarmonicRule E b) {n : ℕ} (x : Fin n → E) :
    Measurable fun y : ℕ → E => R.occupation (joinedPath x y) := by
  have h : Measurable fun y : ℕ → E => joinedPath x y :=
    (measurable_joinedPath n).comp measurable_prodMk_left
  exact R.measurable_occupation.comp h



theorem ae_directing_eq {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] {b : ℝ}
    (R : HarmonicRule E b) {n : ℕ} (x : Fin n → E) :
    ∀ᵐ p ∂(rowCoupling K s q), directing K p.1 = R.occupation (joinedPath x p.2.1) := by
  have := isProbabilityMeasure_stickSource hs q
  have := probabilityMeasure_standardBorel E
  have hm : Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => (p.1, p.2.1) :=
    measurable_fst.prodMk measurable_snd.fst
  have ho := measurable_occupation_joinedPath R x
  have h1 : ∀ᵐ r ∂((rowCoupling K s q).map fun p => (p.1, p.2.1)),
      directing K r.1 = R.occupation (joinedPath x r.2) := by
    rw [show (rowCoupling K s q).map (fun p => (p.1, p.2.1)) =
      stickSource s q ⊗ₘ (drawSequence E).comap (directing K) (measurable_directing K)
        from map_compProd_prod_fst]
    refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun
      ((measurable_directing K).comp measurable_fst) (ho.comp measurable_snd)) ?_
    refine ae_of_all _ fun ω => ?_
    filter_upwards [ae_occupation_joinedPath R x (directing K ω)] with y hy
    exact hy.symm
  exact ae_of_ae_map hm.aemeasurable h1

variable {a : ℝ} {R : HarmonicRule E a} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Φ : E → H}

 
theorem condExp_atomDraw_continuation {s : ℝ} (hs : 0 < s) {q : Measure E}
    [IsProbabilityMeasure q] (hq : K ∘ₘ q = q) (hK : ∀ x, K ∘ₘ K x = K x)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    (rowCoupling K s q)[fun p => ∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E) |
        MeasurableSpace.comap (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => p.2.1) inferInstance]
      =ᵐ[rowCoupling K s q] fun p => ∫ z, Φ z ∂(directing K p.1 : Measure E) := by
  have := isProbabilityMeasure_rowCoupling (K := K) hs q
  let R := ofFixedKernel hs hq hK
  have hX : Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => (p.1, p.2.1) :=
    measurable_fst.prodMk measurable_snd.fst
  have hle : MeasurableSpace.comap
      (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => p.2.1) inferInstance ≤
        MeasurableSpace.comap (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => (p.1, p.2.1))
          inferInstance := by
    have h1 : (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => p.2.1) =
        Prod.snd ∘ fun p => (p.1, p.2.1) := rfl
    rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have h2 := condExp_condExp_of_le (μ := rowCoupling K s q)
    (f := fun p => ∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E)) hle hX.comap_le
  have h3 : (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => ∫ z, Φ z ∂(directing K p.1 : Measure E))
      =ᵐ[rowCoupling K s q]
        fun p => ∫ z, Φ z ∂(R.occupation (joinedPath Fin.elim0 p.2.1) : Measure E) := by
    filter_upwards [ae_directing_eq (K := K) hs q R Fin.elim0] with p hp
    rw [hp]
  have h4 := (condExp_atomDraw hs hq hΦ hi).trans h3
  have hY : Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => p.2.1 := measurable_snd.fst
  have h5 : StronglyMeasurable fun y : ℕ → E =>
      ∫ z, Φ z ∂(evaluation E (R.occupation (joinedPath Fin.elim0 y))) :=
    (hΦ.integral_kernel (κ := evaluation E)).comp_measurable
      (measurable_occupation_joinedPath R Fin.elim0)
  have h6 := h5.comp_measurable (comap_measurable
    fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => p.2.1)
  have h7 : Integrable (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) =>
      ∫ z, Φ z ∂(R.occupation (joinedPath Fin.elim0 p.2.1) : Measure E)) (rowCoupling K s q) :=
    integrable_condExp.congr h4
  have h8 := condExp_of_stronglyMeasurable hY.comap_le h6 h7
  exact h2.symm.trans ((condExp_congr_ae h4).trans
    ((Filter.EventuallyEq.of_eq h8).trans h3.symm))

 
theorem condExp_atomDraw_prefix {s : ℝ} (hs : 0 < s) {q : Measure E}
    [IsProbabilityMeasure q] (hq : K ∘ₘ q = q) (hK : ∀ x, K ∘ₘ K x = K x)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) (N : ℕ) :
    (rowCoupling K s q)[fun p => ∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E) |
        MeasurableSpace.comap
          (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => samplePrefix N p.2.1) inferInstance]
      =ᵐ[rowCoupling K s q]
        fun p => ∫ z, Φ z ∂((ofFixedKernel hs hq hK).opinion N (samplePrefix N p.2.1)) := by
  have := isProbabilityMeasure_rowCoupling (K := K) hs q
  have := probabilityMeasure_standardBorel E
  have hne : Nonempty (ProbabilityMeasure E) := ⟨⟨q, inferInstance⟩⟩
  set R := ofFixedKernel hs hq hK with hR
  have hR0 : R.opinion 0 Fin.elim0 = q := by
    change cellOpinion q K s 0 Fin.elim0 = q
    rw [cellOpinion_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_zero,
      add_zero, div_self hs.ne', ENNReal.ofReal_one, one_smul]
  have hY : Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => p.2.1 := measurable_snd.fst
  have hlaw : (rowCoupling K s q).map (fun p => p.2.1) = R.workingLaw := by
    rw [map_draws hs q, (usesKernel_ofFixedKernel hs hq hK).workingLaw_eq_mixture hs]
    exact congrArg (fun μ => drawSequence E ∘ₘ μ) (rowStickLaw_congr K rfl hR0.symm)
  have hX : Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => samplePrefix N p.2.1 :=
    (measurable_samplePrefix N).comp hY
  have hO : Measurable fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => R.occupation p.2.1 :=
    R.measurable_occupation.comp hY
  have hle : MeasurableSpace.comap
      (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => samplePrefix N p.2.1) inferInstance ≤
        MeasurableSpace.comap (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => p.2.1)
          inferInstance := by
    have h1 : (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => samplePrefix N p.2.1) =
        samplePrefix N ∘ fun p => p.2.1 := rfl
    rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_samplePrefix N).comap_le
  have h2 := condExp_condExp_of_le (μ := rowCoupling K s q)
    (f := fun p => ∫ z, Φ z ∂(atomDraw p.1 p.2.2 : Measure E)) hle hY.comap_le
  have h3 : (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => ∫ z, Φ z ∂(directing K p.1 : Measure E))
      =ᵐ[rowCoupling K s q] fun p => ∫ z, Φ z ∂(evaluation E (R.occupation p.2.1)) := by
    filter_upwards [ae_directing_eq (K := K) hs q R Fin.elim0] with p hp
    rw [hp, joinedPath_elim0, evaluation_apply]
  have h4 := (condExp_atomDraw_continuation hs hq hK hΦ hi).trans h3
  have h5 : HasCondDistrib (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) => R.occupation p.2.1)
      (fun p => samplePrefix N p.2.1) (R.occupationPosterior N) (rowCoupling K s q) := by
    refine ⟨(hX.prodMk hO).aemeasurable, ?_⟩
    have h6 := (R.occupationPosterior_condDistrib N).map_eq
    have h7 := Measure.map_map (μ := rowCoupling K s q)
      ((measurable_samplePrefix (E := E) N).prodMk R.measurable_occupation) hY
    have h8 := Measure.map_map (μ := rowCoupling K s q) (measurable_samplePrefix (E := E) N) hY
    rw [hlaw] at h7 h8
    rw [h8] at h6
    exact h7.symm.trans h6
  have h6 : Integrable (fun p : (ℕ → ℝ × E) × (ℕ → E) × (ℕ → E) =>
      ∫ z, Φ z ∂(evaluation E (R.occupation p.2.1))) (rowCoupling K s q) :=
    integrable_condExp.congr h4
  have hf : StronglyMeasurable fun r : (Fin N → E) × ProbabilityMeasure E =>
      ∫ z, Φ z ∂(evaluation E r.2) :=
    (hΦ.integral_kernel (κ := evaluation E)).comp_measurable measurable_snd
  have h7 := condExp_prod_ae_eq_integral_condDistrib hX hO.aemeasurable hf h6
  have h8 := ae_of_ae_map hX.aemeasurable
    ((hasCondDistrib_iff_condDistrib_ae_eq hX.aemeasurable hO.aemeasurable).mp h5)
  have h9 : ∀ᵐ p ∂(rowCoupling K s q), Integrable Φ (R.opinion N (samplePrefix N p.2.1)) := by
    have e1 : R.opinion N ∘ₘ ((rowCoupling K s q).map fun p => samplePrefix N p.2.1) = q := by
      have e2 : (rowCoupling K s q).map (fun p => R.occupation p.2.1) =
          R.occupationPosterior N ∘ₘ ((rowCoupling K s q).map fun p => samplePrefix N p.2.1) := by
        have e3 := congrArg (Measure.map Prod.snd) h5.map_eq
        rw [Measure.map_map measurable_snd (hX.prodMk hO)] at e3
        exact e3.trans (Measure.snd_compProd _ _)
      have e4 : (rowCoupling K s q).map (fun p => R.occupation p.2.1) = rowStickLaw K s hs q := by
        rw [← map_directing hs q]
        refine Measure.map_congr ?_
        filter_upwards [ae_directing_eq (K := K) hs q R Fin.elim0] with p hp
        rw [hp, joinedPath_elim0]
      have e5 : R.opinion N = evaluation E ∘ₖ R.occupationPosterior N := by
        ext z : 1
        rw [Kernel.comp_apply, R.occupationPosterior_barycenter hs N z]
      rw [e5, ← Measure.comp_assoc, ← e2, e4, evaluation_comp_rowStickLaw K hs q hq]
    have e6 : Integrable Φ (R.opinion N ∘ₘ
        ((rowCoupling K s q).map fun p => samplePrefix N p.2.1)) := by
      rw [e1]
      exact hi.integrable (by norm_num)
    exact ae_of_ae_map hX.aemeasurable (Measure.ae_integrable_of_integrable_comp e6)
  refine h2.symm.trans ((condExp_congr_ae h4).trans (h7.trans ?_))
  filter_upwards [h8, h9] with p e1 e2
  rw [e1]
  have e3 : Integrable Φ (evaluation E ∘ₘ R.occupationPosterior N (samplePrefix N p.2.1)) := by
    rwa [R.occupationPosterior_barycenter hs N]
  have e4 := setIntegral_feature_mean e3 Set.univ
  rw [Measure.restrict_univ, R.occupationPosterior_barycenter hs N] at e4
  exact e4

end Rule

end CovarianceLoss.FixedKernel
