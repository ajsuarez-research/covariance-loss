import CovarianceLoss.GaussianInterval.LoCoupling
import CovarianceLoss.StickProjection
import CovarianceLoss.TraceClass.OneStep

















namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open CovarianceLoss.JointPath
open Operator
open scoped Topology ENNReal

section Total

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Φ : E → H} {κ : Kernel Ω E} [IsMarkovKernel κ]



theorem integral_covariance_comp (hi : MemLp Φ 2 (κ ∘ₘ μ)) :
    ∫ ω, covariance (κ ω) Φ ∂μ =
      covariance (κ ∘ₘ μ) Φ - covariance μ fun ω => ∫ y, Φ y ∂κ ω := by
  have h1 : Integrable (fun ω => ∫ y, tensor (Φ y) (Φ y) ∂κ ω) μ :=
    integrable_feature_mean (integrable_tensor hi hi)
  have h2 := memLp_feature_mean hi
  have h3 : ∫ ω, ∫ y, tensor (Φ y) (Φ y) ∂κ ω ∂μ = ∫ y, tensor (Φ y) (Φ y) ∂(κ ∘ₘ μ) := by
    have h4 := setIntegral_feature_mean (integrable_tensor hi hi) Set.univ
    rwa [Measure.restrict_univ] at h4
  have h4 : ∫ ω, ∫ y, Φ y ∂κ ω ∂μ = ∫ y, Φ y ∂(κ ∘ₘ μ) := by
    have h5 := setIntegral_feature_mean (hi.integrable one_le_two) Set.univ
    rwa [Measure.restrict_univ] at h5
  simp only [covariance]
  rw [integral_sub h1 (integrable_tensor h2 h2), h3, h4]
  abel

variable {q : Measure E} [IsProbabilityMeasure q] {s : ℝ}
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

 
theorem covariance_beta (hs : 0 < s) (h : BetaMarginals μ κ q s) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 q) :
    covariance μ (fun ω => ∫ y, Φ y ∂κ ω) = (s + 1)⁻¹ • covariance q Φ := by
  have he := mixture_of_rectangles hs (rectangles_of_beta hs h)
  have hiM : MemLp Φ 2 (κ ∘ₘ μ) := by rwa [he]
  refine toCLM_injective ?_
  rw [coe_covariance (memLp_feature_mean hiM), featureCovariance_beta hs h hΦ hi, map_smul,
    coe_covariance hi]



theorem integral_tensor_beta_sub (hs : 0 < s) (h : BetaMarginals μ κ q s)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    ∫ ω, tensor (∫ y, Φ y ∂κ ω - ∫ y, Φ y ∂q) (∫ y, Φ y ∂κ ω - ∫ y, Φ y ∂q) ∂μ =
      (s + 1)⁻¹ • covariance q Φ := by
  have he := mixture_of_rectangles hs (rectangles_of_beta hs h)
  have hiM : MemLp Φ 2 (κ ∘ₘ μ) := by rwa [he]
  have h1 := setIntegral_feature_mean (hiM.integrable one_le_two) Set.univ
  rw [Measure.restrict_univ, he] at h1
  rw [← covariance_beta hs h hΦ hi, covariance_eq_integral (memLp_feature_mean hiM), h1]



theorem integral_covariance_beta (hs : 0 < s) (h : BetaMarginals μ κ q s)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    ∫ ω, covariance (κ ω) Φ ∂μ = (s / (s + 1)) • covariance q Φ := by
  have he := mixture_of_rectangles hs (rectangles_of_beta hs h)
  have h1 : s / (s + 1) = 1 - (s + 1)⁻¹ := by
    field_simp
    ring
  rw [integral_covariance_comp (by rwa [he]), he, covariance_beta hs h hΦ hi, h1, sub_smul,
    one_smul]

end Total

section OneStep

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  (q : Kernel X E) [IsMarkovKernel q] (K : Kernel (X × E) E) [IsMarkovKernel K]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {s : ℝ}
  (x : X) (hK : K.sectR x ∘ₘ q x = q x) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (q x))

 
noncomputable def readLaw (E : Type*) [MeasurableSpace E] : Kernel (E × ProbabilityMeasure E) E :=
  (evaluation E).comap Prod.snd measurable_snd

instance : IsMarkovKernel (readLaw E) := by
  unfold readLaw
  infer_instance

omit [IsMarkovKernel q] in
theorem resample_apply :
    resample q K x = ((q ⊗ₖ stickKernel 1 zero_lt_one K) x) ⊗ₘ readLaw E := by
  rw [resample, Kernel.compProd_apply_eq_compProd_sectR]
  rfl

include hK

theorem resample_map_snd : (resample q K x).map Prod.snd = q x := by
  have h1 := congrArg (fun κ : Kernel X E => κ x) (resample_snd q K)
  simp only [Kernel.snd_apply] at h1
  rw [h1, Kernel.compProd_apply_eq_compProd_sectR]
  exact (Measure.snd_compProd _ _).trans hK

theorem readLaw_comp : readLaw E ∘ₘ (q ⊗ₖ stickKernel 1 zero_lt_one K) x = q x := by
  have h1 := resample_map_snd q K x hK
  rw [resample_apply] at h1
  rw [← h1]
  exact (Measure.snd_compProd _ _).symm

include hi

omit [InnerProductSpace ℝ H] [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] in
theorem memLp_resample_snd :
    MemLp (fun t : (E × ProbabilityMeasure E) × E => Φ t.2) 2 (resample q K x) :=
  hi.comp_measurePreserving ⟨measurable_snd, resample_map_snd q K x hK⟩

omit [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace H] in
theorem memLp_resample_mean :
    MemLp (fun t : (E × ProbabilityMeasure E) × E => ∫ z, Φ z ∂(t.1.2 : Measure E)) 2
      (resample q K x) := by
  have h1 : MemLp Φ 2 (readLaw E ∘ₘ (q ⊗ₖ stickKernel 1 zero_lt_one K) x) := by
    rwa [readLaw_comp q K x hK]
  have h2 : (resample q K x).map Prod.fst = (q ⊗ₖ stickKernel 1 zero_lt_one K) x := by
    rw [resample_apply]
    exact Measure.fst_compProd _ _
  exact (memLp_feature_mean h1).comp_measurePreserving ⟨measurable_fst, h2⟩

include hΦ

 
theorem integral_tensor_resample :
    ∫ t, tensor (Φ t.2 - ∫ z, Φ z ∂(t.1.2 : Measure E)) (Φ t.2 - ∫ z, Φ z ∂(t.1.2 : Measure E))
      ∂resample q K x = (2 : ℝ)⁻¹ • deficit (q x) (K.sectR x) Φ := by
  have h1 := (memLp_resample_snd q K x hK hi).sub (memLp_resample_mean q K x hK hi)
  have h2 : Integrable (fun t : (E × ProbabilityMeasure E) × E =>
      tensor (Φ t.2 - ∫ z, Φ z ∂(t.1.2 : Measure E)) (Φ t.2 - ∫ z, Φ z ∂(t.1.2 : Measure E)))
      (resample q K x) := integrable_tensor h1 h1
  have h3 : MemLp Φ 2 (readLaw E ∘ₘ (q ⊗ₖ stickKernel 1 zero_lt_one K) x) := by
    rwa [readLaw_comp q K x hK]
  have h4 : MemLp Φ 2 (K.sectR x ∘ₘ q x) := by rwa [hK]
  rw [resample_apply] at h2 ⊢
  rw [Measure.integral_compProd h2]
  have h5 : ∀ᵐ u ∂(q ⊗ₖ stickKernel 1 zero_lt_one K) x,
      ∫ y, tensor (Φ y - ∫ z, Φ z ∂(u.2 : Measure E)) (Φ y - ∫ z, Φ z ∂(u.2 : Measure E))
        ∂readLaw E u = covariance (readLaw E u) Φ := by
    filter_upwards [ae_memLp hΦ h3] with u hu
    exact (covariance_eq_integral hu).symm
  refine (integral_congr_ae h5).trans ?_
  rw [ProbabilityTheory.integral_compProd (integrable_covariance hΦ h3)]
  have h6 : ∀ᵐ y ∂q x, ∫ r, covariance (readLaw E (y, r)) Φ
      ∂stickKernel 1 zero_lt_one K (x, y) = (2 : ℝ)⁻¹ • covariance (K.sectR x y) Φ := by
    filter_upwards [ae_memLp hΦ h4] with y hy
    have h7 := integral_covariance_beta one_pos (stickLaw_beta zero_lt_one (K (x, y))) hΦ hy
    have h8 : (1 : ℝ) / (1 + 1) = 2⁻¹ := by norm_num
    rw [h8] at h7
    exact h7
  refine (integral_congr_ae h6).trans ?_
  rw [integral_smul, deficit]



theorem integral_tensor_oneStep (hs : 0 < s) :
    ∫ t, tensor (∫ z, Φ z ∂(t.1 : Measure E) - ∫ z, Φ z ∂(t.2.2 : Measure E))
        (∫ z, Φ z ∂(t.1 : Measure E) - ∫ z, Φ z ∂(t.2.2 : Measure E)) ∂oneStep q K s hs x =
      ((s + 1) * (s + 2))⁻¹ • deficit (q x) (K.sectR x) Φ := by
  have hmean : StronglyMeasurable fun p : ProbabilityMeasure E => ∫ z, Φ z ∂(p : Measure E) :=
    hΦ.integral_kernel (κ := evaluation E)
  have h1 : StronglyMeasurable fun t : Triple E =>
      ∫ z, Φ z ∂(t.1 : Measure E) - ∫ z, Φ z ∂(t.2.2 : Measure E) :=
    (hmean.comp_measurable measurable_fst).sub (hmean.comp_measurable measurable_snd.snd)
  let G : (E × ProbabilityMeasure E) × E → Operator H := fun t =>
    tensor (Φ t.2 - ∫ z, Φ z ∂(t.1.2 : Measure E)) (Φ t.2 - ∫ z, Φ z ∂(t.1.2 : Measure E))
  have hq : evaluation E ∘ₘ stickKernel s hs q x = q x :=
    mixture_of_rectangles hs (rectangles_of_beta hs (stickLaw_beta hs (q x)))
  have h3 : MemLp Φ 2 (readLaw E ∘ₘ (q ⊗ₖ stickKernel 1 zero_lt_one K) x) := by
    rwa [readLaw_comp q K x hK]
  have h4 : (resample q K x).map Prod.fst = (q ⊗ₖ stickKernel 1 zero_lt_one K) x := by
    rw [resample_apply]
    exact Measure.fst_compProd _ _
  have ha : ∀ᵐ w ∂betaKernel X s hs x, 0 < w ∧ w < 1 := beta_open_interval s 1
  have hb : ∀ᵐ m : ProbabilityMeasure E ∂stickKernel s hs q x, Integrable Φ (m : Measure E) := by
    filter_upwards [ae_memLp (κ := evaluation E) (μ := stickKernel s hs q x) hΦ (by rwa [hq])]
      with m hm
    exact hm.integrable one_le_two
  have hc : ∀ᵐ t ∂resample q K x, Integrable Φ (t.1.2 : Measure E) := by
    have h5 : ∀ᵐ u ∂(resample q K x).map Prod.fst, Integrable Φ (readLaw E u) := by
      rw [h4]
      filter_upwards [ae_memLp hΦ h3] with u hu
      exact hu.integrable one_le_two
    exact ae_of_ae_map measurable_fst.aemeasurable h5
  rw [oneStep, Kernel.map_apply _ measurable_drawTriple,
    integral_map measurable_drawTriple.aemeasurable
      (continuous_tensor_self.comp_stronglyMeasurable h1).aestronglyMeasurable]
  have h6 : ∀ᵐ t ∂draws q K s hs x,
      tensor (∫ z, Φ z ∂((drawTriple t).1 : Measure E) -
          ∫ z, Φ z ∂((drawTriple t).2.2 : Measure E))
        (∫ z, Φ z ∂((drawTriple t).1 : Measure E) -
          ∫ z, Φ z ∂((drawTriple t).2.2 : Measure E)) =
      (fun p : ℝ × (E × ProbabilityMeasure E) × E => (1 - p.1) ^ 2 • G p.2) t.1 := by
    rw [draws, Kernel.prod_apply, Kernel.prod_apply]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae ha), Measure.quasiMeasurePreserving_snd.ae hb,
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hc)]
      with t h7 h8 h9
    have h10 : ∫ z, Φ z ∂((drawTriple t).1 : Measure E) =
        t.1.1 • ∫ z, Φ z ∂(t.2 : Measure E) + (1 - t.1.1) • Φ t.1.2.2 := by
      have h11 := integral_combine h7 h8 (r := atom t.1.2.2)
        (integrable_dirac' hΦ eNorm_lt_top)
      have h12 : ∫ y, Φ y ∂(atom t.1.2.2 : Measure E) = Φ t.1.2.2 := integral_dirac' _ _ hΦ
      rw [h12] at h11
      exact h11
    have h13 : ∫ z, Φ z ∂((drawTriple t).2.2 : Measure E) =
        t.1.1 • ∫ z, Φ z ∂(t.2 : Measure E) + (1 - t.1.1) • ∫ z, Φ z ∂(t.1.2.1.2 : Measure E) :=
      integral_combine h7 h8 h9
    have h14 : t.1.1 • ∫ z, Φ z ∂(t.2 : Measure E) + (1 - t.1.1) • Φ t.1.2.2 -
        (t.1.1 • ∫ z, Φ z ∂(t.2 : Measure E) + (1 - t.1.1) • ∫ z, Φ z ∂(t.1.2.1.2 : Measure E)) =
        (1 - t.1.1) • (Φ t.1.2.2 - ∫ z, Φ z ∂(t.1.2.1.2 : Measure E)) := by module
    rw [h10, h13, h14, map_smul, map_smul, smul_apply, smul_smul, ← sq]
  refine (integral_congr_ae h6).trans ?_
  have h15 : ∫ w : ℝ, (1 - w) ^ 2 ∂betaKernel X s hs x = 2 / ((s + 1) * (s + 2)) :=
    beta_residual_weight hs
  rw [draws, Kernel.prod_apply, Kernel.prod_apply]
  refine (integral_fun_fst (μ := (betaKernel X s hs x).prod (resample q K x))
    (ν := stickKernel s hs q x)
    fun p : ℝ × (E × ProbabilityMeasure E) × E => (1 - p.1) ^ 2 • G p.2).trans ?_
  rw [probReal_univ, one_smul, integral_prod_smul (fun w : ℝ => (1 - w) ^ 2) G, h15,
    integral_tensor_resample q K x hK hΦ hi, smul_smul]
  congr 1
  field_simp

end OneStep

end CovarianceLoss.TraceClass
