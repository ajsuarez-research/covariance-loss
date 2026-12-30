import CovarianceLoss.PrintedSteps.MidpointRisk










namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal

universe u

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

section Pooled

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  {Φ : E → H} {n k : ℕ} (x : Fin n → E)
  [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
 
theorem integral_featureVariance_le (ha : 0 < a) (hi : MemLp Φ 2 (R.opinion n x)) :
    ∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x) ≤
      featureVariance (R.opinion n x) Φ := by
  obtain ⟨h1, -, -, h2⟩ := mixture_featureVariance (opinion_comp_historyLaw R (k := k) x ha) hi
  rw [h2, featureVariance_eq h1]
  exact sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in


theorem midpoint_cost {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {C V U : Ω → H} (hm : m ≤ m₀) (hV : MemLp V 2 μ) (hU : U =ᵐ[μ] μ[V | m]) (hC : MemLp C 2 μ)
    (hCm : AEStronglyMeasurable[m] C μ) :
    ∫ ω, ‖(1 / 2 : ℝ) • (C ω + V ω) - U ω‖ ^ 2 ∂μ = 1 / 4 * ∫ ω, ‖V ω - C ω‖ ^ 2 ∂μ := by
  have hU2 : MemLp U 2 μ := (hV.condExp (m := m) (by norm_num)).ae_eq hU.symm
  have h5 := squared_error hm hV hU hC hCm
  have h6 (ω : Ω) : ‖(1 / 2 : ℝ) • (C ω + V ω) - U ω‖ ^ 2 =
      1 / 2 * ‖U ω - C ω‖ ^ 2 +
        (1 / 2 * ‖V ω - U ω‖ ^ 2 + -(1 / 4) * ‖V ω - C ω‖ ^ 2) := by
    have h7 := norm_sq_sub_add_norm_sq_sub (C ω) (U ω) (V ω)
    rw [norm_sub_rev (U ω) (V ω)] at h7
    rw [norm_sub_rev]
    linarith
  have i1 : Integrable (fun ω => 1 / 2 * ‖U ω - C ω‖ ^ 2) μ :=
    (hU2.sub hC).norm.integrable_sq.const_mul _
  have i2 : Integrable (fun ω => 1 / 2 * ‖V ω - U ω‖ ^ 2) μ :=
    (hV.sub hU2).norm.integrable_sq.const_mul _
  have i3 : Integrable (fun ω => -(1 / 4) * ‖V ω - C ω‖ ^ 2) μ :=
    (hV.sub hC).norm.integrable_sq.const_mul _
  have i4 : Integrable (fun ω => 1 / 2 * ‖V ω - U ω‖ ^ 2 + -(1 / 4) * ‖V ω - C ω‖ ^ 2) μ :=
    i2.add i3
  simp only [h6]
  rw [integral_add i1 i4, integral_add i2 i3, integral_const_mul, integral_const_mul,
    integral_const_mul, h5]
  ring

 
theorem latentKernel_eq_stickLaw (ha : 0 < a) (z : History (Fin n → E) E k) :
    R.latentKernel ha n k z =
      stickLaw (a + (n + k : ℕ)) (by positivity) (R.opinion (n + k) (Fin.append z.1 z.2)) := by
  have h {s s' : ℝ} (h : s = s') (hs : 0 < s) (hs' : 0 < s') (q : Measure E)
      [IsProbabilityMeasure q] : stickLaw s hs q = stickLaw s' hs' q := by
    subst h
    rfl
  exact h (by push_cast; ring) (by positivity) (by positivity)
    (R.opinion (n + k) (Fin.append z.1 z.2))

omit [CompleteSpace H] in
 
theorem pooled_midpointLaw_eq (ha : 0 < a) (hΦ : StronglyMeasurable Φ) :
    midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x =
      (R.jointLaw ha n x).map fun ω => (1 / 2 : ℝ) •
        (∫ y, Φ y ∂(R.future n k (history k ω)) + ∫ y, Φ y ∂(latentMeasure n k ω)) := by
  have he : (R.jointLaw ha n x).map (history k) =
      (continuation (R.future n) x).map (withStart x k) :=
    history_marginal (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
  have hd := (path_induction (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k).1.map_eq
  let G : History (Fin n → E) E k × ProbabilityMeasure E → H := fun w =>
    (1 / 2 : ℝ) • (∫ y, Φ y ∂(R.future n k w.1) + ∫ y, Φ y ∂(w.2 : Measure E))
  have hG : Measurable G :=
    (((hΦ.integral_kernel (κ := R.future n k)).measurable.comp measurable_fst).add
      ((hΦ.integral_kernel (κ := evaluation E)).measurable.comp measurable_snd)).const_smul _
  have h1 : (R.jointLaw ha n x).map (fun ω => (1 / 2 : ℝ) •
      (∫ y, Φ y ∂(R.future n k (history k ω)) + ∫ y, Φ y ∂(latentMeasure n k ω))) =
      (((continuation (R.future n) x).map (withStart x k)) ⊗ₘ R.latentKernel ha n k).map G := by
    rw [← he]
    refine Eq.trans ?_ (congrArg (Measure.map G) hd)
    rw [Measure.map_map hG ((measurable_history k).prodMk (measurable_latent k))]
    rfl
  rw [h1]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), historyLaw,
    lintegral_map (Kernel.measurable_coe _ hs) (measurable_joinedHistory x k),
    Measure.map_apply hG hs, Measure.compProd_apply (hG hs),
    lintegral_map (Kernel.measurable_kernel_prodMk_left (hG hs)) (measurable_withStart x k)]
  refine lintegral_congr fun y => ?_
  have hf : Measurable fun p : ProbabilityMeasure E =>
      (1 / 2 : ℝ) • (∫ y, Φ y ∂(R.opinion (n + k) (joinedHistory x k y)) +
        ∫ y, Φ y ∂(p : Measure E)) :=
    (measurable_const.add (hΦ.integral_kernel (κ := evaluation E)).measurable).const_smul _
  rw [midpointKernel_apply R ha (n + k) hΦ, midpointLaw, Measure.map_apply hf hs,
    latentKernel_eq_stickLaw]
  rfl

 
theorem integral_latent_sub_forecast_sq (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    MemLp (fun ω => ∫ y, Φ y ∂(R.future n k (history k ω))) 2 (R.jointLaw ha n x) ∧
    ∫ ω, ‖∫ y, Φ y ∂(latentMeasure n k ω) - ∫ y, Φ y ∂(R.future n k (history k ω))‖ ^ 2
        ∂(R.jointLaw ha n x) =
      (∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (a + (n + k : ℕ) + 1) := by
  set μ := R.jointLaw ha n x with hμ
  set P := (continuation (R.future n) x).map (withStart x k) with hP
  have he : μ.map (history k) = P :=
    history_marginal (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
  have hd := (path_induction (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k).1.map_eq
  have hmix := mixture_featureVariance (R.continuation_forecast_mixture ha n x k) hi
  have hY := (R.jointLaw_completion_moments ha n x hi k).1
  have hC : MemLp (fun ω => ∫ y, Φ y ∂(R.future n k (history k ω))) 2 μ := by
    have h := hmix.1
    rw [← hP, ← he] at h
    exact h.comp_of_map (measurable_history k).aemeasurable
  refine ⟨hC, ?_⟩
  let g : History (Fin n → E) E k × ProbabilityMeasure E → ℝ := fun w =>
    ‖∫ y, Φ y ∂(w.2 : Measure E) - ∫ y, Φ y ∂(R.future n k w.1)‖ ^ 2
  have hg : Measurable g :=
    (((hΦ.integral_kernel (κ := evaluation E)).measurable.comp measurable_snd).sub
      ((hΦ.integral_kernel (κ := R.future n k)).measurable.comp measurable_fst)).norm.pow_const 2
  have hpair : Measurable fun ω : CoupledPath (Fin n → E) E => (history k ω, latent k ω) :=
    (measurable_history k).prodMk (measurable_latent k)
  have hlaw : μ.map (fun ω => (history k ω, latent k ω)) = P ⊗ₘ R.latentKernel ha n k :=
    hd.trans (congrArg (· ⊗ₘ R.latentKernel ha n k) he)
  have hint : Integrable g (P ⊗ₘ R.latentKernel ha n k) := by
    rw [← hlaw]
    exact (integrable_map_measure hg.aestronglyMeasurable hpair.aemeasurable).2
      (hY.sub hC).norm.integrable_sq
  have h1 : ∫ ω, ‖∫ y, Φ y ∂(latentMeasure n k ω) -
      ∫ y, Φ y ∂(R.future n k (history k ω))‖ ^ 2 ∂μ = ∫ w, g w ∂(P ⊗ₘ R.latentKernel ha n k) := by
    rw [← hlaw, integral_map hpair.aemeasurable hg.aestronglyMeasurable]
    rfl
  have h2 : ∀ᵐ z ∂P, ∫ p, g (z, p) ∂(R.latentKernel ha n k z) =
      featureVariance (R.future n k z) Φ / (a + n + k + 1) := by
    filter_upwards [R.continuation_forecast_memLp ha n x k hΦ hi] with z hz
    have hs : 0 < a + n + k := by positivity
    have h := variance_of_beta hs (stickLaw_beta hs (R.future n k z)) hΦ hz
    simp only [evaluation_apply] at h
    exact h
  have h3 : ∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x) =
      ∫ z, featureVariance (R.future n k z) Φ ∂P := by
    have h4 := (mixture_featureVariance (opinion_comp_historyLaw R (k := k) x ha) hi).2.1
    rw [hP, integral_map (measurable_withStart x k).aemeasurable hmix.2.1.aestronglyMeasurable]
    rw [historyLaw] at h4 ⊢
    rw [integral_map (measurable_joinedHistory x k).aemeasurable h4.aestronglyMeasurable]
    rfl
  rw [h1, Measure.integral_compProd hint, integral_congr_ae h2, integral_div, h3]
  push_cast
  ring

 
theorem quadraticTransportSq_pooled_midpoint_le (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    quadraticTransportSq (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x)
        ((continuation (R.future n) x).map (R.terminalFeature Φ n x)) ≤
      ENNReal.ofReal ((∫ z, featureVariance (R.opinion (n + k) z) Φ ∂(historyLaw R n k x)) /
        (4 * (a + (n + k : ℕ) + 1))) := by
  obtain ⟨hC, hc⟩ := integral_latent_sub_forecast_sq R (k := k) x ha hΦ hi
  have hY := (R.jointLaw_completion_moments ha n x hi k).1
  have hp := R.terminal_projection_latent ha n x hΦ hi k
  have hm := iSup_le (observed (Fin n → E) E (ProbabilityMeasure E)).le
  have hΘ := (hY.condExp (m := ⨆ j, observed (Fin n → E) E (ProbabilityMeasure E) j)
    (by norm_num)).ae_eq hp.symm
  have hT : (continuation (R.future n) x).map (R.terminalFeature Φ n x) =
      (R.jointLaw ha n x).map ((R.jointLaw ha n x)[fun ω => ∫ y, Φ y ∂(latentMeasure n 0 ω) |
        ⨆ j, observed (Fin n → E) E (ProbabilityMeasure E) j]) := by
    have h := R.terminalFeature_map ha n x hΦ hi (F := id) measurable_id
    simp only [Function.id_comp] at h
    exact h
  have hCm : AEStronglyMeasurable[⨆ j, observed (Fin n → E) E (ProbabilityMeasure E) j]
      (fun ω => ∫ y, Φ y ∂(R.future n k (history k ω))) (R.jointLaw ha n x) := by
    have h1 : Measurable[observed (Fin n → E) E (ProbabilityMeasure E) k]
        (history k : CoupledPath (Fin n → E) E → _) := Measurable.of_comap_le le_rfl
    have h2 : Measurable[⨆ j, observed (Fin n → E) E (ProbabilityMeasure E) j]
        (history k : CoupledPath (Fin n → E) E → _) :=
      h1.mono (le_iSup (fun j => observed (Fin n → E) E (ProbabilityMeasure E) j) k) le_rfl
    exact ((hΦ.integral_kernel (κ := R.future n k)).comp_measurable h2).aestronglyMeasurable
  have hW := (hC.add hY).const_smul (1 / 2 : ℝ)
  rw [pooled_midpointLaw_eq R x ha hΦ, hT]
  refine (quadraticTransportSq_upper hW hΘ).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (midpoint_cost hm hY hp hC hCm).le.trans (le_of_eq ?_)
  rw [hc]
  have hq : (0 : ℝ) < a + (n + k : ℕ) + 1 := by positivity
  field_simp

 
theorem quadraticTransportSq_pooled_midpoint_le_start (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) :
    quadraticTransportSq (midpointKernel R ha (n + k) Φ ∘ₘ historyLaw R n k x)
        ((continuation (R.future n) x).map (R.terminalFeature Φ n x)) ≤
      ENNReal.ofReal (featureVariance (R.opinion n x) Φ / (4 * (a + (n + k : ℕ) + 1))) :=
  (quadraticTransportSq_pooled_midpoint_le R x ha hΦ hi).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (integral_featureVariance_le R x ha hi)
      (by positivity)))

end Pooled

end CovarianceLoss.PrintedSteps
