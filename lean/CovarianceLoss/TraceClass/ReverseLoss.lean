import CovarianceLoss.ReverseCost
import CovarianceLoss.TraceClass.ExactLoss
import CovarianceLoss.TraceClass.LatentTail
import CovarianceLoss.TraceClass.ReverseStep


























namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Dirichlet CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval
open Operator
open scoped Topology ENNReal RealInnerProductSpace

section ReverseSum

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : ℕ → Ω → H} {Θ : Ω → H} {G : ℕ → MeasurableSpace Ω}
  (hG : ∀ k, G k ≤ m₀) (hdec : Antitone G) (hX : MemLp (X 0) 2 μ)
  (hrev : ∀ k, X (k + 1) =ᵐ[μ] μ[X k | G (k + 1)])

include hG hdec hX hrev

 
theorem integral_tensor_reverse_cross {i j : ℕ} (hij : i ≠ j) :
    ∫ ω, tensor (X i ω - X (i + 1) ω) (X j ω - X (j + 1) ω) ∂μ = 0 := by
  have hx := reverse_memLp hX hrev
  have h1 : Integrable (fun ω => tensor (X i ω - X (i + 1) ω) (X j ω - X (j + 1) ω)) μ :=
    integrable_tensor ((hx i).sub (hx (i + 1))) ((hx j).sub (hx (j + 1)))
  refine toCLM_injective (ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_)
  rw [inner_integral h1, map_zero, zero_apply, inner_zero_left]
  simp only [tensor_apply, real_inner_smul_left]
  rcases lt_or_gt_of_ne hij with h | h
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
      (reverse_cross hG hdec hX hrev h v u)
    beta_reduce
    rw [mul_comm, real_inner_comm v, real_inner_comm u]
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
      (reverse_cross hG hdec hX hrev h u v)
    beta_reduce
    rw [real_inner_comm v, real_inner_comm u]

 
theorem integral_tensor_reverse_partial (N : ℕ) :
    ∫ ω, tensor (X 0 ω - X N ω) (X 0 ω - X N ω) ∂μ =
      ∑ k ∈ Finset.range N,
        ∫ ω, tensor (X k ω - X (k + 1) ω) (X k ω - X (k + 1) ω) ∂μ := by
  have hx := reverse_memLp hX hrev
  have h1 : ∀ i j, Integrable (fun ω => tensor (X i ω - X (i + 1) ω) (X j ω - X (j + 1) ω)) μ :=
    fun i j => integrable_tensor ((hx i).sub (hx (i + 1))) ((hx j).sub (hx (j + 1)))
  have h2 : ∀ ω, tensor (X 0 ω - X N ω) (X 0 ω - X N ω) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        tensor (X i ω - X (i + 1) ω) (X j ω - X (j + 1) ω) := fun ω => by
    rw [← Finset.sum_range_sub' (fun k => X k ω) N, map_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [map_sum, sum_apply]
  simp only [h2]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => h1 i j]
  exact Finset.sum_eq_single_of_mem i hi fun j _ hj =>
    integral_tensor_reverse_cross hG hdec hX hrev hj.symm




theorem hasSum_integral_tensor_reverse (hΘ : MemLp Θ 2 μ)
    (hmeas : ∀ k, AEStronglyMeasurable[G (k + 1)] Θ μ)
    (hlim : Tendsto (fun k => ∫ ω, ‖X k ω - Θ ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    HasSum (fun k => ∫ ω, tensor (X k ω - X (k + 1) ω) (X k ω - X (k + 1) ω) ∂μ)
      (∫ ω, tensor (X 0 ω - Θ ω) (X 0 ω - Θ ω) ∂μ) := by
  have hx := reverse_memLp hX hrev
  have h1 : Summable fun k =>
      ‖∫ ω, tensor (X k ω - X (k + 1) ω) (X k ω - X (k + 1) ω) ∂μ‖ := by
    refine (reverse_squared_error_sum hG hX hrev hΘ hmeas hlim).summable.of_nonneg_of_le
      (fun k => norm_nonneg _) fun k => ?_
    refine (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun ω => ?_))
    beta_reduce
    rw [norm_tensor, sq]
  rw [h1.of_norm.hasSum_iff_tendsto_nat]
  have h2 : Tendsto (fun N => ∫ ω, tensor (X 0 ω - X N ω) (X 0 ω - X N ω) ∂μ) atTop
      (𝓝 (∫ ω, tensor (X 0 ω - Θ ω) (X 0 ω - Θ ω) ∂μ)) := by
    refine tendsto_integral_tensor (X := fun N ω => X 0 ω - X N ω) (Y := fun ω => X 0 ω - Θ ω)
      (fun N => (hx 0).sub (hx N)) ((hx 0).sub hΘ) ?_
    refine hlim.congr fun N => integral_congr_ae (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
  exact h2.congr fun N => integral_tensor_reverse_partial hG hdec hX hrev N

end ReverseSum

 
theorem integral_tensor_eq_add_of_condExp {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {U V : Ω → H} (hm : m ≤ m₀) (hV : MemLp V 2 μ) (hU : U =ᵐ[μ] μ[V | m]) :
    (∫ ω, tensor (V ω) (V ω) ∂μ) =
      (∫ ω, tensor (U ω) (U ω) ∂μ) +
        (∫ ω, tensor (V ω - U ω) (V ω - U ω) ∂μ) := by
  have hU2 : MemLp U 2 μ := (hV.condExp (by norm_num)).ae_eq hU.symm
  have hD : MemLp (fun ω => V ω - U ω) 2 μ := hV.sub hU2
  have hUm : AEStronglyMeasurable[m] U μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.congr hU.symm
  have h1 : ∀ u v : H, ∫ ω, ⟪v, U ω⟫ * ⟪u, V ω - U ω⟫ ∂μ = 0 := fun u v => by
    have h2 : MemLp (fun ω => ⟪v, U ω⟫ • u) 2 μ :=
      (hU2.const_inner (𝕜 := ℝ) v).smul (memLp_const (p := ⊤) u)
    have h3 := residual_orthogonal hm hV hU h2
      ((aestronglyMeasurable_const.inner hUm).smul_const u)
    simpa only [real_inner_smul_left] using h3
  have h2 : ∫ ω, tensor (V ω - U ω) (U ω) ∂μ = 0 := by
    refine toCLM_injective (ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_)
    rw [inner_integral (integrable_tensor hD hU2), map_zero, zero_apply, inner_zero_left]
    simp only [tensor_apply, real_inner_smul_left]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) (h1 v u)
    beta_reduce
    rw [real_inner_comm u, real_inner_comm v]
  have h3 : ∫ ω, tensor (U ω) (V ω - U ω) ∂μ = 0 := by
    refine toCLM_injective (ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_)
    rw [inner_integral (integrable_tensor hU2 hD), map_zero, zero_apply, inner_zero_left]
    simp only [tensor_apply, real_inner_smul_left]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) (h1 u v)
    beta_reduce
    rw [mul_comm, real_inner_comm u, real_inner_comm v]
  have h4 : ∀ ω, tensor (V ω) (V ω) = tensor (U ω) (U ω) + tensor (V ω - U ω) (V ω - U ω) +
      tensor (V ω - U ω) (U ω) + tensor (U ω) (V ω - U ω) := fun ω => by
    simp only [map_sub, sub_apply]
    abel
  have i1 : Integrable (fun ω => tensor (U ω) (U ω)) μ := integrable_tensor hU2 hU2
  have i2 : Integrable (fun ω => tensor (V ω - U ω) (V ω - U ω)) μ := integrable_tensor hD hD
  have i3 : Integrable (fun ω => tensor (V ω - U ω) (U ω)) μ := integrable_tensor hD hU2
  have i4 : Integrable (fun ω => tensor (U ω) (V ω - U ω)) μ := integrable_tensor hU2 hD
  have i5 : Integrable (fun ω => tensor (U ω) (U ω) + tensor (V ω - U ω) (V ω - U ω)) μ :=
    i1.add i2
  have i6 : Integrable (fun ω => tensor (U ω) (U ω) + tensor (V ω - U ω) (V ω - U ω) +
      tensor (V ω - U ω) (U ω)) μ := i5.add i3
  simp only [h4]
  rw [integral_add i6 i4, integral_add i5 i3, integral_add i1 i2, h2, h3, add_zero, add_zero]



theorem covariance_eq_add_of_condExp {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {U V : Ω → H} (hm : m ≤ m₀) (hV : MemLp V 2 μ) (hU : U =ᵐ[μ] μ[V | m]) :
    covariance μ V = covariance μ U + covariance μ fun ω => V ω - U ω := by
  have hU2 : MemLp U 2 μ := (hV.condExp (by norm_num)).ae_eq hU.symm
  have h5 : ∫ ω, V ω ∂μ = ∫ ω, U ω ∂μ := by
    rw [integral_congr_ae hU, integral_condExp hm]
  have h6 : ∫ ω, (V ω - U ω) ∂μ = 0 := by
    rw [integral_sub (hV.integrable one_le_two) (hU2.integrable one_le_two), h5, sub_self]
  simp only [covariance]
  rw [integral_tensor_eq_add_of_condExp hm hV hU, h5, h6, map_zero]
  simp only [sub_zero]
  abel

 
theorem condExp_of_hasCondDistrib {Ω S T F : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → S}
    {Y : Ω → T} {κ : Kernel S T} [IsFiniteKernel κ] (hX : Measurable X) (hY : AEMeasurable Y P)
    (h : HasCondDistrib Y X κ P) {f : S × T → F} (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω => f (X ω, Y ω)) P) :
    P[fun ω => f (X ω, Y ω) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω => ∫ y, f (X ω, y) ∂κ (X ω) := by
  refine (condExp_prod_ae_eq_integral_condDistrib hX hY hf hi).trans ?_
  filter_upwards [ae_of_ae_map hX.aemeasurable
    ((hasCondDistrib_iff_condDistrib_ae_eq hX.aemeasurable hY).mp h)] with ω hω
  rw [hω]

section Latent

universe u v

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

 
noncomputable def latentMeasure (E : Type u) [MeasurableSpace E] (n k : ℕ) :
    Kernel (CoupledPath (Fin n → E) E) E :=
  (evaluation E).comap (latent k) (measurable_latent k)

variable {E : Type u} [MeasurableSpace E] (n : ℕ)

instance (k : ℕ) : IsMarkovKernel (latentMeasure E n k) := by
  unfold latentMeasure
  infer_instance

 
theorem latentMeasure_zero : latentMeasure E n 0 = initialMeasure (Fin n → E) E := rfl

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
noncomputable def latentMean (Φ : E → H) (k : ℕ) (ω : CoupledPath (Fin n → E) E) : H :=
  ∫ y, Φ y ∂latentMeasure E n k ω

theorem stronglyMeasurable_latentMean {Φ : E → H} (hΦ : StronglyMeasurable Φ)
    (k : ℕ) {m : MeasurableSpace (CoupledPath (Fin n → E) E)}
    (hm : Measurable[m] (latent k : CoupledPath (Fin n → E) E → ProbabilityMeasure E)) :
    StronglyMeasurable[m] (latentMean n Φ k) :=
  (hΦ.integral_kernel (κ := evaluation E)).comp_measurable hm

variable [StandardBorelSpace E] [Nonempty E] {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  (x : Fin n → E)

 
theorem condExp_latentMeasure (k : ℕ) {A : Set E} (hA : MeasurableSet A) :
    (fun ω => (latentMeasure E n (k + 1) ω A).toReal) =ᵐ[R.jointLaw ha n x]
      (R.jointLaw ha n x)[fun ω => (latentMeasure E n k ω A).toReal |
        tailField (Fin n → E) E (ProbabilityMeasure E) (k + 1)] :=
  condExp_latent_tailField (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k (evaluation E) hA
    ((R.coupledStep_mean ha n k).barycentric hA)

 
theorem latentMeasure_comp (k : ℕ) :
    latentMeasure E n k ∘ₘ R.jointLaw ha n x = R.opinion n x := by
  induction k with
  | zero =>
    exact mixture_of_rectangles (by positivity)
      (rectangles_of_beta (by positivity) (R.jointLaw_initial_beta ha n x))
  | succ k ih =>
    have h1 := restricted_mixture_eq (tailField_le _ _ _ (k + 1))
      (fun A hA => condExp_latentMeasure n R ha x k hA) Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ] at h1
    exact h1.trans ih



theorem integral_history {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {g : History (Fin n → E) E k → F} (hg : StronglyMeasurable g) :
    ∫ ω, g (history k ω) ∂R.jointLaw ha n x =
      ∫ y, g (withStart x k y) ∂continuation (R.future n) x := by
  have h1 : (R.jointLaw ha n x).map (history k) =
      (continuation (R.future n) x).map (withStart x k) :=
    history_marginal (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
  rw [← integral_map (measurable_history k).aemeasurable hg.aestronglyMeasurable, h1,
    integral_map (measurable_withStart x k).aemeasurable hg.aestronglyMeasurable]

variable [CompleteSpace H] {Φ : E → H} (hΦ : StronglyMeasurable Φ)
  (hi : MemLp Φ 2 (R.opinion n x))

include hΦ in
 
theorem covariance_terminal_joint :
    covariance (R.jointLaw ha n x) (fun ω => R.terminalFeature Φ n x (observations ω)) =
      covariance (continuation (R.future n) x) (R.terminalFeature Φ n x) := by
  have h1 := R.stronglyMeasurable_terminalFeature hΦ n x
  rw [covariance, covariance, ← R.jointLaw_observations ha n x,
    integral_map measurable_observations.aemeasurable h1.aestronglyMeasurable,
    integral_map measurable_observations.aemeasurable
      (continuous_tensor_self.comp_stronglyMeasurable h1).aestronglyMeasurable]

include hi

theorem memLp_latentMean (k : ℕ) : MemLp (latentMean n Φ k) 2 (R.jointLaw ha n x) :=
  memLp_feature_mean (by rwa [latentMeasure_comp n R ha x k])

omit [CompleteSpace H] in
 
theorem integral_latentMean (k : ℕ) :
    ∫ ω, latentMean n Φ k ω ∂R.jointLaw ha n x = ∫ y, Φ y ∂R.opinion n x := by
  have h1 : Integrable Φ (latentMeasure E n k ∘ₘ R.jointLaw ha n x) := by
    rw [latentMeasure_comp n R ha x k]
    exact hi.integrable one_le_two
  have h2 := setIntegral_feature_mean h1 Set.univ
  rwa [Measure.restrict_univ, latentMeasure_comp n R ha x k] at h2

 
theorem memLp_forecastMean (k : ℕ) :
    MemLp (fun ω => ∫ y, Φ y ∂R.future n k (history k ω)) 2 (R.jointLaw ha n x) := by
  refine ((memLp_pathMeanOf R ha n x hi k).comp_measurePreserving
    ⟨measurable_observations, R.jointLaw_observations ha n x⟩).ae_eq ?_
  filter_upwards [R.history_eq_withStart ha n x] with ω h1
  simp only [Function.comp_apply, pathMeanOf, h1 k]

include hΦ

 
theorem condExp_latentMean (k : ℕ) :
    latentMean n Φ (k + 1) =ᵐ[R.jointLaw ha n x] (R.jointLaw ha n x)[latentMean n Φ k |
      tailField (Fin n → E) E (ProbabilityMeasure E) (k + 1)] := by
  have h1 : Integrable Φ (latentMeasure E n k ∘ₘ R.jointLaw ha n x) := by
    rw [latentMeasure_comp n R ha x k]
    exact hi.integrable one_le_two
  exact feature_condExp (tailField_le _ _ _ (k + 1))
    ((evaluation E).measurable.comp (measurable_latent_tailField le_rfl))
    (fun A hA => condExp_latentMeasure n R ha x k hA) hΦ h1

 
theorem condExp_latentMean_state (k : ℕ) :
    latentMean n Φ (k + 1) =ᵐ[R.jointLaw ha n x] (R.jointLaw ha n x)[latentMean n Φ k |
      MeasurableSpace.comap (fun ω : CoupledPath (Fin n → E) E =>
        (history (k + 1) ω, latent (k + 1) ω)) inferInstance] := by
  let m : MeasurableSpace (CoupledPath (Fin n → E) E) := MeasurableSpace.comap
    (fun ω : CoupledPath (Fin n → E) E => (history (k + 1) ω, latent (k + 1) ω)) inferInstance
  have h1 : m ≤ tailField (Fin n → E) E (ProbabilityMeasure E) (k + 1) :=
    (((adapted_history (k + 1)).mono ((le_iSup (fun N => observed (Fin n → E) E
      (ProbabilityMeasure E) N) (k + 1)).trans le_sup_left) le_rfl).prodMk
        (measurable_latent_tailField le_rfl)).comap_le
  have h2 : Measurable[m] fun ω : CoupledPath (Fin n → E) E =>
      (history (k + 1) ω, latent (k + 1) ω) := Measurable.of_comap_le le_rfl
  have h3 := measurable_snd.comp h2
  have h4 := condExp_of_stronglyMeasurable (h1.trans (tailField_le _ _ _ (k + 1)))
    (stronglyMeasurable_latentMean n hΦ (k + 1) h3)
    ((memLp_latentMean n R ha x hi (k + 1)).integrable one_le_two)
  exact h4.symm.eventuallyEq.trans ((condExp_congr_ae (condExp_latentMean n R ha x hΦ hi k)).trans
    (condExp_condExp_of_le h1 (tailField_le _ _ _ (k + 1))))

 
theorem integral_tensor_latentMean_cross {i j : ℕ} (hij : i ≠ j) :
    ∫ ω, tensor (latentMean n Φ i ω - latentMean n Φ (i + 1) ω)
      (latentMean n Φ j ω - latentMean n Φ (j + 1) ω) ∂R.jointLaw ha n x = 0 :=
  integral_tensor_reverse_cross (tailField_le _ _ _) (antitone_tailField _ _ _)
    (memLp_latentMean n R ha x hi 0) (condExp_latentMean n R ha x hΦ hi) hij

 

omit [InnerProductSpace ℝ H] [CompleteSpace H] in


theorem ae_joint_memLp (k : ℕ) :
    ∀ᵐ ω ∂R.jointLaw ha n x, MemLp Φ 2 (R.future n k (history k ω)) := by
  have h1 := ae_history_memLp R ha n x hΦ hi k
  rw [← R.jointLaw_observations ha n x] at h1
  filter_upwards [ae_of_ae_map measurable_observations.aemeasurable h1,
    R.history_eq_withStart ha n x] with ω h2 h3
  rw [h3 k]
  exact h2

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]



theorem condExp_tensor_latentMean (k : ℕ) :
    (R.jointLaw ha n x)[fun ω => tensor (latentMean n Φ k ω - latentMean n Φ (k + 1) ω)
        (latentMean n Φ k ω - latentMean n Φ (k + 1) ω) |
          observed (Fin n → E) E (ProbabilityMeasure E) k]
      =ᵐ[R.jointLaw ha n x] fun ω => ((a + n + k + 1) * (a + n + k + 2))⁻¹ •
        deficit (R.future n k (history k ω)) ((R.futureSmoothing n k).sectR (history k ω)) Φ := by
  have hm : StronglyMeasurable fun p : ProbabilityMeasure E => ∫ z, Φ z ∂(p : Measure E) :=
    hΦ.integral_kernel (κ := evaluation E)
  let f : History (Fin n → E) E k × Triple E → Operator H := fun p =>
    tensor (∫ z, Φ z ∂(p.2.1 : Measure E) - ∫ z, Φ z ∂(p.2.2.2 : Measure E))
      (∫ z, Φ z ∂(p.2.1 : Measure E) - ∫ z, Φ z ∂(p.2.2.2 : Measure E))
  have hf : StronglyMeasurable f := continuous_tensor_self.comp_stronglyMeasurable
    ((hm.comp_measurable measurable_snd.fst).sub (hm.comp_measurable measurable_snd.snd.snd))
  have h1 : MemLp (fun ω => latentMean n Φ k ω - latentMean n Φ (k + 1) ω) 2
      (R.jointLaw ha n x) :=
    (memLp_latentMean n R ha x hi k).sub (memLp_latentMean n R ha x hi (k + 1))
  have h2 := condExp_of_hasCondDistrib (measurable_history k)
    ((measurable_latent k).prodMk
      ((measurable_draw k).prodMk (measurable_latent (k + 1)))).aemeasurable
    (path_triple (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k) hf
    (integrable_tensor h1 h1)
  refine h2.trans ?_
  filter_upwards [ae_joint_memLp n R ha x hΦ hi k] with ω hω
  exact integral_tensor_oneStep (R.future n k) (R.futureSmoothing n k) (history k ω)
    ((R.harmonicSteps n).invariant k _) hΦ hω (by positivity)

 
theorem integral_tensor_latentMean_step (k : ℕ) :
    ∫ ω, tensor (latentMean n Φ k ω - latentMean n Φ (k + 1) ω)
        (latentMean n Φ k ω - latentMean n Φ (k + 1) ω) ∂R.jointLaw ha n x =
      ((a + n + k + 1) * (a + n + k + 2))⁻¹ •
        ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x := by
  rw [← integral_condExp ((observed (Fin n → E) E (ProbabilityMeasure E)).le k),
    integral_congr_ae (condExp_tensor_latentMean n R ha x hΦ hi k), integral_smul,
    integral_history n R ha x
      (stronglyMeasurable_deficit (R.future n k) (R.futureSmoothing n k) hΦ)]
  rfl



theorem condExp_tensor_latentMean_sub (k : ℕ) :
    (R.jointLaw ha n x)[fun ω => tensor
        (latentMean n Φ k ω - ∫ y, Φ y ∂R.future n k (history k ω))
        (latentMean n Φ k ω - ∫ y, Φ y ∂R.future n k (history k ω)) |
          observed (Fin n → E) E (ProbabilityMeasure E) k]
      =ᵐ[R.jointLaw ha n x] fun ω =>
        (a + n + k + 1)⁻¹ • covariance (R.future n k (history k ω)) Φ := by
  have hm : StronglyMeasurable fun p : ProbabilityMeasure E => ∫ z, Φ z ∂(p : Measure E) :=
    hΦ.integral_kernel (κ := evaluation E)
  have hq : StronglyMeasurable fun z => ∫ y, Φ y ∂R.future n k z :=
    hΦ.integral_kernel (κ := R.future n k)
  let f : History (Fin n → E) E k × ProbabilityMeasure E → Operator H := fun p =>
    tensor (∫ z, Φ z ∂(p.2 : Measure E) - ∫ y, Φ y ∂R.future n k p.1)
      (∫ z, Φ z ∂(p.2 : Measure E) - ∫ y, Φ y ∂R.future n k p.1)
  have hf : StronglyMeasurable f := continuous_tensor_self.comp_stronglyMeasurable
    ((hm.comp_measurable measurable_snd).sub (hq.comp_measurable measurable_fst))
  have h1 : MemLp (fun ω => latentMean n Φ k ω - ∫ y, Φ y ∂R.future n k (history k ω)) 2
      (R.jointLaw ha n x) :=
    (memLp_latentMean n R ha x hi k).sub (memLp_forecastMean n R ha x hi k)
  have h2 : HasCondDistrib (latent k) (history k) (R.latentKernel ha n k) (R.jointLaw ha n x) :=
    (path_induction (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k).1
  have h3 := condExp_of_hasCondDistrib (measurable_history k) (measurable_latent k).aemeasurable
    h2 hf (integrable_tensor h1 h1)
  refine h3.trans ?_
  filter_upwards [ae_joint_memLp n R ha x hΦ hi k] with ω hω
  have h4 : 0 < a + n + k := by positivity
  have h5 : BetaMarginals (R.latentKernel ha n k (history k ω)) (evaluation E)
      (R.future n k (history k ω)) (a + n + k) := stickLaw_beta h4 (R.future n k (history k ω))
  have h6 := integral_tensor_beta_sub (μ := R.latentKernel ha n k (history k ω))
    (κ := evaluation E) h4 h5 hΦ hω
  simp only [f]
  exact h6

 
theorem integral_norm_sq_latentMean_sub (k : ℕ) :
    ∫ ω, ‖latentMean n Φ k ω - ∫ y, Φ y ∂R.future n k (history k ω)‖ ^ 2 ∂R.jointLaw ha n x =
      (a + n + k + 1)⁻¹ *
        ∫ y, trace (pathCovariance R n x Φ k y) ∂continuation (R.future n) x := by
  have h1 : MemLp (fun ω => latentMean n Φ k ω - ∫ y, Φ y ∂R.future n k (history k ω)) 2
      (R.jointLaw ha n x) :=
    (memLp_latentMean n R ha x hi k).sub (memLp_forecastMean n R ha x hi k)
  have h2 : ∀ v : H, ‖v‖ ^ 2 = trace (tensor v v) := fun v => by
    rw [trace_tensor, real_inner_self_eq_norm_sq]
  simp only [h2]
  rw [← trace_integral (integrable_tensor h1 h1),
    ← integral_condExp ((observed (Fin n → E) E (ProbabilityMeasure E)).le k),
    integral_congr_ae (condExp_tensor_latentMean_sub n R ha x hΦ hi k), integral_smul,
    integral_history n R ha x (stronglyMeasurable_covariance (R.future n k) hΦ), map_smul,
    smul_eq_mul, ← trace_integral (integrable_pathCovariance R ha n x hΦ hi k)]
  rfl

 
theorem tendsto_latentMean_sub :
    Tendsto (fun k => ∫ ω, ‖latentMean n Φ k ω - ∫ y, Φ y ∂R.future n k (history k ω)‖ ^ 2
      ∂R.jointLaw ha n x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (a + n + k + 1)⁻¹ * ∫ e, ‖Φ e‖ ^ 2 ∂R.opinion n x) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => a + n + k + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    simpa using h2.inv_tendsto_atTop.mul_const (∫ e, ‖Φ e‖ ^ 2 ∂R.opinion n x)
  refine squeeze_zero (fun k => integral_nonneg fun ω => sq_nonneg _) (fun k => ?_) h1
  obtain ⟨-, h3, -⟩ := gain_mem ha n k
  rw [integral_norm_sq_latentMean_sub n R ha x hΦ hi k]
  refine mul_le_mul_of_nonneg_left ?_ h3
  have h4 : ∀ᵐ y ∂continuation (R.future n) x,
      (pathCovariance R n x Φ k y : H →L[ℝ] H).IsPositive := by
    filter_upwards [ae_history_memLp R ha n x hΦ hi k] with y hy
    exact covariance_isPositive hy
  have h5 := integrable_pathCovariance R ha n x hΦ hi k
  rw [← trace_integral h5, ← norm_eq_trace (integral_isPositive h5 h4)]
  exact norm_integral_pathCovariance_le R ha n x hΦ hi k

 
theorem memLp_terminal_joint :
    MemLp (fun ω => R.terminalFeature Φ n x (observations ω)) 2 (R.jointLaw ha n x) :=
  (memLp_terminalFeature R ha n x hΦ hi).comp_measurePreserving
    ⟨measurable_observations, R.jointLaw_observations ha n x⟩

 
theorem integral_terminal_joint :
    ∫ ω, R.terminalFeature Φ n x (observations ω) ∂R.jointLaw ha n x =
      ∫ y, Φ y ∂R.opinion n x := by
  rw [← integral_terminalFeature R ha n x hΦ hi, ← R.jointLaw_observations ha n x,
    integral_map measurable_observations.aemeasurable
      (R.stronglyMeasurable_terminalFeature hΦ n x).aestronglyMeasurable]

 
theorem tendsto_latentMean :
    Tendsto (fun k => ∫ ω, ‖latentMean n Φ k ω - R.terminalFeature Φ n x (observations ω)‖ ^ 2
      ∂R.jointLaw ha n x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => ∫ ω, ‖∫ y, Φ y ∂R.future n k (history k ω) -
      R.terminalFeature Φ n x (observations ω)‖ ^ 2 ∂R.jointLaw ha n x) atTop (𝓝 0) := by
    refine (tendsto_integral_norm_sq_pathMeanOf_sub R ha n x hΦ hi).congr fun k => ?_
    have h2 : StronglyMeasurable fun y =>
        ‖pathMeanOf R n x Φ k y - R.terminalFeature Φ n x y‖ ^ 2 :=
      ((((hΦ.integral_kernel (κ := R.future n k)).comp_measurable
        (measurable_withStart x k)).sub (R.stronglyMeasurable_terminalFeature hΦ n x)).norm).pow 2
    rw [← R.jointLaw_observations ha n x,
      integral_map measurable_observations.aemeasurable h2.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [R.history_eq_withStart ha n x] with ω h3
    rw [h3 k]
    rfl
  exact mean_square_transfer (memLp_latentMean n R ha x hi)
    (memLp_forecastMean n R ha x hi) (memLp_terminal_joint n R ha x hΦ hi)
    (tendsto_latentMean_sub n R ha x hΦ hi) h1

 





theorem hasSum_covariance_latent :
    HasSum (fun k : ℕ => ((a + n + k + 1) * (a + n + k + 2))⁻¹ •
        ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x)
      (covariance (R.jointLaw ha n x) fun ω =>
        latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)) := by
  have h0 := memLp_latentMean n R ha x hi 0
  have hΘ := memLp_terminal_joint n R ha x hΦ hi
  have h1 := hasSum_integral_tensor_reverse (X := latentMean n Φ)
    (Θ := fun ω => R.terminalFeature Φ n x (observations ω))
    (G := tailField (Fin n → E) E (ProbabilityMeasure E)) (tailField_le _ _ _)
    (antitone_tailField _ _ _) h0 (condExp_latentMean n R ha x hΦ hi) hΘ
    (fun k => ((R.stronglyMeasurable_terminalFeature hΦ n x).comp_measurable
      (measurable_observations_tailField (k + 1))).aestronglyMeasurable)
    (tendsto_latentMean n R ha x hΦ hi)
  have h2 : covariance (R.jointLaw ha n x) (fun ω =>
      latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)) =
      ∫ ω, tensor (latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω))
        (latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)) ∂R.jointLaw ha n x := by
    rw [covariance, integral_sub (h0.integrable one_le_two) (hΘ.integrable one_le_two),
      integral_latentMean n R ha x hi, integral_terminal_joint n R ha x hΦ hi, sub_self, map_zero,
      sub_zero]
  rw [h2]
  exact h1.congr_fun fun k => (integral_tensor_latentMean_step n R ha x hΦ hi k).symm

 
theorem covariance_latentMean_zero :
    covariance (R.jointLaw ha n x) (latentMean n Φ 0) =
      (a + n + 1)⁻¹ • covariance (R.opinion n x) Φ :=
  covariance_beta (by positivity) (R.jointLaw_initial_beta ha n x) hΦ hi



theorem covariance_latent_sub_terminal :
    covariance (R.jointLaw ha n x) (fun ω =>
        latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)) =
      (a + n + 1)⁻¹ • covariance (R.opinion n x) Φ -
        covariance (continuation (R.future n) x) (R.terminalFeature Φ n x) := by
  have h1 := covariance_eq_add_of_condExp
    (iSup_le (observed (Fin n → E) E (ProbabilityMeasure E)).le) (memLp_latentMean n R ha x hi 0)
    (R.terminalFeature_eq_joint ha n x hΦ hi)
  rw [covariance_latentMean_zero n R ha x hΦ hi] at h1
  rw [h1, ← covariance_terminal_joint n R ha x hΦ]
  exact (add_sub_cancel_left _ _).symm

include ha in


theorem hasSum_expected_deficit_reverse :
    HasSum (fun k : ℕ => ((a + n + k + 1) * (a + n + k + 2))⁻¹ •
        ∫ y, pathDeficit R n x Φ k y ∂continuation (R.future n) x)
      ((a + n + 1)⁻¹ • covariance (R.opinion n x) Φ -
        covariance (continuation (R.future n) x) (R.terminalFeature Φ n x)) := by
  rw [← covariance_latent_sub_terminal n R ha x hΦ hi]
  exact hasSum_covariance_latent n R ha x hΦ hi

 
theorem norm_covariance_latent :
    n * ‖covariance (R.jointLaw ha n x) fun ω =>
        latentMean n Φ 0 ω - R.terminalFeature Φ n x (observations ω)‖ =
      R.featureLoss Φ n x := by
  rw [covariance_latent_sub_terminal n R ha x hΦ hi]
  exact norm_sub_covariance_terminalFeature R ha n x hΦ hi

end Latent

end CovarianceLoss.TraceClass
