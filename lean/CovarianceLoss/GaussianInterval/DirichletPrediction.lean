import CovarianceLoss.GaussianInterval.ExchangeableData
import CovarianceLoss.GaussianInterval.PolyaPosterior
import CovarianceLoss.GaussianInterval.PositiveLimits
import CovarianceLoss.GaussianInterval.TriggerRule





















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal NNReal Topology

universe u

section Versions

variable {Ω 𝒴 F : Type*} {m₀ : MeasurableSpace Ω} {m𝒴 : MeasurableSpace 𝒴} [MeasurableSpace F]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → F}



theorem isVectorCondLaw_of_hasCondDistrib [StandardBorelSpace F] [Nonempty F] {Y : Ω → 𝒴}
    {κ : Kernel 𝒴 F} [IsMarkovKernel κ] (h : HasCondDistrib X Y κ μ) (hY : Measurable Y)
    (hX : Measurable X) : IsVectorCondLaw μ (m𝒴.comap Y) X fun ω => ⟨κ (Y ω), inferInstance⟩ where
  measurable := (Measurable.subtype_mk κ.measurable).comp (comap_measurable Y)
  condExp B hB := by
    filter_upwards [condDistrib_ae_eq_condExp (μ := μ) hY hX hB, ae_of_ae_map hY.aemeasurable
      ((hasCondDistrib_iff_condDistrib_ae_eq hY.aemeasurable hX.aemeasurable).1 h)] with ω h1 h2
    rw [← h1, h2]
    rfl



theorem IsVectorCondLaw.condExp_sq_indicator_sub {𝒢 : MeasurableSpace Ω}
    {κ : Ω → ProbabilityMeasure F} (h : IsVectorCondLaw μ 𝒢 X κ) (h𝒢 : 𝒢 ≤ m₀)
    (hX : AEMeasurable X μ) {A : Set F} (hA : MeasurableSet A) :
    μ[fun ω => (A.indicator (fun _ => (1 : ℝ)) (X ω) - (κ ω : Measure F).real A) ^ 2 | 𝒢] =ᵐ[μ]
      fun ω => (κ ω : Measure F).real A * (1 - (κ ω : Measure F).real A) := by
  obtain ⟨p, hp⟩ : ∃ p : Ω → ℝ, p = fun ω => (κ ω : Measure F).real A := ⟨_, rfl⟩
  have hpm : StronglyMeasurable[𝒢] p := by
    rw [hp]
    exact ((Measure.measurable_coe hA).comp
      (measurable_subtypeVal.comp h.measurable)).ennreal_toReal.stronglyMeasurable
  have hp0 (ω : Ω) : 0 ≤ p ω := by rw [hp]; exact measureReal_nonneg
  have hp1 (ω : Ω) : p ω ≤ 1 := by rw [hp]; exact measureReal_le_one
  have hi : Integrable (fun ω => A.indicator (fun _ => (1 : ℝ)) (X ω)) μ :=
    Integrable.of_bound ((measurable_const.indicator hA).comp_aemeasurable hX).aestronglyMeasurable
      1 (ae_of_all _ fun ω => by by_cases hx : X ω ∈ A <;> simp [hx])
  have hg : StronglyMeasurable[𝒢] fun ω => 1 - 2 * p ω :=
    stronglyMeasurable_const.sub (hpm.const_mul 2)
  have hgb (ω : Ω) : ‖1 - 2 * p ω‖ ≤ 1 :=
    abs_le.2 ⟨by linarith [hp1 ω], by linarith [hp0 ω]⟩
  have hgi : Integrable ((fun ω => 1 - 2 * p ω) * fun ω =>
      A.indicator (fun _ => (1 : ℝ)) (X ω)) μ :=
    hi.bdd_mul (hg.mono h𝒢).aestronglyMeasurable (ae_of_all _ hgb)
  have hp2 : Integrable (fun ω => p ω ^ 2) μ :=
    Integrable.of_bound ((hpm.mono h𝒢).pow 2).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hp0 ω) (hp1 ω))
  have h1 : (fun ω => (A.indicator (fun _ => (1 : ℝ)) (X ω) - (κ ω : Measure F).real A) ^ 2) =
      ((fun ω => 1 - 2 * p ω) * fun ω => A.indicator (fun _ => (1 : ℝ)) (X ω)) +
        fun ω => p ω ^ 2 := by
    funext ω
    rw [Pi.add_apply, Pi.mul_apply, hp]
    by_cases hx : X ω ∈ A
    · rw [Set.indicator_of_mem hx]
      ring
    · rw [Set.indicator_of_notMem hx]
      ring
  have h2 : μ[fun ω => A.indicator (fun _ => (1 : ℝ)) (X ω) | 𝒢] =ᵐ[μ] p := by
    rw [hp]
    exact (h.condExp A hA).symm
  have h3 : μ[fun ω => p ω ^ 2 | 𝒢] = fun ω => p ω ^ 2 :=
    condExp_of_stronglyMeasurable h𝒢 (hpm.pow 2) hp2
  rw [h1]
  filter_upwards [condExp_add hgi hp2 𝒢, condExp_mul_of_stronglyMeasurable_left hg hgi hi, h2]
    with ω e1 e2 e3
  rw [e1, Pi.add_apply, e2, Pi.mul_apply, e3, h3]
  change (1 - 2 * p ω) * p ω + p ω ^ 2 = (κ ω : Measure F).real A * (1 - (κ ω : Measure F).real A)
  rw [hp]
  ring

end Versions

section Mixtures

variable {E : Type u} [MeasurableSpace E]



theorem map_reindex_infinitePi (m : Measure E) [IsProbabilityMeasure m] {n : ℕ} {τ : Fin n → ℕ}
    (hτ : Function.Injective τ) : (Measure.infinitePi fun _ : ℕ => m).map (fun ω i => ω (τ i)) =
      Measure.infinitePi fun _ : Fin n => m := by
  have h1 : iIndepFun (fun (i : ℕ) (ω : ℕ → E) => ω i) (Measure.infinitePi fun _ : ℕ => m) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => m) (X := fun _ => id) fun _ => measurable_id
  refine ((h1.precomp hτ).map_fun_eq_infinitePi_map fun i => measurable_pi_apply (τ i)).trans
    (congrArg _ (funext fun i => ?_))
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => m) (τ i)).map_eq

 
theorem isExchangeable_drawSequence [StandardBorelSpace E] [Nonempty E]
    (π : Measure (ProbabilityMeasure E)) :
    IsExchangeable (drawSequence E ∘ₘ π) fun n ω => ω n := by
  intro n σ
  have hm (τ : Fin n → ℕ) : Measurable fun (ω : ℕ → E) (i : Fin n) => ω (τ i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have h1 : (drawSequence E).map (fun ω (i : Fin n) => ω (σ i)) =
      (drawSequence E).map fun ω (i : Fin n) => ω i := by
    ext m : 1
    rw [Kernel.map_apply _ (hm _), Kernel.map_apply _ (hm _), drawSequence_apply,
      map_reindex_infinitePi _ (τ := fun i : Fin n => ((σ i : Fin n) : ℕ))
        (Fin.val_injective.comp σ.injective),
      map_reindex_infinitePi _ (τ := fun i : Fin n => (i : ℕ)) Fin.val_injective]
  rw [Measure.map_comp _ _ (hm _), Measure.map_comp _ _ (hm _), h1]

end Mixtures

section Dirichlet

variable {E : Type u} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
  [Nonempty E] (q : Measure E) [IsProbabilityMeasure q] {a : ℝ} (ha : 0 < a) {A : Set E}
  {T : (ℕ → E) → ProbabilityMeasure E}



noncomputable def dirichletSequence : Measure (ℕ → E) := drawSequence E ∘ₘ stickLaw a ha q

instance isProbabilityMeasure_dirichletSequence :
    IsProbabilityMeasure (dirichletSequence q ha) := by
  unfold dirichletSequence
  infer_instance

 
noncomputable def dirichletPrediction (n : ℕ) (ω : ℕ → E) : ProbabilityMeasure E :=
  ⟨(polyaRule q ha).opinion n (samplePrefix n ω),
    ((polyaRule q ha).markov_opinion n).isProbabilityMeasure _⟩

 
theorem isVectorCondLaw_dirichletPrediction (n : ℕ) : IsVectorCondLaw (dirichletSequence q ha)
    (observedFiltration (fun n (ω : ℕ → E) => ω n) measurable_pi_apply n) (fun ω => ω n)
      (dirichletPrediction q ha n) := by
  have := (polyaRule q ha).markov_opinion n
  have h1 := (polyaRule q ha).workingLaw_predicts n
  rw [workingLaw_polyaRule q ha] at h1
  exact isVectorCondLaw_of_hasCondDistrib h1 (measurable_samplePrefix n) (measurable_pi_apply n)

omit [Nonempty E] in
theorem setUpdate_dirichletPrediction (hA : MeasurableSet A) (k : ℕ) (ω : ℕ → E) :
    setUpdate (dirichletPrediction q ha) A k ω = (a + k + 1)⁻¹ *
      (A.indicator (fun _ => (1 : ℝ)) (ω k) -
        (dirichletPrediction q ha k ω : Measure E).real A) := by
  classical
  have h1 (n : ℕ) : (dirichletPrediction q ha n ω : Measure E).real A =
      (a * q.real A + hitCount A (samplePrefix n ω)) / (a + n) := polyaRule_real q ha hA _
  have h2 : (a + k : ℝ) ≠ 0 := by positivity
  have h3 : (a + k + 1 : ℝ) ≠ 0 := by positivity
  have h4 : A.indicator (fun _ => (1 : ℝ)) (ω k) = ((if ω k ∈ A then 1 else 0 : ℕ) : ℝ) := by
    by_cases hx : ω k ∈ A <;> simp [hx]
  rw [setUpdate, h1, h1, samplePrefix_succ, hitCount_snoc, h4]
  push_cast
  rw [← add_assoc a]
  field_simp
  ring

omit [Nonempty E] in
 
theorem abs_setUpdate_dirichletPrediction_le (hA : MeasurableSet A) (k : ℕ) (ω : ℕ → E) :
    |setUpdate (dirichletPrediction q ha) A k ω| ≤ ((k : ℝ) + 1)⁻¹ := by
  have h1 : |A.indicator (fun _ => (1 : ℝ)) (ω k) -
      (dirichletPrediction q ha k ω : Measure E).real A| ≤ 1 := by
    have h2 := measureReal_nonneg (μ := (dirichletPrediction q ha k ω : Measure E)) (s := A)
    have h3 := measureReal_le_one (μ := (dirichletPrediction q ha k ω : Measure E)) (s := A)
    by_cases hx : ω k ∈ A
    · rw [Set.indicator_of_mem hx, abs_le]
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hx, abs_le]
      constructor <;> linarith
  rw [setUpdate_dirichletPrediction q ha hA, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_of_le_one_right (by positivity) h1).trans (inv_anti₀ (by positivity) ?_)
  linarith

 
theorem condExp_sq_setUpdate_dirichletPrediction (hA : MeasurableSet A) (k : ℕ) :
    (dirichletSequence q ha)[fun ω => setUpdate (dirichletPrediction q ha) A k ω ^ 2 |
      observedFiltration (fun n (ω : ℕ → E) => ω n) measurable_pi_apply k]
        =ᵐ[dirichletSequence q ha] fun ω => ((a + k + 1) ^ 2)⁻¹ *
          ((dirichletPrediction q ha k ω : Measure E).real A *
            (1 - (dirichletPrediction q ha k ω : Measure E).real A)) := by
  have h1 := (isVectorCondLaw_dirichletPrediction q ha k).condExp_sq_indicator_sub
    ((observedFiltration (fun n (ω : ℕ → E) => ω n) measurable_pi_apply).le k)
      (measurable_pi_apply k).aemeasurable hA
  have h2 : (fun ω => setUpdate (dirichletPrediction q ha) A k ω ^ 2) = ((a + k + 1) ^ 2)⁻¹ •
      fun ω => (A.indicator (fun _ => (1 : ℝ)) (ω k) -
        (dirichletPrediction q ha k ω : Measure E).real A) ^ 2 := by
    funext ω
    rw [setUpdate_dirichletPrediction q ha hA, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow]
  rw [h2]
  filter_upwards [condExp_smul (μ := dirichletSequence q ha) ((a + k + 1) ^ 2)⁻¹
    (fun ω => (A.indicator (fun _ => (1 : ℝ)) (ω k) -
      (dirichletPrediction q ha k ω : Measure E).real A) ^ 2)
        (observedFiltration (fun n (ω : ℕ → E) => ω n) measurable_pi_apply k), h1] with ω e1 e2
  rw [e1, Pi.smul_apply, e2, smul_eq_mul]

 
theorem isExchangeable_dirichletSequence :
    IsExchangeable (dirichletSequence q ha) fun n (ω : ℕ → E) => ω n :=
  isExchangeable_drawSequence _

 
theorem ae_pos_limit_dirichletPrediction (hA : MeasurableSet A) (h0 : 0 < q.real A)
    (hT : ∀ᵐ ω ∂(dirichletSequence q ha), Tendsto (fun n => dirichletPrediction q ha n ω) atTop
      (𝓝 (T ω))) : ∀ᵐ ω ∂(dirichletSequence q ha), 0 < (T ω : Measure E).real A := by
  classical
  obtain ⟨h1, -, h2, -⟩ := predictiveProbability_facts
    ((isExchangeable_dirichletSequence q ha).isAdaptedCid measurable_pi_apply)
      (isVectorCondLaw_dirichletPrediction q ha) hT hA
  have hsum (k : ℕ) := SpectralCollapse.tsum_inv_sq_bounds (b := a + k) (by positivity)
  refine ae_limit_pos (B := 1) (C := (a * q.real A)⁻¹) (r := fun k => a * q.real A * (a + k)⁻¹)
    (s := fun k => ((a + k + 1) ^ 2)⁻¹) h1 (fun k => ae_of_all _ fun ω => measureReal_le_one)
      (fun k => by positivity) (fun k => ae_of_all _ fun ω => ?_) ?_ (fun k => by positivity)
        (fun k => ?_) (fun k => ?_) h2
  · have h3 : (dirichletPrediction q ha k ω : Measure E).real A =
        (a * q.real A + hitCount A (samplePrefix k ω)) / (a + k) := polyaRule_real q ha hA _
    rw [h3, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity)
  · exact SpectralCollapse.tsum_inv_sq_bounds ha |>.1
  · filter_upwards [condExp_sq_setUpdate_dirichletPrediction q ha hA k] with ω h3
    refine h3.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_of_le_one_right measureReal_nonneg (sub_le_self _ measureReal_nonneg)
  · rw [inv_mul_cancel_left₀ (by positivity)]
    refine le_trans (le_of_eq (tsum_congr fun i => ?_)) (hsum k).2.2
    push_cast
    rw [show a + ((k : ℝ) + i) + 1 = a + k + i + 1 by ring]




theorem momentConditions_dirichlet (hA : MeasurableSet A) (h0 : 0 < q.real A) (h1 : q.real A < 1)
    (hT : ∀ᵐ ω ∂(dirichletSequence q ha), Tendsto (fun n => dirichletPrediction q ha n ω) atTop
      (𝓝 (T ω))) :
    MomentConditions (dirichletSequence q ha)
      (observedFiltration (fun n (ω : ℕ → E) => ω n) measurable_pi_apply) (dirichletPrediction q ha)
        A fun ω => (T ω : Measure E).real A * (1 - (T ω : Measure E).real A) where
  envelope := by
    refine ne_top_of_le_ne_top (measure_ne_top (dirichletSequence q ha) Set.univ) ?_
    rw [← lintegral_one]
    refine lintegral_mono fun ω => iSup_le fun k => ENNReal.ofReal_le_one.2 ?_
    have h2 : √((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc √((k : ℝ) + 1) * |setUpdate (dirichletPrediction q ha) A k ω| ≤
        ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ :=
          mul_le_mul h2 (abs_setUpdate_dirichletPrediction_le q ha hA k ω) (abs_nonneg _)
            (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  pos := by
    have h2 : 0 < q.real Aᶜ := by
      rw [probReal_compl_eq_one_sub hA]
      linarith
    filter_upwards [ae_pos_limit_dirichletPrediction q ha hA h0 hT,
      ae_pos_limit_dirichletPrediction q ha hA.compl h2 hT] with ω h3 h4
    rw [probReal_compl_eq_one_sub hA] at h4
    exact mul_pos h3 h4
  fourth_moments := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity)
      (integral_nonneg fun ω => by positivity)) (fun k => ?_) FixedKernel.summable_one_div_succ_sq
    have h2 : ∫ ω, setUpdate (dirichletPrediction q ha) A k ω ^ 4 ∂(dirichletSequence q ha) ≤
        ∫ _ω, ((k : ℝ) + 1)⁻¹ ^ 4 ∂(dirichletSequence q ha) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity) (integrable_const _)
        (ae_of_all _ fun ω => ?_)
      have h3 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_setUpdate_dirichletPrediction_le q ha hA k ω) 4
      rwa [Even.pow_abs (by decide)] at h3
    rw [integral_const, probReal_univ, one_smul] at h2
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    field_simp
  variance := by
    obtain ⟨-, -, h2, -⟩ := predictiveProbability_facts
      ((isExchangeable_dirichletSequence q ha).isAdaptedCid measurable_pi_apply)
        (isVectorCondLaw_dirichletPrediction q ha) hT hA
    have h3 (k : ℕ) := condExp_smul (μ := dirichletSequence q ha) (((k : ℝ) + 1) ^ 2)
      (fun ω => setUpdate (dirichletPrediction q ha) A k ω ^ 2)
        (observedFiltration (fun n (ω : ℕ → E) => ω n) measurable_pi_apply k)
    have h4 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ((a + k + 1) ^ 2)⁻¹) atTop (𝓝 1) := by
      have h5 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 1 + a)) atTop (𝓝 1) :=
        (tendsto_natCast_div_add_atTop a).comp (tendsto_add_atTop_nat 1) |>.congr fun k => by
          rw [Function.comp_apply]
          push_cast
          rfl
      have h6 := h5.pow 2
      rw [one_pow] at h6
      refine h6.congr fun k => ?_
      rw [div_pow, div_eq_mul_inv, show (k : ℝ) + 1 + a = a + k + 1 by ring]
    filter_upwards [h2, ae_all_iff.2 h3, ae_all_iff.2 fun k =>
      condExp_sq_setUpdate_dirichletPrediction q ha hA k] with ω e1 e2 e3
    have h5 := h4.mul (e1.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub e1))
    rw [one_mul] at h5
    refine h5.congr fun k => ?_
    have h6 := e2 k
    rw [Pi.smul_apply, e3 k, smul_eq_mul, ← mul_assoc] at h6
    exact h6.symm

end Dirichlet

end CovarianceLoss.GaussianInterval
