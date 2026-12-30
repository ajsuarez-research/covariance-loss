import CovarianceLoss.DistributionLimit.PosteriorPath
import CovarianceLoss.DistributionLimit.SkorokhodCriterion
















namespace CovarianceLoss.DistributionLimit

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open CovarianceLoss.GaussianInterval.HarmonicRule CovarianceLoss.SpectralCollapse
open scoped ENNReal NNReal Topology unitInterval BoundedContinuousFunction

universe u v

section Path

variable {E : Type u} [MeasurableSpace E] {f : E → ℝ}



theorem isCadlag_real_le (hf : Measurable f) (m : Measure E) [IsFiniteMeasure m] :
    IsCadlag fun t : I => m.real {x | f x ≤ t} := by
  have hmono : Monotone fun t : I => m.real {x | f x ≤ t} := fun s t hst =>
    measureReal_mono fun x (hx : f x ≤ s) => hx.trans hst
  refine ⟨fun t => ?_, fun t => ⟨_, hmono.tendsto_nhdsLT t⟩⟩
  refine (tendsto_real_le_nhdsGT hf m (t : ℝ)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact (continuous_subtypeVal.tendsto t).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu using hu

 
noncomputable def cadlagPath (hf : Measurable f) (r : ℝ) (q : Measure E) [IsFiniteMeasure q]
    (M : ProbabilityMeasure E) : SkorokhodSpace :=
  ⟨fun t => √r * ((M : Measure E).real {x | f x ≤ t} - q.real {x | f x ≤ t}),
    ((isCadlag_real_le hf _).sub (isCadlag_real_le hf q)).const_smul (√r)⟩

theorem measurable_cadlagPath_apply (hf : Measurable f) (r : ℝ) (q : Measure E) [IsFiniteMeasure q]
    (t : I) : Measurable fun M : ProbabilityMeasure E => cadlagPath hf r q M t :=
  ((((evaluation E).measurable_coe
    (measurableSet_le hf measurable_const)).ennreal_toReal).sub_const _).const_mul _

theorem measurable_cadlagPath (hf : Measurable f) (r : ℝ) (q : Measure E) [IsFiniteMeasure q] :
    Measurable (cadlagPath hf r q) :=
  measurable_of_coordinates (measurable_cadlagPath_apply hf r q)

end Path

section Bridge

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} {β : I → Ω → ℝ}

 
noncomputable def bridgePath (hβ : IsBridge β μ) {F : I → I} (hF : Continuous F) (ω : Ω) :
    SkorokhodSpace :=
  ⟨fun t => β (F t) ω, ((hβ.continuous ω).comp hF).isCadlag⟩

variable {E : Type u} [MeasurableSpace E] {f : E → ℝ}





theorem tendstoInDistribution_cadlagPath [IsProbabilityMeasure μ] (hβ : IsBridge β μ)
    (hf : Measurable f) {F : ℝ → I}
    (hF : Continuous fun t : I => F t) {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)]
    (hq : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, |(q n).real {x | f x ≤ t} - F t| ≤ ε)
    {s r : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hs : Tendsto s atTop atTop) (hr0 : ∀ n, 0 ≤ r n)
    (hrs : ∀ n, r n ≤ s n) (hr : Tendsto (fun n => r n / s n) atTop (𝓝 1)) :
    TendstoInDistribution (fun n => cadlagPath hf (r n) (q n)) atTop (bridgePath hβ hF)
      (fun n => stickLaw (s n) (hs0 n) (q n)) μ := by
  refine tendstoInDistribution_of_pathFunctional (Z := bridgePath hβ hF)
    (fun n t => measurable_cadlagPath_apply hf (r n) (q n) t)
    (fun ω => (hβ.continuous ω).comp hF) (fun t => hβ.measurable (F t)) fun H hH => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := eventually_path_limit hβ hf hq hs hr0 hrs hr
    (c := fun n t => (q n).real {x | f x ≤ t}) (fun ε' hε' => Eventually.of_forall fun n t => by
      rw [sub_self, abs_zero, mul_zero]
      exact hε'.le) (half_pos hε)
  filter_upwards [h1] with n hn
  rw [Real.dist_eq]
  exact (hn (hs0 n) _ (hH.comp_index fun t : I => (t : ℝ))).trans_lt (half_lt_self hε)

end Bridge

section Sampling

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {β : I → Ω → ℝ} {E : Type u} [MeasurableSpace E] {f : E → ℝ} (P : Measure E)
  [IsProbabilityMeasure P]

theorem continuous_featureLevel (hP : Continuous fun t : I => P.real {x | f x ≤ t}) :
    Continuous fun t : I => featureLevel P f t :=
  hP.subtype_mk _





theorem ae_tendstoInDistribution_posterior (hβ : IsBridge β μ) (hf : Measurable f)
    (hP : Continuous fun t : I => P.real {x | f x ≤ t}) [MeasurableSingletonClass E] {a : ℝ}
    (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), TendstoInDistribution
      (fun n : ℕ => cadlagPath hf n ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))) atTop
      (bridgePath hβ (continuous_featureLevel P hP))
      (fun n : ℕ => stickLaw (a + n) (by positivity)
        ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))) μ := by
  filter_upwards [ae_uniform_opinion P Q₀ ha hf] with ω hω
  exact tendstoInDistribution_cadlagPath hβ hf (continuous_featureLevel P hP) hω
    (fun n => by positivity) (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)
    (fun n => Nat.cast_nonneg n) (fun n => by linarith) (tendsto_natCast_div_add a)



theorem ae_tendstoInDistribution_bootstrap (hβ : IsBridge β μ) (hf : Measurable f)
    (hP : Continuous fun t : I => P.real {x | f x ≤ t}) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), TendstoInDistribution
      (fun n : ℕ => cadlagPath hf ((n + 1 : ℕ) : ℝ) (empiricalLaw (samplePrefix (n + 1) ω))) atTop
      (bridgePath hβ (continuous_featureLevel P hP))
      (fun n : ℕ => stickLaw ((n + 1 : ℕ) : ℝ) (Nat.cast_pos.2 n.succ_pos)
        (empiricalLaw (samplePrefix (n + 1) ω))) μ := by
  filter_upwards [ae_uniform_frequencies P hf] with ω hω
  exact tendstoInDistribution_cadlagPath hβ hf (continuous_featureLevel P hP)
    (fun ε hε => (tendsto_add_atTop_nat 1).eventually (hω ε hε))
    (fun n => Nat.cast_pos.2 n.succ_pos)
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) (fun n => Nat.cast_nonneg _)
    (fun n => le_rfl) (tendsto_const_nhds.congr fun n => (div_self
      (Nat.cast_ne_zero.2 n.succ_ne_zero)).symm)

end Sampling

section Lo

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {β : I → Ω → ℝ}







theorem lo_posterior_limit (hβ : IsBridge β μ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Continuous fun t : I => P.real (Iic (t : ℝ))) {a : ℝ} (Q₀ : Measure ℝ)
    [IsProbabilityMeasure Q₀] (ha : 0 < a) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), TendstoInDistribution
      (fun n : ℕ => cadlagPath measurable_id n ((polyaRule Q₀ ha).opinion n (samplePrefix n ω)))
      atTop (bridgePath hβ (continuous_featureLevel (f := id) P hP))
      (fun n : ℕ => stickLaw (a + n) (by positivity)
        ((polyaRule Q₀ ha).opinion n (samplePrefix n ω))) μ :=
  ae_tendstoInDistribution_posterior P hβ measurable_id hP Q₀ ha

end Lo

end CovarianceLoss.DistributionLimit
