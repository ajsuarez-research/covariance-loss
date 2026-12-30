import CovarianceLoss.HorizonSplit
import CovarianceLoss.CompletionTransport

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

theorem terminal_projection_of_forecasts (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let Y := fun i ω ↦ ∫ y, Φ y ∂latentMeasure n i ω
    (∀ j, k ≤ j → ∀ A, MeasurableSet A →
      (fun ω ↦ (forecasts n (R.future n) (n + j) ω A).toReal) =ᵐ[μ]
        μ[fun ω ↦ (latentMeasure n k ω A).toReal | ℱ j]) →
    μ[Y 0 | ⨆ j, ℱ j] =ᵐ[μ] μ[Y k | ⨆ j, ℱ j] := by
  intro μ ℱ Y hset
  let X := fun j ω ↦ ∫ y, Φ y ∂forecasts n (R.future n) (n + j) ω
  obtain ⟨_, _, _, hQ, _, _, _⟩ := path_coupling (R.coupledStep_fst ha n)
    (R.coupledStep_snd ha n) (R.coupledStep_mean ha n) n x (R.latentKernel_mean ha n)
  have hm : Integrable Φ (latentMeasure n k ∘ₘ μ) := by
    rw [R.jointLaw_latent_mixture ha]
    exact hi.integrable (by norm_num)
  have he : ∀ᵐ ω ∂μ, ∀ j, k ≤ j → X j ω = μ[Y k | ℱ j] ω := by
    refine ae_all_iff.2 fun j ↦ ?_
    by_cases hj : k ≤ j
    · have h := feature_condExp (μ := μ) (M := latentMeasure n k)
        (Q := forecasts n (R.future n) (n + j)) (ℱ.le j) (hQ j) (hset j hj) hΦ hm
      exact h.mono fun _ hω _ ↦ hω
    · exact ae_of_all _ fun _ h ↦ (hj h).elim
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ X j ω) atTop (𝓝 (μ[Y 0 | ⨆ j, ℱ j] ω)) :=
    (R.jointLaw_hilbert ha n x hΦ hi).2.1
  filter_upwards [ht, he, tendsto_ae_condExp (μ := μ) ℱ (Y k)] with ω h₀ heq h₁
  exact tendsto_nhds_unique (h₀.congr' ((eventually_ge_atTop k).mono fun j hj ↦ heq j hj)) h₁

theorem completion_tail_cost_of_projection (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let Y := fun i ω ↦ ∫ y, Φ y ∂latentMeasure n i ω
    let Θ := μ[Y 0 | ⨆ j, ℱ j]
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
    let v := n / (a + n + 1) * featureVariance (R.opinion n x) Φ
    Θ =ᵐ[μ] μ[Y k | ⨆ j, ℱ j] →
    MemLp (F ∘ Θ) 2 μ ∧ MemLp (F ∘ Y k) 2 μ ∧
      (∫ ω, ‖F (Y k ω)‖ ^ 2 ∂μ) = v - R.prefixLoss Φ n x k ∧
      (∫ ω, ‖F (Θ ω)‖ ^ 2 ∂μ) = v - R.prefixLoss Φ n x k - R.suffixLoss Φ n x k ∧
      (∫ ω, ‖F (Θ ω) - F (Y k ω)‖ ^ 2 ∂μ) = R.suffixLoss Φ n x k ∧
      n * (∫ ω, ‖Θ ω - Y k ω‖ ^ 2 ∂μ) = R.suffixLoss Φ n x k := by
  intro μ ℱ Y Θ F v hp
  let c := ∫ z, Φ z ∂R.opinion n x
  have hY : MemLp (Y k) 2 μ := (R.jointLaw_completion_moments ha n x hi k).1
  have hΘ : MemLp Θ 2 μ := (hY.condExp (by norm_num)).ae_eq hp.symm
  have hT : (∫ ω, ‖F (Θ ω)‖ ^ 2 ∂μ) = v - R.prefixLoss Φ n x k - R.suffixLoss Φ n x k := by
    rw [sub_sub, ((R.prefixLoss_split ha n x hΦ hi).2 k).2.2, R.featureLoss_eq_joint ha hΦ n x]
    exact (R.jointLaw_hilbert ha n x hΦ hi).2.2.2.2.1
  have hK : (∫ ω, ‖F (Y k ω)‖ ^ 2 ∂μ) = v - R.prefixLoss Φ n x k :=
    (R.jointLaw_scaled_completion ha n x hΦ hi k).2.2.1
  have he : (∫ ω, ‖F (Θ ω) - F (Y k ω)‖ ^ 2 ∂μ) = R.suffixLoss Φ n x k :=
    (scaled_cost (iSup_le ℱ.le) hY hp c n).trans
      ((congrArg₂ (· - ·) hK hT).trans (sub_sub_cancel _ _))
  refine ⟨(hΘ.sub (memLp_const c)).const_smul _, (hY.sub (memLp_const c)).const_smul _,
    hK, hT, he, ?_⟩
  simp_rw [norm_sub_rev (Θ _) (Y k _)]
  exact (rescale_cost (μ := μ) Θ (Y k) c n).symm.trans he

theorem completion_tail_transport_of_projection (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let Y := fun i ω ↦ ∫ y, Φ y ∂latentMeasure n i ω
    let C := quadraticTransportSq (R.scaledFeatureLaw Φ n x : Measure H)
      (R.scaledCompletionLaw ha Φ n x k : Measure H)
    let W := Real.sqrt C.toReal
    let σ := Real.sqrt (n / (a + n + 1) * featureVariance (R.opinion n x) Φ -
      R.prefixLoss Φ n x k)
    μ[Y 0 | ⨆ j, ℱ j] =ᵐ[μ] μ[Y k | ⨆ j, ℱ j] →
    C ≠ ∞ ∧ W ^ 2 ≤ R.suffixLoss Φ n x k ∧
      R.suffixLoss Φ n x k ≤ 2 * σ * W - W ^ 2 := by
  intro μ ℱ Y C W σ hp
  let Θ := μ[Y 0 | ⨆ j, ℱ j]
  let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
  have hF : Measurable F := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  obtain ⟨hZ, hK, hv, hu, he, _⟩ := R.completion_tail_cost_of_projection ha n x hΦ hi k hp
  have hz : (R.scaledFeatureLaw Φ n x : Measure H) = μ.map (F ∘ Θ) :=
    R.terminalFeature_map ha n x hΦ hi hF
  have ht : (R.scaledCompletionLaw ha Φ n x k : Measure H) = μ.map (F ∘ Y k) :=
    R.scaledCompletionLaw_map ha n x hΦ k
  unfold W C
  rw [hz, ht]
  obtain ⟨hf, _, hb⟩ := quadraticTransportSq_bounds hZ hK
  refine ⟨hf, ?_, transport_loss_le hZ hK hu hv he⟩
  rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  exact hb.trans_eq he

end CovarianceLoss.GaussianInterval.HarmonicRule
