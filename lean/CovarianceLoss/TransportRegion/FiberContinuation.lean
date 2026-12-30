import CovarianceLoss.TransportRegion.Collinear
import CovarianceLoss.TransportRegion.DelayedCell
import CovarianceLoss.TransportRegion.FiberKernel
import CovarianceLoss.TransportRegion.RegressionIdentity





























open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling CovarianceLoss.TraceClass
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} {κ : Kernel E E} {n : ℕ} {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {Φ : E → H}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty




theorem ContinuesWith.ae_centeredTerminal_mem (hκ : ContinuesWith R n κ) (ha : 0 < a)
    (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
    (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (hmean : ∀ e, (∫ z, Φ z ∂κ e) - ∫ z, Φ z ∂R.opinion n x ∈ K) :
    ∀ᵐ ω ∂R.jointLaw ha n x, centeredTerminal R ha Φ n x ω ∈ K := by
  have hint : Integrable Φ (R.opinion n x) := hi.integrable (by norm_num)
  have hstep : ∀ᵐ y ∂continuation (R.future n) x, ∀ k, Kᗮ.starProjection
      ((∫ z, Φ z ∂R.future n k (withStart x k y)) - ∫ z, Φ z ∂R.opinion n x) = 0 := by
    refine ae_all_iff.2 fun k ↦ ?_
    filter_upwards [ae_history_memLp R ha n x hΦ hi k] with y hy
    have hinv := hκ.comp_future k (withStart x k y)
    have : IsMarkovKernel κ := by
      rw [← hκ k (withStart x k y)]
      infer_instance
    have hT : Integrable (fun e ↦ ∫ z, Φ z ∂κ e) (R.future n k (withStart x k y)) :=
      (invariant_variance hinv hy).1.integrable (by norm_num)
    have hsub : Integrable (fun e ↦ (∫ z, Φ z ∂κ e) - ∫ z, Φ z ∂R.opinion n x)
        (R.future n k (withStart x k y)) := hT.sub (integrable_const _)
    have h1 : (∫ z, Φ z ∂R.future n k (withStart x k y)) - ∫ z, Φ z ∂R.opinion n x =
        ∫ e, ((∫ z, Φ z ∂κ e) - ∫ z, Φ z ∂R.opinion n x) ∂R.future n k (withStart x k y) := by
      rw [integral_sub hT (integrable_const _), integral_const, probReal_univ, one_smul,
        invariant_average hinv (hy.integrable (by norm_num))]
    rw [h1, ← Kᗮ.starProjection.integral_comp_comm hsub]
    simp only [Submodule.starProjection_orthogonal_apply_eq_zero (hmean _), integral_zero]
  have hC : ∀ᵐ y ∂continuation (R.future n) x,
      R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x ∈ K := by
    filter_upwards [hstep, R.tendsto_terminalFeature ha n x hΦ hint] with y hy hl
    have h2 : Tendsto (fun k ↦ Kᗮ.starProjection
        ((∫ z, Φ z ∂R.future n k (withStart x k y)) - ∫ z, Φ z ∂R.opinion n x)) atTop
        (𝓝 (Kᗮ.starProjection (R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x))) :=
      (Kᗮ.starProjection.continuous.tendsto _).comp (hl.sub_const _)
    simp only [hy] at h2
    have h3 := (Submodule.starProjection_apply_eq_zero_iff Kᗮ).1
      (tendsto_nhds_unique h2 tendsto_const_nhds)
    rwa [Submodule.orthogonal_orthogonal] at h3
  rw [← R.jointLaw_observations ha n x] at hC
  filter_upwards [centeredTerminal_ae_eq R ha n x hΦ hi,
    ae_of_ae_map measurable_observations.aemeasurable hC] with ω h1 h2
  rw [h1]
  exact h2





theorem ContinuesWith.ae_sub_centeredTerminal_mem_orthogonal (hκ : ContinuesWith R n κ)
    (ha : 0 < a) (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
    (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (hrow : ∀ e, ∀ g ∈ K, featureVariance (κ e) (fun y ↦ ⟪g, Φ y⟫) = 0) :
    ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω ∈ Kᗮ := by
  have : IsMarkovKernel κ := by
    rw [← hκ 0 (start x)]
    infer_instance
  have hW : MemLp (fun ω ↦ centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω) 2
      (R.jointLaw ha n x) :=
    (memLp_centeredInitial R ha n x hi).sub (memLp_centeredTerminal R ha n x hi)
  have hΘ := TraceClass.memLp_terminalFeature R ha n x hΦ hi
  refine ae_mem_orthogonal K fun g hg ↦ ?_
  have hterm (k : ℕ) : TraceClass.coeff g g (((a + n + k + 1) * (a + n + k + 2))⁻¹ •
      ∫ y, TraceClass.pathDeficit R n x Φ k y ∂continuation (R.future n) x) = 0 := by
    rw [map_smul, ← (TraceClass.coeff g g).integral_comp_comm
      (integrable_pathDeficit R ha n x hΦ hi k), smul_eq_mul]
    refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae ?_)
    filter_upwards [ae_history_memLp R ha n x hΦ hi k] with y hy
    have hinv := hκ.comp_future k (withStart x k y)
    change TraceClass.coeff g g (TraceClass.pathDeficit R n x Φ k y) = 0
    rw [coeff_apply, TraceClass.pathDeficit, hκ k (withStart x k y), coe_deficit hinv hy,
      kernelDeficit_diagonal hinv hy g, kernelLoss]
    simp only [hrow _ g hg, integral_zero]
  have hsum := (TraceClass.coeff g g).hasSum (hasSum_expected_deficit R ha n x hΦ hi)
  simp only [hterm] at hsum
  have hD := hsum.unique hasSum_zero
  rw [coeff_apply, map_sub, map_smul, coe_covariance hi, coe_covariance hΘ,
    ← residual_covariance R ha n x hΦ hi, covarianceOperator_map_inner hW] at hD
  have hg2 : MemLp (fun ω ↦ ⟪g, centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω⟫) 2
      (R.jointLaw ha n x) := hW.const_inner g
  have hint : Integrable (fun ω ↦ ⟪g, centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω⟫ *
      ⟪g, centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω⟫) (R.jointLaw ha n x) :=
    hg2.integrable_mul hg2
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ mul_self_nonneg _) hint).1 hD]
    with ω hω
  exact mul_self_eq_zero.1 hω




theorem ContinuesWith.centeredTerminal_eq_starProjection (hκ : ContinuesWith R n κ) (ha : 0 < a)
    (x : Fin n → E) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x))
    (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (hrow : ∀ e, ∀ᵐ y ∂κ e, K.starProjection (Φ y - ∫ z, Φ z ∂R.opinion n x) =
      (∫ z, Φ z ∂κ e) - ∫ z, Φ z ∂R.opinion n x) :
    ∀ᵐ ω ∂R.jointLaw ha n x,
      centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω) := by
  have hm : IsMarkovKernel κ := by
    rw [← hκ 0 (start x)]
    infer_instance
  have hmean (e : E) : (∫ z, Φ z ∂κ e) - ∫ z, Φ z ∂R.opinion n x ∈ K := by
    obtain ⟨y, hy⟩ := (hrow e).exists
    rw [← hy]
    exact K.starProjection_apply_mem _
  have hvar (e : E) (g : H) (hg : g ∈ K) : featureVariance (κ e) (fun y ↦ ⟪g, Φ y⟫) = 0 := by
    have hc : ∀ᵐ y ∂κ e, ⟪g, Φ y⟫ = ⟪g, ∫ z, Φ z ∂κ e⟫ := by
      filter_upwards [hrow e] with y hy
      have h1 : ⟪g, Φ y - ∫ z, Φ z ∂R.opinion n x⟫ =
          ⟪g, (∫ z, Φ z ∂κ e) - ∫ z, Φ z ∂R.opinion n x⟫ := by
        rw [← hy, ← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.2 hg]
      rw [inner_sub_right, inner_sub_right] at h1
      linarith
    have h1 : ∫ y, ⟪g, Φ y⟫ ∂κ e = ⟪g, ∫ z, Φ z ∂κ e⟫ := by
      rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
    have h2 : ∫ y, ‖⟪g, Φ y⟫‖ ^ 2 ∂κ e = ‖⟪g, ∫ z, Φ z ∂κ e⟫‖ ^ 2 := by
      have hc2 : ∀ᵐ y ∂κ e, ‖⟪g, Φ y⟫‖ ^ 2 = ‖⟪g, ∫ z, Φ z ∂κ e⟫‖ ^ 2 := by
        filter_upwards [hc] with y hy
        rw [hy]
      rw [integral_congr_ae hc2, integral_const, probReal_univ, one_smul]
    rw [featureVariance, h2, h1, sub_self]
  filter_upwards [hκ.ae_centeredTerminal_mem ha x hΦ hi K hmean,
    hκ.ae_sub_centeredTerminal_mem_orthogonal ha x hΦ hi K hvar] with ω h1 h2
  have h3 : K.starProjection (centeredInitial R Φ n x ω - centeredTerminal R ha Φ n x ω) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff K).2 h2
  rw [map_sub, sub_eq_zero, Submodule.starProjection_eq_self_iff.2 h1] at h3
  exact h3.symm






theorem exists_rule_of_regression_projection (ha : 0 < a) (n : ℕ) {q : Measure E}
    [IsProbabilityMeasure q] (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) (K : Submodule ℝ H)
    [K.HasOrthogonalProjection]
    (hreg : q[fun e ↦ Φ e - ∫ z, Φ z ∂q |
        MeasurableSpace.comap (fun e ↦ K.starProjection (Φ e - ∫ z, Φ z ∂q)) inferInstance]
      =ᵐ[q] fun e ↦ K.starProjection (Φ e - ∫ z, Φ z ∂q)) :
    ∃ R : HarmonicRule E a, ∀ x : Fin n → E, R.opinion n x = q ∧
      (∀ᵐ ω ∂R.jointLaw ha n x,
        centeredTerminal R ha Φ n x ω = K.starProjection (centeredInitial R Φ n x ω)) ∧
      (let q' := R.opinion n x
       let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂q')
       let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
       let L' := (stickLaw (a + n) (by positivity) q').map
         (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
       let W := Real.sqrt (quadraticTransportSq L L').toReal
       W ^ 2 = R.featureLoss Φ n x) ∧
      R.featureLoss Φ n x =
        n / (a + n + 1) * ∫ e, ‖Kᗮ.starProjection (Φ e - ∫ z, Φ z ∂q)‖ ^ 2 ∂q := by
  obtain ⟨κ, hκm, hκ, hmem, hrow⟩ := exists_isCellKernel_of_condExp_eq
    (Z := fun e ↦ Φ e - ∫ z, Φ z ∂q) (T := fun e ↦ K.starProjection (Φ e - ∫ z, Φ z ∂q))
    (hΦ.sub stronglyMeasurable_const) (hi.sub (memLp_const _))
    (K.starProjection.measurable.comp (hΦ.measurable.sub measurable_const)) hreg
  refine ⟨delayedCell ha hκ n, fun x ↦ ?_⟩
  have hq : (delayedCell ha hκ n).opinion n x = q := delayedCell_opinion ha hκ n x
  have hi' : MemLp Φ 2 ((delayedCell ha hκ n).opinion n x) := by rwa [hq]
  have hcont : ContinuesWith (delayedCell ha hκ n) n κ := delayedCell_futureSmoothing ha hκ n
  have hU : ∀ᵐ ω ∂(delayedCell ha hκ n).jointLaw ha n x,
      centeredTerminal (delayedCell ha hκ n) ha Φ n x ω =
        K.starProjection (centeredInitial (delayedCell ha hκ n) Φ n x ω) := by
    refine hcont.centeredTerminal_eq_starProjection ha x hΦ hi' K fun e ↦ ?_
    rw [hq]
    have hint : Integrable Φ (κ e) := by
      have h := ((hmem e).integrable (by norm_num)).add (integrable_const (∫ z, Φ z ∂q))
      exact h.congr (Eventually.of_forall fun y ↦ sub_add_cancel _ _)
    filter_upwards [hrow e] with y hy
    rw [hy, integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  refine ⟨hq, hU, lower_boundary_of_projection (delayedCell ha hκ n) ha n x hΦ hi' K hU, ?_⟩
  rw [featureLoss_eq_of_projection (delayedCell ha hκ n) ha n x hΦ hi' K hU,
    featureVariance_comp_eq _ hi', hq]






theorem lower_edge_fraction_iff (ha : 0 < a) (hn : 1 ≤ n) {q : Measure E}
    [IsProbabilityMeasure q] (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q)
    (hpos : 0 < featureVariance q Φ) (z : ℝ) :
    (∃ (R : HarmonicRule E a) (x : Fin n → E), R.opinion n x = q ∧
      (let q' := R.opinion n x
       let F := fun u : H ↦ Real.sqrt n • (u - ∫ y, Φ y ∂q')
       let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
       let L' := (stickLaw (a + n) (by positivity) q').map
         (F ∘ fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E))
       let W := Real.sqrt (quadraticTransportSq L L').toReal
       W ^ 2 = R.featureLoss Φ n x) ∧
      R.featureLoss Φ n x = z * (n / (a + n + 1) * featureVariance q Φ)) ↔
    ∃ (K : Submodule ℝ H) (_ : K.HasOrthogonalProjection),
      q[fun e ↦ Φ e - ∫ y, Φ y ∂q |
          MeasurableSpace.comap (fun e ↦ K.starProjection (Φ e - ∫ y, Φ y ∂q)) inferInstance]
        =ᵐ[q] (fun e ↦ K.starProjection (Φ e - ∫ y, Φ y ∂q)) ∧
      z = (∫ e, ‖Kᗮ.starProjection (Φ e - ∫ y, Φ y ∂q)‖ ^ 2 ∂q) /
        ∫ e, ‖Φ e - ∫ y, Φ y ∂q‖ ^ 2 ∂q := by
  have hc : (0 : ℝ) < n / (a + n + 1) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hv : featureVariance q Φ = ∫ e, ‖Φ e - ∫ y, Φ y ∂q‖ ^ 2 ∂q := featureVariance_eq hi
  constructor
  · rintro ⟨R, x, rfl, hW, hz⟩
    obtain ⟨K, hK, hreg, hloss⟩ :=
      exists_regression_projection_of_equality_of_memLp R ha n hn x hΦ hi hW
    refine ⟨K, hK, hreg, ?_⟩
    rw [← hv, eq_div_iff hpos.ne']
    have h := hz.symm.trans hloss
    have h2 : n / (a + n + 1) * (z * featureVariance (R.opinion n x) Φ) = n / (a + n + 1) *
        ∫ e, ‖Kᗮ.starProjection (Φ e - ∫ y, Φ y ∂R.opinion n x)‖ ^ 2 ∂R.opinion n x := by
      rw [← h]
      ring
    exact mul_left_cancel₀ hc.ne' h2
  · rintro ⟨K, hK, hreg, hz⟩
    obtain ⟨R, hR⟩ := exists_rule_of_regression_projection (a := a) ha n hΦ hi K hreg
    obtain ⟨hq, -, hW, hloss⟩ := hR fun _ ↦ Classical.arbitrary E
    refine ⟨R, fun _ ↦ Classical.arbitrary E, hq, hW, ?_⟩
    have halg (c I V : ℝ) (hV : V ≠ 0) : c * I = I / V * (c * V) := by
      rw [div_mul_eq_mul_div, eq_div_iff hV]
      ring
    rw [hloss, hz, ← hv]
    exact halg _ _ _ hpos.ne'

end CovarianceLoss.TransportRegion
