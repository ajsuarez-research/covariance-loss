import CovarianceLoss.PersistentCoverage.AlmostSureRadius
import CovarianceLoss.PersistentCoverage.PrintedEllipsoid












namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Matrix ContinuousLinearMap
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit
open CovarianceLoss.PersistentCoverage
open scoped Topology ENNReal NNReal RealInnerProductSpace InnerProduct

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] [Nontrivial E] [MeasurableSpace E]
  [MeasurableSingletonClass E] (S : PersistentSmoother E) {p : openSimplex E} {a : ℝ} (ha : 0 < a)
  (q₀ : openSimplex E) (hcont : ContinuousAt S.kernel p)
  (hA : ∀ z : ℂ, IsTangentEigenvalue (S.kernel p) z → 1 / 2 < z.re)
  (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
    Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p))

include hcont hA hq





theorem ae_tendsto_ellipsoid_content
    {G : ∀ n, (Fin n → E) → tangentSpace E →L[ℝ] tangentSpace E}
    (hpd : ∀ n, 0 < n → ∀ x, IsPosDef (G n x))
    (hG : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => ‖G n (samplePrefix n ω) - continuationOp S p‖ₑ) atTop (𝓝 0))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      TendstoUniformly
        (fun n t => (formLaw (S.rule ha q₀) G n (samplePrefix n ω)).real (Set.Iic t))
        (fun t => (weightedChiSq fun _ : Fin (Fintype.card E - 1) => 1).real (Set.Iic t)) atTop ∧
      Tendsto (fun n => (continuation ((S.rule ha q₀).future n) (samplePrefix n ω)).real
        {y | terminalVec (S.rule ha q₀) n (samplePrefix n ω) y ∈
          tangentEllipsoid (S.rule ha q₀) G α n (samplePrefix n ω)}) atTop (𝓝 (1 - α)) := by
  have hm := nonempty_tangentIndex E
  filter_upwards [ae_tendsto_formLaw_of_path S ha q₀ hcont hA hq hpd,
    ae_tendsto_tangentQuantile S ha q₀ hcont hA hq hα hpd hG, hG] with ω h1 h2 h3
  have h4 : Tendsto (fun n => G n (samplePrefix n ω)) atTop (𝓝 (continuationOp S p)) := by
    have h5 := tendsto_iff_edist_tendsto_0
      (l := atTop) (f := fun n => G n (samplePrefix n ω)) (y := continuationOp S p)
    simp only [eDist_eq_eNorm_sub] at h5
    exact h5.2 h3
  have h5 := tendstoUniformly_real_Iic continuous_chiSq (h1 id tendsto_id h4)
  refine ⟨h5, ?_⟩
  simp only [content_eq_formLaw _ G ha]
  have h6 := h5.tendsto_comp continuous_chiSq.continuousAt h2
  rwa [(chiSq_bracket (m := Fin (Fintype.card E - 1)) hα (c := chiSqQuantile E α) rfl).1] at h6

 
theorem ae_tendsto_ellipsoid_content_plugin {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (continuation ((S.rule ha q₀).future n) (samplePrefix n ω)).real
        {y | terminalVec (S.rule ha q₀) n (samplePrefix n ω) y ∈
          tangentEllipsoid (S.rule ha q₀) (pluginOp S ha q₀) α n (samplePrefix n ω)}) atTop
            (𝓝 (1 - α)) :=
  (ae_tendsto_ellipsoid_content S ha q₀ hcont hA hq
    (fun _ hn x => isPosDef_pluginOp S ha q₀ hn x) (ae_tendsto_pluginOp S ha q₀ hcont hq) hα).mono
      fun _ h => h.2

end CovarianceLoss.PrintedSteps
