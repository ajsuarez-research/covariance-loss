import CovarianceLoss.ContinuationLimit.SimplexLimit
import CovarianceLoss.DirectPosterior.HarmonicOccupation
import CovarianceLoss.Intervention.StateUpdate
import CovarianceLoss.PersistentCoverage.TangentSpace
import CovarianceLoss.TraceClass.ExactLoss

















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Matrix
open CovarianceLoss.JointPath CovarianceLoss.CovarianceOrder CovarianceLoss.SpectralCollapse
open CovarianceLoss.PersistentCoverage CovarianceLoss.ContinuationLimit
open CovarianceLoss.DirectPosterior CovarianceLoss.HilbertCoupling
open scoped Topology ENNReal

universe u

variable {E : Type u} [Fintype E] [DecidableEq E]

namespace PersistentSmoother

variable (S : PersistentSmoother E) {a : ℝ}



theorem mul_state_le_state_snoc (ha : 0 < a) (q₀ : openSimplex E) (n : ℕ) (x : Fin n → E)
    (y j : E) :
    (1 - (a + n + 1)⁻¹) * (S.state ha q₀ n x : EuclideanSpace ℝ E) j ≤
      (S.state ha q₀ (n + 1) (Fin.snoc (α := fun _ => E) x y) : EuclideanSpace ℝ E) j := by
  let _ : MeasurableSpace E := ⊤
  have : MeasurableSingletonClass E := ⟨fun _ => trivial⟩
  have h := Intervention.le_real_opinion_snoc (S.rule ha q₀) ha.le n x y {j}
  rwa [← massVec_apply, ← massVec_apply, ← HarmonicRule.stateVec, ← HarmonicRule.stateVec,
    S.stateVec_rule, S.stateVec_rule] at h

 
theorem single_sub_mem_tangentSpace (q : openSimplex E) (y : E) :
    EuclideanSpace.single y (1 : ℝ) - (q : EuclideanSpace ℝ E) ∈ tangentSpace E := by
  rw [mem_tangentSpace]
  simp only [PiLp.sub_apply, Finset.sum_sub_distrib, q.2.2]
  simp

 
theorem row_sub_state (q : openSimplex E) (y : E) :
    S.row q y - q = toEuclideanCLM (n := E) (𝕜 := ℝ) (S.kernel q)ᵀ
      (EuclideanSpace.single y (1 : ℝ) - (q : EuclideanSpace ℝ E)) := by
  rw [map_sub]
  congr 1
  exact (WithLp.ofLp_injective 2 (S.invariant q)).symm



theorem step_eq_score (n : ℕ) (q : openSimplex E) (y : E) :
    S.step a n q y = (q : EuclideanSpace ℝ E) + (a + n + 1)⁻¹ •
      (tangentOp (S.kernel q)ᵀ ⟨_, single_sub_mem_tangentSpace q y⟩ : EuclideanSpace ℝ E) := by
  rw [coe_tangentOp_transpose (S.rowStochastic q), ← row_sub_state]
  rfl

section Continuation

variable [MeasurableSpace E] [MeasurableSingletonClass E] (ha : 0 < a) (q₀ : openSimplex E) (n : ℕ)
  (x : Fin n → E)

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
 
noncomputable def continuedState (k : ℕ) (y : ℕ → E) : EuclideanSpace ℝ E :=
  S.state ha q₀ (n + k) (Fin.append x (samplePrefix k y))

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
 
theorem norm_continuedState_le (k : ℕ) (y : ℕ → E) : ‖S.continuedState ha q₀ n x k y‖ ≤ 1 :=
  norm_openSimplex_le_one _

 
theorem featureMean_single :
    featureMean ((S.rule ha q₀).future n) (fun z => EuclideanSpace.single z (1 : ℝ)) x =
      S.continuedState ha q₀ n x := by
  funext k y
  exact integral_single_vecLaw _



theorem martingale_continuedState :
    Martingale (S.continuedState ha q₀ n x) (futureFiltration E x)
      (continuation ((S.rule ha q₀).future n) x) := by
  have : Nonempty E := nonempty_of_openSimplex q₀
  rw [← S.featureMean_single ha q₀ n x]
  exact (harmonic_isCid (S.rule ha q₀) (by positivity)).martingale_featureMean x
    StronglyMeasurable.of_discrete Integrable.of_finite

 
theorem exists_terminal_state :
    ∃ T : (ℕ → E) → EuclideanSpace ℝ E, StronglyMeasurable T ∧
      MemLp T 2 (continuation ((S.rule ha q₀).future n) x) ∧
      (∀ᵐ y ∂(continuation ((S.rule ha q₀).future n) x),
        Tendsto (fun k => S.continuedState ha q₀ n x k y) atTop (𝓝 (T y))) ∧
      Tendsto (fun k => ∫ y, ‖S.continuedState ha q₀ n x k y - T y‖ ^ 2
        ∂(continuation ((S.rule ha q₀).future n) x)) atTop (𝓝 0) := by
  have : Nonempty E := nonempty_of_openSimplex q₀
  have hΦ : StronglyMeasurable fun z : E => EuclideanSpace.single z (1 : ℝ) :=
    StronglyMeasurable.of_discrete
  have hi : MemLp (fun z : E => EuclideanSpace.single z (1 : ℝ)) 2 ((S.rule ha q₀).opinion n x) :=
    MemLp.of_discrete
  have he (k : ℕ) (y : ℕ → E) := congrFun (congrFun (S.featureMean_single ha q₀ n x) k) y
  refine ⟨(S.rule ha q₀).terminalFeature (fun z => EuclideanSpace.single z (1 : ℝ)) n x,
    (S.rule ha q₀).stronglyMeasurable_terminalFeature hΦ n x,
    TraceClass.memLp_terminalFeature (S.rule ha q₀) ha n x hΦ hi, ?_, ?_⟩
  · filter_upwards [(S.rule ha q₀).tendsto_terminalFeature ha n x hΦ
      (hi.integrable one_le_two)] with y hy
    exact hy.congr fun k => he k y
  · refine (TraceClass.tendsto_integral_norm_sq_pathMeanOf_sub (S.rule ha q₀) ha n x hΦ hi).congr
      fun k => integral_congr_ae (ae_of_all _ fun y => ?_)
    exact congrArg (fun v => ‖v - _‖ ^ 2) (he k y)

end Continuation

end PersistentSmoother



theorem range_probabilityCovariance {p : E → ℝ} (hp0 : ∀ i, 0 < p i) (hp : ∑ i, p i = 1) :
    LinearMap.range
      (toEuclideanCLM (n := E) (𝕜 := ℝ) (probabilityCovariance p)).toLinearMap =
        tangentSpace E := by
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨v, rfl⟩
    rw [mem_tangentSpace]
    have h1 : simplexOnes E ⬝ᵥ (probabilityCovariance p *ᵥ v.ofLp) = 0 := by
      rw [dotProduct_mulVec, ones_vecMul_probabilityCovariance hp, zero_dotProduct]
    simpa [simplexOnes, dotProduct] using h1
  · rw [mem_tangentSpace] at hv
    refine ⟨WithLp.toLp 2 fun i => v i / p i, WithLp.ofLp_injective 2 ?_⟩
    change probabilityCovariance p *ᵥ (fun i => v i / p i) = v.ofLp
    have h1 : p ⬝ᵥ (fun i => v i / p i) = 0 := by
      rw [← hv]
      exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (hp0 i).ne'
    rw [probabilityCovariance, sub_mulVec, vecMulVec_mulVec, h1]
    ext i
    simp [mulVec_diagonal, mul_div_cancel₀ _ (hp0 i).ne']

end CovarianceLoss.GaussianInterval
