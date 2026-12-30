import CovarianceLoss.GaussianInterval.CellLimits
import CovarianceLoss.GaussianInterval.UrnVariation
import CovarianceLoss.SparseBarriers.ClockInterpolation
import CovarianceLoss.SparseBarriers.VaryingMap

namespace CovarianceLoss.SparseBarriers

open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open CovarianceLoss.GaussianInterval.HarmonicRule (embeddedUrn abs_le_one_of_sq_eq_one polyaRule)
open MeasureTheory ProbabilityTheory Set Filter unitInterval
open scoped NNReal Topology

universe u

theorem aemeasurable_joinClock {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : ℝ} (hs : 0 < s) {X : ℕ → Ω → ℝ} {L : Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hL : Measurable L)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (L ω))) :
    AEMeasurable (fun ω => joinClock hs (embedPath s (fun k => X k ω) (L ω))) μ := by
  let F (ω : Ω) := joinClock hs (embedPath s (fun k => X k ω) (L ω))
  obtain ⟨A, hA, hm, ha⟩ := h.exists_measurable_mem
  refine ⟨A.indicator F, ContinuousMap.measurable_iff_eval.mpr fun t => ?_, ?_⟩
  · have hp : Measurable (fun ω => polygon s (fun k => X k ω) (L ω) t) := by
      by_cases ht : t < 1
      · simp only [polygon, ite_eq_left ht, segment]
        exact (hX _).add (((hX _).sub (hX _)).const_mul _)
      · simp only [polygon, ite_eq_right ht]
        exact hL
    have he : (fun ω => (A.indicator F ω) t) =
        A.indicator (fun ω => polygon s (fun k => X k ω) (L ω) t) := by
      funext ω
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, indicator_of_mem hω]
        exact joinClock_embedPath hs (ha ω hω) t
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
        rfl
    rw [he]
    exact hp.indicator hm
  · filter_upwards [hA] with ω hω
    exact (indicator_of_mem hω F).symm

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {g : E → ℝ}

noncomputable def interpolatedUrn (g : E → ℝ) (n : ℕ) (x : Fin n → E) (p : ℕ → E) :
    C(I, ℝ) :=
  joinClock (s := a + n) (by positivity) (embeddedUrn Q₀ ha g n x p)

theorem aemeasurable_interpolatedUrn (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    (n : ℕ) (x : Fin n → E) :
    AEMeasurable (interpolatedUrn Q₀ ha g n x) (continuation ((polyaRule Q₀ ha).future n) x) := by
  have hB := abs_le_one_of_sq_eq_one hg1
  have hs : 0 < a + n := by positivity
  have h := ((polyaRule Q₀ ha).harmonicSteps n).harmonicPath hs.le hg hB x
  refine aemeasurable_joinClock hs (X := fun k p =>
    √n * (pathMean ((polyaRule Q₀ ha).future n) g x k p -
      (polyaRule Q₀ ha).predictiveMean g n x))
    (L := fun p => √n * (pathTerminal ((polyaRule Q₀ ha).future n) g x p -
      (polyaRule Q₀ ha).predictiveMean g n x)) (fun k => ?_) ?_ ?_
  · have hmk := (h.mean_adapted k).measurable.mono ((futureFiltration E x).le k) le_rfl
    exact (hmk.sub_const _).const_mul _
  · exact ((measurable_pathTerminal_right _ hg x).sub_const _).const_mul _
  · exact (((polyaRule Q₀ ha).harmonicSteps n).ae_tendsto_pathTerminal hs.le hg hB x).mono
      fun _ hp => tendsto_scaled hp n _

theorem ae_dist_interpolatedUrn_le (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    (n : ℕ) (x : Fin n → E) :
    ∀ᵐ p ∂(continuation ((polyaRule Q₀ ha).future n) x), ∀ t : I,
      dist (interpolatedUrn Q₀ ha g n x p t) (embeddedUrn Q₀ ha g n x p t) ≤
        2 * √n / (a + n + 1) := by
  have hB := abs_le_one_of_sq_eq_one hg1
  have hs : 0 < a + n := by positivity
  filter_upwards [((polyaRule Q₀ ha).harmonicSteps n).ae_tendsto_pathTerminal hs.le hg hB x]
    with p hp t
  have ht := tendsto_scaled hp n ((polyaRule Q₀ ha).predictiveMean g n x)
  unfold interpolatedUrn embeddedUrn urnPath
  rw [joinClock_embedPath hs ht]
  exact polygon_dist_le hs ht (by positivity)
    (fun k => HarmonicRule.abs_embeddedUrn_step_le Q₀ ha hg hg1 n x k p) t

theorem eventually_dist_interpolatedUrn_lt (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → E,
      ∀ᵐ p ∂(continuation ((polyaRule Q₀ ha).future n) x), ∀ t : I,
        dist (interpolatedUrn Q₀ ha g n x p t) (embeddedUrn Q₀ ha g n x p t) < ε := by
  have h := tendsto_const_mul_sqrt_div (a := a + 1) (by positivity) 2
  filter_upwards [h.eventually_lt_const hε] with n hn x
  rw [add_right_comm, ← mul_div_assoc] at hn
  exact (ae_dist_interpolatedUrn_le Q₀ ha hg hg1 n x).mono fun _ hp t => (hp t).trans_lt hn

theorem tendstoInDistribution_interpolatedUrn (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    {y : ℕ → Σ n, Fin n → E} (hN : Tendsto (fun j => (y j).1) atTop atTop)
    (hc : Tendsto (fun j => (polyaRule Q₀ ha).predictiveMean g (y j).1 (y j).2) atTop (𝓝 0))
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsNormalizedBrownian W P) :
    TendstoInDistribution (fun j => interpolatedUrn Q₀ ha g (y j).1 (y j).2) atTop
      (fun ω => (⟨(hW.unitPath √1 ω).toFun, hW.continuous_unitPath _ _⟩ : C(I, ℝ)))
      (fun j => continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2) P := by
  have hs (j : ℕ) : 0 < a + (y j).1 := by positivity
  have hs' : Tendsto (fun j => a + ((y j).1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp hN)
  exact tendstoInDistribution_of_ae_tendsto
    (HarmonicRule.tendstoInDistribution_embeddedUrn Q₀ ha hg hg1 hN hc hW)
    (f := fun j => joinClock (hs j))
    (fun j => aemeasurable_interpolatedUrn Q₀ ha hg hg1 _ _)
    (ContinuousMap.measurable_iff_eval.mpr fun t => hW.measurable_unitPath_apply _ t).aemeasurable
    (ae_of_all _ fun ω => tendsto_joinClock hs hs' (hW.continuous_unitPath _ ω))

end CovarianceLoss.SparseBarriers
