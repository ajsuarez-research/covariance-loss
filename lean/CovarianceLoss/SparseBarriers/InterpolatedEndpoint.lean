import CovarianceLoss.SparseBarriers.BarrierLimit
import CovarianceLoss.SparseBarriers.UrnInterpolation

namespace CovarianceLoss.SparseBarriers

open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open CovarianceLoss.GaussianInterval.HarmonicRule (embeddedUrn abs_le_one_of_sq_eq_one polyaRule)
open MeasureTheory ProbabilityTheory Set Filter unitInterval
open scoped NNReal Topology

universe u

variable {K : Set ℝ}

noncomputable def clockEndpoint (K : Set ℝ) (c s : ℝ) (w : C(I, ℝ)) : ℝ :=
  barrierValue K c s (fun k => w (clockPoint s k)) (w 1)

theorem measurable_clockEndpoint (hK : IsClosed K) (c s : ℝ) :
    Measurable (clockEndpoint K c s) :=
  measurable_barrierValue (Ω := C(I, ℝ)) hK c s (X := fun k w => w (clockPoint s k))
    (Θ := fun w => w 1) (fun _ => ContinuousMap.measurable_eval _) (ContinuousMap.measurable_eval _)

private def toSkorokhod (w : C(I, ℝ)) : SkorokhodSpace := ⟨w, w.continuous.isCadlag⟩

private theorem continuous_toSkorokhod : Continuous toSkorokhod := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  exact SkorokhodSpace.tendsto_of_tendstoUniformly (F := toSkorokhod) (f := toSkorokhod w)
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp (show Tendsto (fun z => z) (𝓝 w) (𝓝 w) from
      tendsto_id))

private theorem tendsto_clockEndpoint {s : ℕ → ℝ} {c b : ℝ} {w : C(I, ℝ)}
    (h : Tendsto (fun p : ℕ × SkorokhodSpace => pathBarrierValue K c (s p.1) p.2)
      (atTop ×ˢ 𝓝 (toSkorokhod w)) (𝓝 b)) :
    Tendsto (fun p : ℕ × C(I, ℝ) => clockEndpoint K c (s p.1) p.2)
      (atTop ×ˢ 𝓝 w) (𝓝 b) := by
  have ht : Tendsto (fun p : ℕ × C(I, ℝ) => (p.1, toSkorokhod p.2))
      (atTop ×ˢ 𝓝 w) (atTop ×ˢ 𝓝 (toSkorokhod w)) :=
    tendsto_fst.prodMk ((continuous_toSkorokhod.tendsto w).comp tendsto_snd)
  have he : (fun p : ℕ × C(I, ℝ) => clockEndpoint K c (s p.1) p.2) =
      (fun p : ℕ × SkorokhodSpace => pathBarrierValue K c (s p.1) p.2) ∘
        (fun p : ℕ × C(I, ℝ) => (p.1, toSkorokhod p.2)) := by
    funext p
    simp only [Function.comp_apply, clockEndpoint, pathBarrierValue, toSkorokhod]
  rw [he]
  exact h.comp ht

theorem ae_tendsto_clockEndpoint (hK : IsClosed K) {c : ℝ≥0} (hc1 : c ≤ 1)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsNormalizedBrownian W P) :
    ∀ᵐ ω ∂P, Tendsto (fun q : ℕ × C(I, ℝ) => clockEndpoint K c (s q.1) q.2)
      (atTop ×ˢ 𝓝 (⟨(hW.unitPath √1 ω).toFun, hW.continuous_unitPath _ _⟩ : C(I, ℝ)))
      (𝓝 (hitValue c K fun t => W t ω)) := by
  filter_upwards [ae_tendsto_pathBarrierValue hK hc1 hs hW] with ω hω
  apply tendsto_clockEndpoint
  exact hω

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {g : E → ℝ}

theorem ae_clockEndpoint_interpolatedUrn (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    (c : ℝ) (n : ℕ) (x : Fin n → E) :
    ∀ᵐ p ∂(continuation ((polyaRule Q₀ ha).future n) x),
      clockEndpoint K c (a + n) (interpolatedUrn Q₀ ha g n x p) =
        barrierDisplacement (polyaRule Q₀ ha) g c K x p := by
  have hs : 0 < a + n := by positivity
  filter_upwards [((polyaRule Q₀ ha).harmonicSteps n).ae_tendsto_pathTerminal hs.le hg
    (abs_le_one_of_sq_eq_one hg1) x,
    ae_pathBarrierValue_embeddedUrn (K := K) Q₀ ha hg hg1 c n x] with p hp he
  have ht := tendsto_scaled hp n ((polyaRule Q₀ ha).predictiveMean g n x)
  rw [← he, clockEndpoint, pathBarrierValue, interpolatedUrn]
  simp only [joinClock_apply]
  rw [embeddedUrn, urnPath, joinClock_embedPath hs ht, polygon_one, embedPath_one hs ht]

omit [Nonempty E] in
theorem barrier_overshoot_le (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    {c : ℝ} {n : ℕ} (x : Fin n → E) (p : ℕ → E)
    (h : ∃ k, Meets K c (a + n) (scaledPath (polyaRule Q₀ ha) g x p) k) :
    ∃ z ∈ K, dist (barrierDisplacement (polyaRule Q₀ ha) g c K x p) z ≤
      2 * √n / (a + n + 1) := by
  classical
  obtain ⟨z, hz, hzK⟩ := (Nat.find_spec h).2
  refine ⟨z, hzK, ?_⟩
  rw [barrierDisplacement, barrierValue, dite_eq_left h]
  refine (Real.dist_le_of_mem_uIcc right_mem_uIcc hz).trans ?_
  rw [dist_comm, Real.dist_eq]
  exact HarmonicRule.abs_embeddedUrn_step_le Q₀ ha hg hg1 n x _ p

theorem tendstoInDistribution_clockEndpoint (hg : Measurable g) (hg1 : ∀ x, g x ^ 2 = 1)
    (hK : IsClosed K) {c : ℝ≥0} (hc1 : c ≤ 1) {y : ℕ → Σ n, Fin n → E}
    (hN : Tendsto (fun j => (y j).1) atTop atTop)
    (hc : Tendsto (fun j => (polyaRule Q₀ ha).predictiveMean g (y j).1 (y j).2) atTop (𝓝 0))
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsNormalizedBrownian W P) :
    TendstoInDistribution
      (fun j p => clockEndpoint K c (a + (y j).1)
        (interpolatedUrn Q₀ ha g (y j).1 (y j).2 p)) atTop
      (fun ω => hitValue c K fun t => W t ω)
      (fun j => continuation ((polyaRule Q₀ ha).future (y j).1) (y j).2) P := by
  have hs : Tendsto (fun j => a + ((y j).1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp hN)
  refine tendstoInDistribution_of_ae_tendsto
    (tendstoInDistribution_interpolatedUrn Q₀ ha hg hg1 hN hc hW)
    (f := fun j => clockEndpoint K c (a + (y j).1))
    (fun j => (measurable_clockEndpoint hK _ _).comp_aemeasurable
      (aemeasurable_interpolatedUrn Q₀ ha hg hg1 _ _))
    (measurable_hitValue hW hK hc1).aemeasurable ?_
  exact ae_tendsto_clockEndpoint hK hc1 hs hW

end CovarianceLoss.SparseBarriers
