import CovarianceLoss.ContinuationPrefix
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Analysis.Normed.Group.Tannery

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval

variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

theorem indicator_mass_series (P : Measure E) [IsProbabilityMeasure P] {A : Set E}
    (hA : MeasurableSet A) :
    Summable (A.indicator (fun x ↦ P.real {x})) ∧
      (∑' x, A.indicator (fun i ↦ P.real {i}) x) = P.real A := by
  let f := A.indicator (fun x ↦ P {x})
  have he : (∑' x, f x) = P A := P.tsum_indicator_apply_singleton A hA
  have hf (x : E) : f x ≠ ∞ := (Set.indicator_le_self A _ x).trans_lt
    (measure_lt_top P {x}) |>.ne
  have hg : A.indicator (fun x ↦ P.real {x}) = fun x ↦ (f x).toReal := by
    funext x
    by_cases h : x ∈ A <;> simp [h, f, measureReal_def]
  rw [hg, ← ENNReal.tsum_toReal_eq hf, he]
  exact ⟨ENNReal.summable_toReal (he ▸ measure_ne_top P A), rfl⟩

theorem half_tvDist_eq_tsum (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDist P Q / 2 = ∑' x, max (Q.real {x} - P.real {x}) 0 := by
  obtain ⟨A, h⟩ := exists_isHahnDecomposition P Q
  have hm {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {s : Set E} {x : E} (hs : μ.restrict s ≤ ν.restrict s) (hx : x ∈ s) :
      μ.real {x} ≤ ν.real {x} := by
    apply ENNReal.toReal_mono (measure_ne_top ν {x})
    have he := hs {x}
    rwa [Measure.restrict_apply (measurableSet_singleton x),
      Measure.restrict_apply (measurableSet_singleton x),
      Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hx)] at he
  have he (x : E) : max (Q.real {x} - P.real {x}) 0 =
      A.indicator (fun i ↦ Q.real {i}) x - A.indicator (fun i ↦ P.real {i}) x := by
    by_cases hx : x ∈ A
    · rw [max_eq_left (sub_nonneg.mpr (hm h.le_on hx)),
        Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [max_eq_right (sub_nonpos.mpr (hm h.ge_on_compl (Set.mem_compl hx))),
        Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, sub_zero]
  obtain ⟨hp, hp'⟩ := indicator_mass_series P h.measurableSet
  obtain ⟨hq, hq'⟩ := indicator_mass_series Q h.measurableSet
  simp_rw [he]
  rw [hq.tsum_sub hp, hq', hp', h.tvDist_eq, measureReal_compl h.measurableSet,
    measureReal_compl h.measurableSet, probReal_univ, probReal_univ]
  ring

theorem tendsto_half_tvDist {P : ℕ → Measure E} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure E} [IsProbabilityMeasure Q]
    (h : ∀ x, Tendsto (fun n ↦ (P n).real {x}) atTop (𝓝 (Q.real {x}))) :
    Tendsto (fun n ↦ tvDist (P n) Q / 2) atTop (𝓝 0) := by
  have hs : Summable (fun x ↦ Q.real {x}) := by
    simpa using (indicator_mass_series Q MeasurableSet.univ).1
  simp_rw [half_tvDist_eq_tsum]
  have hab (x : E) : Tendsto (fun n ↦ max (Q.real {x} - (P n).real {x}) 0) atTop (𝓝 0) := by
    have he := ((tendsto_const_nhds (x := Q.real {x})).sub (h x)).max
      (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using he
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun n x ↦ max (Q.real {x} - (P n).real {x}) 0) (g := fun _ ↦ 0) hs hab
    (Eventually.of_forall fun n x ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ measureReal_nonneg) measureReal_nonneg)
  simpa using ht

theorem summable_excess (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Summable (fun x ↦ max (Q.real {x} - P.real {x}) 0) := by
  have hs : Summable (fun x ↦ Q.real {x}) := by
    simpa using (indicator_mass_series Q MeasurableSet.univ).1
  exact Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
    (fun _ ↦ max_le (sub_le_self _ measureReal_nonneg) measureReal_nonneg) hs

theorem tvDist_countable (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDist P Q = ∑' x, |P.real {x} - Q.real {x}| := by
  have he (x : E) : |P.real {x} - Q.real {x}| =
      max (Q.real {x} - P.real {x}) 0 + max (P.real {x} - Q.real {x}) 0 := by
    rcases le_total (P.real {x}) (Q.real {x}) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h), zero_add]
  simp_rw [he]
  rw [(summable_excess P Q).tsum_add (summable_excess Q P), ← half_tvDist_eq_tsum,
    ← half_tvDist_eq_tsum, tvDist_comm Q P]
  ring

theorem half_tvDist_greatest (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsGreatest {r : ℝ | ∃ A, MeasurableSet A ∧ |P.real A - Q.real A| = r} (tvDist P Q / 2) := by
  have hb (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
      {A : Set E} (hA : MeasurableSet A) : q.real A - p.real A ≤ tvDist p q / 2 := by
    obtain ⟨hp, hp'⟩ := indicator_mass_series p hA
    obtain ⟨hq, hq'⟩ := indicator_mass_series q hA
    rw [← hp', ← hq', ← hq.tsum_sub hp, half_tvDist_eq_tsum]
    refine (hq.sub hp).tsum_le_tsum ?_ (summable_excess p q)
    intro x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      exact le_max_left _ _
    · simp only [Set.indicator_of_notMem hx, sub_zero]
      exact le_max_right _ _
  constructor
  · obtain ⟨A, h⟩ := exists_isHahnDecomposition P Q
    refine ⟨A, h.measurableSet, ?_⟩
    have he : tvDist P Q = 2 * (Q.real A - P.real A) := by
      rw [h.tvDist_eq, measureReal_compl h.measurableSet, measureReal_compl h.measurableSet,
        probReal_univ, probReal_univ]
      ring
    rw [abs_of_nonpos (by linarith [tvDist_nonneg (μ := P) (ν := Q)])]
    linarith
  · rintro _ ⟨A, hA, rfl⟩
    rw [abs_le]
    constructor
    · linarith [hb P Q hA]
    · rw [tvDist_comm]
      exact hb Q P hA

section Continuation

variable {X : Type*} [MeasurableSpace X] [Countable X] [StandardBorelSpace X] [Nonempty X]
  [TopologicalSpace X] [PolishSpace X] [BorelSpace X] {a : ℝ} (R : HarmonicRule X a) (ha : 0 < a)

include ha in
theorem HarmonicRule.occupation_tv (n : ℕ) (x : Fin n → X) :
    ∀ᵐ y ∂continuation (R.future n) x,
      let q := (R.occupation (joinedPath x y) : Measure X)
      Tendsto (fun k ↦ tvDist (empiricalProbability k (joinedPath x y) : Measure X) q / 2)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ tvDist (R.future n k (withStart x k y)) q / 2) atTop (𝓝 0) := by
  have h := ae_all_iff.mpr fun z : X ↦ R.ae_posteriorMean_mass ha n x (measurableSet_singleton z)
  filter_upwards [R.occupation_eq_posteriorMean ha n x, h] with y he hy
  dsimp only
  rw [he]
  exact ⟨tendsto_half_tvDist fun z ↦ (hy z).2, tendsto_half_tvDist fun z ↦ (hy z).1⟩

end Continuation

end CovarianceLoss.GaussianInterval
