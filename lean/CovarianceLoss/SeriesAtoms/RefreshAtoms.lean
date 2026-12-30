import CovarianceLoss.SeriesAtoms.LevyCriterion
import CovarianceLoss.SpectralCollapse.RefreshPath
import Mathlib.Probability.Independence.InfinitePi
















namespace CovarianceLoss.SeriesAtoms

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.SpectralCollapse
open scoped ENNReal Topology

section Atoms

variable {α β : Type*} {m₀ : MeasurableSpace α} {ν : Measure α} [IsFiniteMeasure ν]
  [MeasurableSpace β] [MeasurableSingletonClass β]

 
theorem exists_isGreatest_atom [Nonempty β] {f : α → β} (hf : Measurable f) :
    ∃ t, IsGreatest (Set.range fun s => ν {y | f y = s}) (ν {y | f y = t}) := by
  by_cases h : ∀ s, ν {y | f y = s} = 0
  · refine ⟨Classical.arbitrary β, ⟨_, rfl⟩, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (h s).le.trans zero_le
  · push Not at h
    obtain ⟨s₀, hs₀⟩ := h
    have hfin : {s | ν {y | f y = s₀} ≤ ν {y | f y = s}}.Finite :=
      Measure.finite_const_le_meas_of_disjoint_iUnion ν (pos_iff_ne_zero.2 hs₀)
        (fun s => hf (measurableSet_singleton s))
        (fun s t hst => Set.disjoint_left.2 fun y hy hy' => hst (hy.symm.trans hy'))
        (measure_ne_top _ _)
    obtain ⟨t, ht, hmax⟩ := Set.exists_max_image _ (fun s => ν {y | f y = s}) hfin
      ⟨s₀, (le_rfl : ν {y | f y = s₀} ≤ ν {y | f y = s₀})⟩
    refine ⟨t, ⟨t, rfl⟩, ?_⟩
    rintro _ ⟨s, rfl⟩
    rcases le_total (ν {y | f y = s₀}) (ν {y | f y = s}) with hs | hs
    · exact hmax s hs
    · exact hs.trans ht

end Atoms

section Independent

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*} [NormedAddCommGroup H]
  [MeasurableSpace H] [BorelSpace H] {X : ℕ → Ω → H}



theorem tsum_measure_ne_eq_top [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (X i)) {r : ℝ≥0∞}
    (hr : r < 1) (hatom : ∀ i x, μ {ω | X i ω = x} ≤ r) (b : ℕ → H) :
    ∑' i, μ {ω | X i ω ≠ b i} = ∞ := by
  have h1 (i : ℕ) : 1 - r ≤ μ {ω | X i ω ≠ b i} := by
    have h2 : μ {ω | X i ω ≠ b i} = 1 - μ {ω | X i ω = b i} :=
      prob_compl_eq_one_sub (hm i (measurableSet_singleton (b i)))
    rw [h2]
    exact tsub_le_tsub_left (hatom i (b i)) 1
  exact top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero (tsub_pos_of_lt hr).ne').symm.le.trans
    (tsum_le_tsum h1))



theorem measure_eq_zero_of_atom_le [SecondCountableTopology H] [CompleteSpace H] {S : Ω → H}
    (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hS : ∀ᵐ ω ∂μ, Tendsto (fun m => ∑ i ∈ range m, X i ω) atTop (𝓝 (S ω))) {r : ℝ≥0∞} (hr : r < 1)
    (hatom : ∀ i x, μ {ω | X i ω = x} ≤ r) (s : H) : μ {ω | S ω = s} = 0 := by
  have hP : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  exact measure_eq_zero_of_tsum_eq_top hm hX hS (tsum_measure_ne_eq_top hm hr hatom) s

end Independent

section Refresh

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}
  {a c : ℝ}



theorem exists_isGreatest_atom_refresh (ha : 0 < a) (hc0 : c ≠ 0) (hc : c ≤ 1) (hf : Measurable f)
    (hv : Var[f; P] ≠ 0) :
    ∃ r < 1, IsGreatest (Set.range fun t => P {y | f y = t}) r ∧
      ∀ i, IsGreatest (Set.range fun t => P {y | refreshWeight a c i * f y = t}) r := by
  obtain ⟨t, ht⟩ := exists_isGreatest_atom (ν := P) hf
  refine ⟨P {y | f y = t}, lt_of_le_of_ne prob_le_one fun h => hv ?_, ht, fun i => ?_⟩
  · have h1 : f =ᵐ[P] fun _ => t :=
      (prob_compl_eq_zero_iff (hf (measurableSet_singleton t))).2 h
    rw [variance_congr h1, variance_eq_integral aemeasurable_const]
    simp
  · have h1 : (Set.range fun t => P {y | refreshWeight a c i * f y = t}) =
        Set.range fun t => P {y | f y = t} := by
      have h2 := refreshWeight_ne_zero ha hc0 hc i
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨s, rfl⟩
        refine ⟨s / refreshWeight a c i, ?_⟩
        simp only [eq_div_iff h2, mul_comm]
      · rintro _ ⟨s, rfl⟩
        refine ⟨refreshWeight a c i * s, ?_⟩
        simp only [mul_right_inj' h2]
    rw [h1]
    exact ht



theorem tsum_measure_refresh_ne_eq_top (ha : 0 < a) (hc0 : c ≠ 0) (hc : c ≤ 1) (hf : Measurable f)
    (hv : Var[f; P] ≠ 0) (b : ℕ → ℝ) :
    ∑' i, (Measure.infinitePi fun _ : ℕ => P) {ω | refreshWeight a c i * f (ω i) ≠ b i} = ∞ := by
  obtain ⟨r, hr, -, hatom⟩ := exists_isGreatest_atom_refresh (P := P) ha hc0 hc hf hv
  have hm (i : ℕ) : Measurable fun ω : ℕ → E => refreshWeight a c i * f (ω i) :=
    (hf.comp (measurable_pi_apply i)).const_mul _
  refine tsum_measure_ne_eq_top hm hr (fun i x => ?_) b
  have h1 : MeasurableSet {y | refreshWeight a c i * f y = x} :=
    (hf.const_mul (refreshWeight a c i)) (measurableSet_singleton x)
  have h2 : (Measure.infinitePi fun _ : ℕ => P) {ω | refreshWeight a c i * f (ω i) = x} =
      P {y | refreshWeight a c i * f y = x} :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).measure_preimage h1.nullMeasurableSet
  rw [h2]
  exact (hatom i).2 ⟨x, rfl⟩



theorem measure_refreshPath_limit_eq_zero (ha : 0 < a) (hc0 : c ≠ 0) (hc : c ≤ 1)
    (hf : Measurable f) (hv : Var[f; P] ≠ 0) (y₀ : ℝ) {S : (ℕ → E) → ℝ}
    (hS : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => refreshPath a c y₀ f n ω / decay a c n) atTop (𝓝 (S ω))) (z : ℝ) :
    (Measure.infinitePi fun _ : ℕ => P) {ω | S ω = z} = 0 := by
  have hX : iIndepFun (fun i (ω : ℕ → E) => refreshWeight a c i * f (ω i))
      (Measure.infinitePi fun _ : ℕ => P) :=
    iIndepFun_infinitePi (X := fun i y => refreshWeight a c i * f y) fun i =>
      hf.const_mul _
  have hm (i : ℕ) : Measurable fun ω : ℕ → E => refreshWeight a c i * f (ω i) :=
    (hf.comp (measurable_pi_apply i)).const_mul _
  have h1 := measure_eq_zero_of_tsum_eq_top (S := fun ω => S ω - y₀) hm hX ?_
    (tsum_measure_refresh_ne_eq_top ha hc0 hc hf hv) (z - y₀)
  · simpa only [sub_left_inj] using h1
  · filter_upwards [hS] with ω h2
    refine (h2.sub_const y₀).congr fun n => ?_
    rw [refreshPath, mul_div_cancel_left₀ _ (decay_pos ha hc n).ne', add_sub_cancel_left]

end Refresh

end CovarianceLoss.SeriesAtoms
