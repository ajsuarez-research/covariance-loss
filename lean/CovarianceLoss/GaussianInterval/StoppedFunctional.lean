import CovarianceLoss.GaussianInterval.BrownianCrossing
import CovarianceLoss.GaussianInterval.FunctionalLimit
import Mathlib.MeasureTheory.Measure.Portmanteau













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter unitInterval

open scoped ENNReal NNReal Topology

section Functional

variable {z : ℝ}

 
noncomputable def crossTime (z : ℝ) (f : SkorokhodSpace) : I :=
  sInf {t | z ≤ |f t|}

 
noncomputable def crossValue (z : ℝ) (f : SkorokhodSpace) : ℝ :=
  f (crossTime z f)

theorem crossTime_le {f : SkorokhodSpace} {t : I} (h : z ≤ |f t|) : crossTime z f ≤ t :=
  sInf_le h

theorem le_crossTime {f : SkorokhodSpace} {t : I} (h : ∀ u < t, |f u| < z) : t ≤ crossTime z f :=
  le_sInf fun u hu => le_of_not_gt fun hlt => (h u hlt).not_ge hu

theorem abs_lt_of_lt_crossTime {f : SkorokhodSpace} {t : I} (h : t < crossTime z f) : |f t| < z :=
  lt_of_not_ge fun h1 => h.not_ge (crossTime_le h1)

variable {ι : Type*} {p : Filter ι} {F : ι → SkorokhodSpace} {f : SkorokhodSpace}



theorem tendsto_crossTime (hf : Continuous f) (hF : TendstoUniformly (fun i t => F i t) f p)
    (hc : ∀ t, crossTime z f < t → ∃ u ≤ t, z < |f u|) :
    Tendsto (fun i => crossTime z (F i)) p (𝓝 (crossTime z f)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a', ha1, ha2⟩ := exists_between ha
    obtain ⟨v, hv, hmax⟩ := (isCompact_Icc (a := (0 : I)) (b := a')).exists_isMaxOn
      ⟨0, le_rfl, unitInterval.nonneg'⟩ hf.abs.continuousOn
    have h1 : |f v| < z := abs_lt_of_lt_crossTime (hv.2.trans_lt ha2)
    filter_upwards [Metric.tendstoUniformly_iff.1 hF _ (sub_pos.2 h1)] with i hi
    refine ha1.trans_le (le_crossTime fun u hu => ?_)
    have h2 : |f u| ≤ |f v| := hmax ⟨unitInterval.nonneg', hu.le⟩
    have h3 := hi u
    rw [dist_comm, Real.dist_eq] at h3
    have h4 : |F i u| ≤ |F i u - f u| + |f u| := by
      simpa using abs_add_le (F i u - f u) (f u)
    linarith
  · obtain ⟨t, ht1, ht2⟩ := exists_between hb
    obtain ⟨u, hu, h1⟩ := hc t ht1
    filter_upwards [(hF.tendsto_at u).abs.eventually_const_lt h1] with i hi
    exact (crossTime_le hi.le).trans_lt (hu.trans_lt ht2)

theorem tendsto_crossValue (hf : Continuous f) (hF : TendstoUniformly (fun i t => F i t) f p)
    (hc : ∀ t, crossTime z f < t → ∃ u ≤ t, z < |f u|) :
    Tendsto (fun i => crossValue z (F i)) p (𝓝 (crossValue z f)) :=
  hF.tendsto_comp hf.continuousAt (tendsto_crossTime hf hF hc)

 
theorem continuousAt_crossValue (hf : Continuous f)
    (hc : ∀ t, crossTime z f < t → ∃ u ≤ t, z < |f u|) : ContinuousAt (crossValue z) f :=
  tendsto_crossValue hf (SkorokhodSpace.tendstoUniformly_of_tendsto tendsto_id hf) hc

end Functional

section Path

variable {z : ℝ} {b : ℝ≥0 → ℝ} {g : SkorokhodSpace}



theorem toNNReal_crossTime (hz : 0 < z) (hb : Continuous b) (h0 : b 0 = 0)
    (hg : ∀ t, g t = b (toNNReal t)) : toNNReal (crossTime z g) = stopTime z b := by
  have h1 := stopTime_le_one z b
  set T : I := ⟨stopTime z b, NNReal.coe_nonneg _, by exact_mod_cast h1⟩ with hT
  have hT' : toNNReal T = stopTime z b := by
    ext
    rfl
  rw [← hT']
  congr 1
  refine le_antisymm ?_ (le_crossTime fun u hu => ?_)
  · by_cases h2 : ∃ u ≤ 1, z ≤ |b u|
    · refine crossTime_le ?_
      rw [hg, hT']
      exact (abs_stopValue_eq hz hb h0 h2).ge
    · push Not at h2
      refine le_top.trans (Subtype.coe_le_coe.1 ?_)
      rw [hT]
      simp only [stopTime_eq_one h2]
      exact le_rfl
  · rw [hg]
    refine lt_of_not_ge fun h2 => ?_
    have h3 := stopTime_le_of_le_abs hz hb h0 (by exact_mod_cast u.2.2) h2
    exact hu.not_ge (Subtype.coe_le_coe.1 (by exact_mod_cast h3))

theorem crossValue_eq_stopValue (hz : 0 < z) (hb : Continuous b) (h0 : b 0 = 0)
    (hg : ∀ t, g t = b (toNNReal t)) : crossValue z g = stopValue z b := by
  rw [crossValue, hg, toNNReal_crossTime hz hb h0 hg, stopValue]

 
theorem Crosses.continuousAt_crossValue (h : Crosses z b) (hz : 0 < z) (hb : Continuous b)
    (h0 : b 0 = 0) (hg : ∀ t, g t = b (toNNReal t)) : ContinuousAt (crossValue z) g := by
  have hgc : Continuous g := by
    have h1 : (g : I → ℝ) = fun t => b (toNNReal t) := funext hg
    rw [h1]
    exact hb.comp toNNReal_continuous
  refine GaussianInterval.continuousAt_crossValue hgc fun t ht => ?_
  have h1 := toNNReal_crossTime hz hb h0 hg
  have h2 : stopTime z b < toNNReal t := by
    rw [← h1]
    exact_mod_cast ht
  have h3 : toNNReal t ≤ 1 := by exact_mod_cast t.2.2
  rcases h with h4 | ⟨-, h4⟩
  · rw [stopTime_eq_one h4] at h2
    exact absurd h2 h3.not_gt
  · obtain ⟨u, -, hu, h5⟩ := h4 (toNNReal t - stopTime z b) (tsub_pos_of_lt h2).ne'
    rw [add_tsub_cancel_of_le h2.le] at hu
    refine ⟨⟨u, u.2, by exact_mod_cast hu.trans h3⟩, by exact_mod_cast hu, ?_⟩
    rw [hg]
    exact h5

end Path

section Sequence

variable {z s : ℝ} {x : ℕ → ℝ} {l : ℝ}

theorem div_add_le_iff (hs : 0 < s) {i j : ℕ} :
    (i : ℝ) / (s + i) ≤ j / (s + j) ↔ i ≤ j := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← Nat.cast_le (α := ℝ)]
  constructor <;> intro h <;> nlinarith

theorem eq_of_forall_natCast_le_iff {a : ℕ∞} {j : ℕ} (h : ∀ i : ℕ, (i : ℕ∞) ≤ a ↔ (i : ℕ∞) ≤ j) :
    a = j :=
  le_antisymm (ENat.forall_natCast_le_iff_le.1 fun i hi => (h i).1 hi)
    (ENat.forall_natCast_le_iff_le.1 fun i hi => (h i).2 hi)

open Classical in


noncomputable def exitValue (z : ℝ) (x : ℕ → ℝ) (l : ℝ) : ℝ :=
  if h : ∃ k, z ≤ |x k| then x (Nat.find h) else l

 
theorem crossValue_embedPath (hs : 0 < s) (h : Tendsto x atTop (𝓝 l)) :
    crossValue z (embedPath s x l) = exitValue z x l := by
  classical
  by_cases hk : ∃ k, z ≤ |x k|
  · rw [exitValue, dite_eq_left hk]
    set j := Nat.find hk with hj
    have h1 : 0 < s + j := by positivity
    set t : I := ⟨j / (s + j), by positivity, div_le_one_of_le₀ (by linarith) h1.le⟩ with ht
    have h2 : clockIndex s t = j := by
      refine eq_of_forall_natCast_le_iff fun i => ?_
      rw [natCast_le_clockIndex_iff hs, Nat.cast_le]
      exact div_add_le_iff hs
    have h3 : embedPath s x l t = x j := by rw [embedPath_apply hs h, h2, extendSeq_natCast]
    have h4 : crossTime z (embedPath s x l) = t := by
      refine le_antisymm (crossTime_le ?_) (le_crossTime fun u hu => ?_)
      · rw [h3]
        exact Nat.find_spec hk
      · have h5 : clockIndex s u < j := by
          refine lt_of_not_ge fun h6 => hu.not_ge ?_
          exact (natCast_le_clockIndex_iff hs).1 h6
        rw [embedPath_apply hs h]
        induction hi : clockIndex s u using ENat.recTopCoe with
        | top =>
          rw [hi] at h5
          exact absurd h5 (not_lt.2 le_top)
        | coe i =>
          rw [hi, Nat.cast_lt] at h5
          rw [extendSeq_natCast]
          exact not_le.1 (Nat.find_min hk h5)
    rw [crossValue, h4, h3]
  · rw [exitValue, dite_eq_right hk]
    push Not at hk
    have h4 : crossTime z (embedPath s x l) = 1 := by
      refine le_antisymm le_top (le_crossTime fun u hu => ?_)
      rw [embedPath_apply hs h, clockIndex_of_lt (by exact_mod_cast hu), extendSeq_natCast]
      exact hk _
    rw [crossValue, h4, embedPath_one hs h]

end Sequence

section Mapping

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*}
  {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]
  {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [HasOuterApproxClosed E] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
  {M : ∀ i, Ω i → E} {Z : Ω' → E}



theorem tendstoInDistribution_comp_of_ae_continuousAt (h : TendstoInDistribution M l Z μ P)
    {f : E → F} (hM : ∀ i, AEMeasurable (fun ω => f (M i ω)) (μ i))
    (hZ : AEMeasurable (fun ω => f (Z ω)) P) (hc : ∀ᵐ ω ∂P, ContinuousAt f (Z ω)) :
    TendstoInDistribution (fun i ω => f (M i ω)) l (fun ω => f (Z ω)) μ P := by
  refine ⟨hM, hZ, tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_⟩
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto
    (isOpen_interior (s := f ⁻¹' G))
  change (P.map fun ω => f (Z ω)) G ≤ l.liminf fun i => ((μ i).map fun ω => f (M i ω)) G
  change (P.map Z) (interior (f ⁻¹' G)) ≤
    l.liminf fun i => ((μ i).map (M i)) (interior (f ⁻¹' G)) at h1
  rw [Measure.map_apply_of_aemeasurable hZ hG.measurableSet]
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit isOpen_interior.measurableSet] at h1
  calc P ((fun ω => f (Z ω)) ⁻¹' G) ≤ P (Z ⁻¹' interior (f ⁻¹' G)) := by
        refine measure_mono_ae ?_
        filter_upwards [hc] with ω hω hG'
        exact mem_interior_iff_mem_nhds.2 (hω.preimage_mem_nhds (hG.mem_nhds hG'))
    _ ≤ _ := h1
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun i => by
        rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i)
          isOpen_interior.measurableSet, Measure.map_apply_of_aemeasurable (hM i) hG.measurableSet]
        exact measure_mono fun ω (hω : M i ω ∈ interior (f ⁻¹' G)) =>
          (interior_subset hω : M i ω ∈ f ⁻¹' G))

end Mapping

end CovarianceLoss.GaussianInterval
