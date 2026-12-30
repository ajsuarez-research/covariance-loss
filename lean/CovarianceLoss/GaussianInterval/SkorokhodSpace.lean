import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable












namespace CovarianceLoss.GaussianInterval

open MeasureTheory Set Filter unitInterval

open scoped ENNReal Topology

 
@[ext] structure SkorokhodSpace where
   
  toFun : I → ℝ
  isCadlag : IsCadlag toFun

namespace SkorokhodSpace

instance : CoeFun SkorokhodSpace fun _ => I → ℝ := ⟨SkorokhodSpace.toFun⟩



noncomputable def shiftDist (f g : I → ℝ) (l : I ≃o I) : ℝ≥0∞ :=
  max (⨆ t, edist (l t) t) (⨆ t, edist (f (l t)) (g t))

theorem edist_time_le (f g : I → ℝ) (l : I ≃o I) (t : I) : edist (l t) t ≤ shiftDist f g l :=
  (le_iSup (fun t => edist (l t) t) t).trans (le_max_left _ _)

theorem edist_value_le (f g : I → ℝ) (l : I ≃o I) (t : I) :
    edist (f (l t)) (g t) ≤ shiftDist f g l :=
  (le_iSup (fun t => edist (f (l t)) (g t)) t).trans (le_max_right _ _)

theorem shiftDist_refl (f g : I → ℝ) :
    shiftDist f g (OrderIso.refl I) = ⨆ t, edist (f t) (g t) := by
  simp [shiftDist]

theorem shiftDist_symm_le (f g : I → ℝ) (l : I ≃o I) :
    shiftDist g f l.symm ≤ shiftDist f g l := by
  refine max_le (iSup_le fun t => ?_) (iSup_le fun t => ?_)
  · have h := edist_time_le f g l (l.symm t)
    rwa [l.apply_symm_apply, edist_comm] at h
  · have h := edist_value_le f g l (l.symm t)
    rwa [l.apply_symm_apply, edist_comm] at h

theorem shiftDist_trans_le (f g h : I → ℝ) (l m : I ≃o I) :
    shiftDist f h (m.trans l) ≤ shiftDist f g l + shiftDist g h m := by
  refine max_le (iSup_le fun t => ?_) (iSup_le fun t => ?_)
  · exact (edist_triangle (l (m t)) (m t) t).trans
      (add_le_add (edist_time_le f g l (m t)) (edist_time_le g h m t))
  · exact (edist_triangle (f (l (m t))) (g (m t)) (h t)).trans
      (add_le_add (edist_value_le f g l (m t)) (edist_value_le g h m t))

 
noncomputable instance : PseudoEMetricSpace SkorokhodSpace where
  edist f g := ⨅ l : I ≃o I, shiftDist f g l
  edist_self f := by
    refine le_antisymm (iInf_le_of_le (OrderIso.refl I) ?_) zero_le
    rw [shiftDist_refl]
    simp
  edist_comm f g := le_antisymm
    (le_iInf fun l => iInf_le_of_le l.symm (shiftDist_symm_le g f l))
    (le_iInf fun l => iInf_le_of_le l.symm (shiftDist_symm_le f g l))
  edist_triangle f g h := by
    rw [ENNReal.iInf_add]
    refine le_iInf fun l => ?_
    rw [ENNReal.add_iInf]
    exact le_iInf fun m => iInf_le_of_le (m.trans l) (shiftDist_trans_le f g h l m)

theorem edist_def (f g : SkorokhodSpace) : edist f g = ⨅ l : I ≃o I, shiftDist f g l :=
  rfl

 
theorem edist_le_iSup (f g : SkorokhodSpace) : edist f g ≤ ⨆ t, edist (f t) (g t) :=
  iInf_le_of_le (OrderIso.refl I) (shiftDist_refl f g).le

noncomputable instance : MeasurableSpace SkorokhodSpace := borel SkorokhodSpace

instance : BorelSpace SkorokhodSpace := ⟨rfl⟩

variable {ι : Type*} {p : Filter ι} {F : ι → SkorokhodSpace} {f : SkorokhodSpace}

 
theorem tendsto_of_tendstoUniformly (h : TendstoUniformly (fun i t => F i t) f p) :
    Tendsto F p (𝓝 f) := by
  refine EMetric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  filter_upwards [EMetric.tendstoUniformly_iff.1 h δ hδ] with i hi
  refine ((edist_le_iSup _ _).trans (iSup_le fun t => ?_)).trans_lt hδε
  rw [edist_comm]
  exact (hi t).le

 
theorem tendstoUniformly_of_tendsto (h : Tendsto F p (𝓝 f)) (hf : Continuous f) :
    TendstoUniformly (fun i t => F i t) f p := by
  refine EMetric.tendstoUniformly_iff.2 fun ε hε => ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ, hδ, h1⟩ := EMetric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) hε2
  filter_upwards [EMetric.tendsto_nhds.1 h (min δ (ε / 2)) (lt_min hδ hε2)] with i hi t
  rw [edist_def, iInf_lt_iff] at hi
  obtain ⟨l, hl⟩ := hi
  have h2 := (edist_time_le (F i) f l (l.symm t)).trans_lt hl
  have h3 := (edist_value_le (F i) f l (l.symm t)).trans_lt hl
  rw [l.apply_symm_apply] at h2 h3
  calc edist (f t) (F i t) ≤ edist (f t) (f (l.symm t)) + edist (f (l.symm t)) (F i t) :=
        edist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        refine ENNReal.add_lt_add (h1 (h2.trans_le (min_le_left _ _))) ?_
        rw [edist_comm]
        exact h3.trans_le (min_le_right _ _)
    _ = ε := ENNReal.add_halves ε

end SkorokhodSpace

section Index

 
theorem isCadlag_of_monotone {N : Type*} [ConditionallyCompleteLinearOrder N] [TopologicalSpace N]
    [OrderTopology N] {φ : I → N} (hm : Monotone φ) (hr : ∀ t, ∀ᶠ s in 𝓝[>] t, φ s = φ t) :
    IsCadlag φ where
  isRightContinuous t := tendsto_const_nhds.congr' ((hr t).mono fun _ h => h.symm)
  tendsto_nhdsLT t := ⟨_, hm.tendsto_nhdsLT t⟩



theorem eventually_floor_eq {ψ : I → ℝ} {t : I} (hm : ∀ᶠ s in 𝓝[>] t, ψ t ≤ ψ s)
    (hc : ContinuousWithinAt ψ (Ioi t) t) : ∀ᶠ s in 𝓝[>] t, ⌊ψ s⌋₊ = ⌊ψ t⌋₊ := by
  have h1 : ∀ᶠ s in 𝓝[>] t, ψ s < ⌊ψ t⌋₊ + 1 :=
    hc.eventually_lt_const (Nat.lt_floor_add_one _)
  filter_upwards [hm, h1] with s h2 h3
  refine le_antisymm (Nat.lt_succ_iff.1 ?_) (Nat.floor_mono h2)
  exact Nat.floor_lt' (Nat.succ_ne_zero _) |>.2 (by push_cast; exact h3)

 
def stepPath (φ : I → ℕ) (hφ : IsCadlag φ) (x : ℕ → ℝ) : SkorokhodSpace :=
  ⟨x ∘ φ, hφ.continuous_comp continuous_of_discreteTopology⟩

theorem stepPath_apply (φ : I → ℕ) (hφ : IsCadlag φ) (x : ℕ → ℝ) (t : I) :
    stepPath φ hφ x t = x (φ t) :=
  rfl

 
theorem continuous_stepPath {φ : I → ℕ} (hφ : IsCadlag φ) {K : ℕ} (hK : ∀ t, φ t ≤ K) :
    Continuous (stepPath φ hφ) := by
  refine continuous_iff_continuousAt.2 fun x => EMetric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  have h1 : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.range (K + 1), edist (y j) (x j) < δ :=
    (Filter.eventually_all_finset _).2 fun j _ =>
      EMetric.tendsto_nhds.1 ((continuous_apply j).tendsto x) δ hδ
  filter_upwards [h1] with y hy
  refine ((SkorokhodSpace.edist_le_iSup _ _).trans (iSup_le fun t => ?_)).trans_lt hδε
  exact (hy _ (Finset.mem_range.2 (Nat.lt_succ_of_le (hK t)))).le

end Index

end CovarianceLoss.GaussianInterval
