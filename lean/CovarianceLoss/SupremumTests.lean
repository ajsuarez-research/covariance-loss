import CovarianceLoss.QuantileMean
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.TietzeExtension

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace CovarianceLoss.HilbertCoupling.QuantileProcess

open scoped BoundedContinuousFunction

abbrev Interior := ↥(Ioo (0 : ℝ) 1)
abbrev BoundedPaths := lp (fun _ : Interior ↦ ℝ) ∞

def includeTime (t : Interior) : unitInterval := ⟨t, t.property.1.le, t.property.2.le⟩

theorem dense_interior : DenseRange includeTime := by
  intro x
  rw [closure_subtype]
  have he : Subtype.val '' range includeTime = Ioo (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact s.property
    · intro ht
      exact ⟨includeTime ⟨t, ht⟩, mem_range_self _, rfl⟩
  rw [he, closure_Ioo zero_ne_one]
  exact x.property

noncomputable def restrictPath (x : Path) : BoundedPaths :=
  ⟨fun t ↦ x (includeTime t), memℓp_infty ⟨‖x‖, by
    rintro _ ⟨s, rfl⟩
    exact x.norm_coe_le_norm _⟩⟩

theorem isometry_restrict : Isometry restrictPath := by
  refine isometry_iff_dist_eq.mpr fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  apply le_antisymm
  · exact lp.norm_le_of_forall_le (norm_nonneg _) fun i ↦
      (x - y).norm_coe_le_norm (includeTime i)
  · refine ((x - y).norm_le (norm_nonneg _)).mpr fun t ↦ ?_
    exact dense_interior.induction_on (p := fun s ↦ ‖(x - y) s‖ ≤ ‖restrictPath x - restrictPath y‖)
      t (isClosed_le (x - y).continuous.norm continuous_const)
      fun s ↦ lp.norm_apply_le_norm (by simp) (restrictPath x - restrictPath y) s

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {X : ℕ → Ω → Path} {U : Ω' → Path}

theorem weak_iff_supremum_tests (hx : ∀ i, AEMeasurable (X i) P) (hu : AEMeasurable U Q) :
    TendstoInDistribution X atTop U (fun _ ↦ P) Q ↔
      ∀ f : BoundedPaths →ᵇ ℝ, Tendsto
        (fun i ↦ ∫ ω, f (restrictPath (X i ω)) ∂P)
        atTop (𝓝 (∫ ω, f (restrictPath (U ω)) ∂Q)) := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hx hu]
  constructor
  · intro h f
    exact h (f.compContinuous ⟨restrictPath, isometry_restrict.continuous⟩)
  · intro h f
    obtain ⟨g, -, hg⟩ := f.exists_extension_norm_eq_of_isClosedEmbedding
      isometry_restrict.isClosedEmbedding
    rw [← hg]
    exact h g

end CovarianceLoss.HilbertCoupling.QuantileProcess
