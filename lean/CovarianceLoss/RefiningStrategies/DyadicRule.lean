import CovarianceLoss.FixedKernel.WorkingPath
import CovarianceLoss.Intervention.TerminalAtoms
import CovarianceLoss.PersistentCoverage.GlobalConsistency
import CovarianceLoss.RefiningStrategies.ExactCriterion

















namespace CovarianceLoss.RefiningStrategies

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.GeneralGains CovarianceLoss.Intervention CovarianceLoss.FixedKernel
open scoped ENNReal Topology

 
theorem harmonic_gains {a : ℝ} (ha : 0 < a) :
    (¬ Summable fun n : ℕ => 1 - (n + a) / (n + 1 + a)) ∧
      Summable fun n : ℕ => (1 - (n + a) / (n + 1 + a)) ^ 2 := by
  have h1 (n : ℕ) : 1 - (n + a) / (n + 1 + a) = (a + n + 1)⁻¹ := by
    have : (0 : ℝ) < a + n + 1 := by positivity
    have : (0 : ℝ) < n + 1 + a := by positivity
    field_simp
    ring
  simp only [h1]
  exact ⟨PersistentCoverage.not_summable_gain ha.le, PersistentCoverage.summable_gain_sq ha.le⟩

section Directing

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [TopologicalSpace E]
  [PolishSpace E] [BorelSpace E] {a : ℝ}

 
theorem ae_occupation_eq_directing (R : HarmonicRule E a) (ha : 0 < a) {M : Kernel (ℕ → E) E}
    [IsMarkovKernel M] (hM : IsDirectingMeasure R.workingLaw R.opinion M) :
    ∀ᵐ ω ∂R.workingLaw, (R.occupation ω : Measure E) = M ω := by
  refine ae_eq_of_forall_measurableSet (fun ω => inferInstance) fun B hB => ?_
  have h (y : E) : |B.indicator (1 : E → ℝ) y| ≤ 1 := by by_cases hy : y ∈ B <;> simp [hy]
  filter_upwards [hM.ae_tendsto hB (integrable_kernel_real hB),
    ae_working_limits R ha (measurable_one.indicator hB) h] with ω h1 h2
  have h3 := h2.1
  simp only [opinionMean, integral_indicator_one hB] at h3
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    (tendsto_nhds_unique h3 h1)

end Directing

section Dyadic

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ} {a : ℝ}

omit [IsProbabilityMeasure Q₀] in
 
theorem mesh_dyadicGrid_le (hQ : volume ≪ Q₀) (hJ : Monotone J) (i : ℕ) :
    mesh (dyadicGrid hQ hJ) i ≤ ENNReal.ofReal (cellWidth J i) := by
  refine iSup_le fun y => iSup_le fun z => iSup_le fun h => ?_
  rw [edist_comm, edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le_cellWidth hQ hJ i y z h)

omit [IsProbabilityMeasure Q₀] in
theorem tendsto_mesh_dyadicGrid (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hw : Tendsto (cellWidth J) atTop (𝓝 0)) :
    Tendsto (mesh (dyadicGrid hQ hJ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    (mesh_dyadicGrid_le hQ hJ)
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto _).comp hw




theorem theorem4_dyadicGrid (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J) :
    (Tendsto (cellWidth J) atTop (𝓝 0) → Tendsto (fun n => ⨆ x : Fin n → ℝ,
      boundedLipschitz (((dyadicGrid hQ hJ).rule ha).opinion n x) ((polyaRule Q₀ ha).opinion n x))
        atTop (𝓝 0)) ∧
    (Q₀ ≪ volume → ((dyadicGrid hQ hJ).rule ha).workingLaw ⟂ₘ (polyaRule Q₀ ha).workingLaw) := by
  refine ⟨fun hw => tendsto_boundedLipschitz_rule_polya _ ha (tendsto_mesh_dyadicGrid hQ hJ hw),
    fun hQ' => ?_⟩
  have : NullSingletonClass Q₀ := ⟨fun z => hQ' Real.volume_singleton⟩
  exact mutuallySingular_rule_polya _ ha




theorem directing_type_dyadicGrid (ha : 0 < a) (hQ : volume ≪ Q₀) (hQ' : Q₀ ≪ volume)
    (hJ : Monotone J) {M : Kernel (ℕ → ℝ) ℝ} [IsMarkovKernel M]
    (hM : IsDirectingMeasure ((dyadicGrid hQ hJ).rule ha).workingLaw
      ((dyadicGrid hQ hJ).rule ha).opinion M) :
    ((Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) ∧
      ∀ᵐ ω ∂((dyadicGrid hQ hJ).rule ha).workingLaw, M ω ≪ volume) ∨
    ((¬ Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) ∧
      ∀ᵐ ω ∂((dyadicGrid hQ hJ).rule ha).workingLaw, M ω ⟂ₘ volume ∧ ∀ z, M ω {z} = 0) := by
  have h1 := refining_grid_terminal_type ha hQ hQ' hJ 0 Fin.elim0
  have h2 := ae_occupation_eq_directing _ ha hM
  rw [← workingLaw_eq_continuation] at h1
  simp only [joinedPath_elim0] at h1
  rcases h1 with ⟨hs, h⟩ | ⟨hs, h⟩
  · exact Or.inl ⟨hs, by filter_upwards [h, h2] with ω h3 h4; rwa [← h4]⟩
  · exact Or.inr ⟨hs, by filter_upwards [h, h2] with ω h3 h4; rwa [← h4]⟩

end Dyadic

end CovarianceLoss.RefiningStrategies
