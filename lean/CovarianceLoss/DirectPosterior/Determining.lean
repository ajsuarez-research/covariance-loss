import CovarianceLoss.WeakGraph
import Mathlib.MeasureTheory.Measure.Prokhorov











namespace CovarianceLoss.DirectPosterior

open MeasureTheory Filter Topology TopologicalSpace Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal BoundedContinuousFunction

variable {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]

theorem isClosed_compl_basisUnion (F : Finset (countableBasis E)) : IsClosed (basisUnion F)ᶜ :=
  (isOpen_basisUnion F).isClosed_compl



abbrev TestIndex (E : Type*) [TopologicalSpace E] [SecondCountableTopology E] : Type _ :=
  Finset (countableBasis E) × ℕ

instance countable_testIndex (E : Type*) [TopologicalSpace E] [SecondCountableTopology E] :
    Countable (TestIndex E) := by
  have := (countable_countableBasis E).to_subtype
  infer_instance

variable [HasOuterApproxClosed E]



noncomputable def testFun (z : TestIndex E) : E →ᵇ ℝ≥0 :=
  (isClosed_compl_basisUnion z.1).apprSeq z.2

theorem testFun_le_one (z : TestIndex E) (x : E) : testFun z x ≤ 1 :=
  HasOuterApproxClosed.apprSeq_apply_le_one _ _ _

variable [MeasurableSpace E] [BorelSpace E]



theorem eq_of_testFun {p q : Measure E} [IsFiniteMeasure p] (hu : p univ = q univ)
    (h : ∀ z : TestIndex E, ∫⁻ x, testFun z x ∂p = ∫⁻ x, testFun z x ∂q) : p = q := by
  classical
  have : IsFiniteMeasure q := ⟨hu ▸ measure_lt_top p univ⟩
  have h1 (F : Finset (countableBasis E)) : p (basisUnion F)ᶜ = q (basisUnion F)ᶜ :=
    tendsto_nhds_unique
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq (isClosed_compl_basisUnion F) p)
      ((HasOuterApproxClosed.tendsto_lintegral_apprSeq (isClosed_compl_basisUnion F) q).congr
        fun n => (h (F, n)).symm)
  refine ext_of_generate_finite (range fun F : Finset (countableBasis E) => (basisUnion F)ᶜ)
    ?_ ?_ ?_ hu
  · rw [BorelSpace.measurable_eq (α := E), (isBasis_countableBasis E).borel_eq_generateFrom]
    refine le_antisymm (MeasurableSpace.generateFrom_le fun A hA => ?_)
      (MeasurableSpace.generateFrom_le ?_)
    · have h2 : basisUnion ({⟨A, hA⟩} : Finset (countableBasis E)) = A := by simp [basisUnion]
      rw [← compl_compl A, ← h2]
      exact (MeasurableSpace.measurableSet_generateFrom (mem_range_self _)).compl
    · rintro _ ⟨F, rfl⟩
      refine MeasurableSet.compl ?_
      exact Finset.measurableSet_biUnion _ fun i _ =>
        MeasurableSpace.measurableSet_generateFrom i.2
  · rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ _
    refine ⟨F ∪ G, ?_⟩
    ext x
    simp [basisUnion, or_imp, forall_and]
  · rintro _ ⟨F, rfl⟩
    exact h1 F

 
theorem lintegral_testFun_of_mapClusterPt {μ : ℕ → ProbabilityMeasure E} {p : ProbabilityMeasure E}
    (hp : MapClusterPt p atTop μ) {z : TestIndex E} {c : ℝ≥0∞}
    (h : Tendsto (fun k => ∫⁻ x, testFun z x ∂(μ k : Measure E)) atTop (𝓝 c)) :
    ∫⁻ x, testFun z x ∂(p : Measure E) = c := by
  have h1 : MapClusterPt (∫⁻ x, testFun z x ∂(p : Measure E)) atTop
      fun k => ∫⁻ x, testFun z x ∂(μ k : Measure E) :=
    hp.continuousAt_comp (f := fun P : ProbabilityMeasure E => ∫⁻ x, testFun z x ∂(P : Measure E))
      (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (testFun z)).continuousAt
  exact eq_of_nhds_neBot (NeBot.mono h1 (inf_le_inf_left _ h))

 
theorem exists_common_weak_limit [T2Space E] {μ ν : ℕ → ProbabilityMeasure E}
    {c : TestIndex E → ℝ≥0∞} (hμ : IsTightMeasureSet (range fun k => (μ k : Measure E)))
    (hν : IsTightMeasureSet (range fun k => (ν k : Measure E)))
    (h1 : ∀ z, Tendsto (fun k => ∫⁻ x, testFun z x ∂(μ k : Measure E)) atTop (𝓝 (c z)))
    (h2 : ∀ z, Tendsto (fun k => ∫⁻ x, testFun z x ∂(ν k : Measure E)) atTop (𝓝 (c z))) :
    ∃ p : ProbabilityMeasure E, Tendsto μ atTop (𝓝 p) ∧ Tendsto ν atTop (𝓝 p) := by
  have hK {κ : ℕ → ProbabilityMeasure E}
      (hκ : IsTightMeasureSet (range fun k => (κ k : Measure E))) :
      IsCompact (closure (range κ)) := by
    refine isCompact_closure_of_isTightMeasureSet (hκ.subset ?_)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩
  have hm (κ : ℕ → ProbabilityMeasure E) : ∀ᶠ k in atTop, κ k ∈ closure (range κ) :=
    Eventually.of_forall fun k => subset_closure ⟨k, rfl⟩
  obtain ⟨p, _, hp⟩ := (hK hμ).exists_mapClusterPt (tendsto_principal.2 (hm μ))
  have hu {κ : ℕ → ProbabilityMeasure E}
      (hκ : ∀ z, Tendsto (fun k => ∫⁻ x, testFun z x ∂(κ k : Measure E)) atTop (𝓝 (c z)))
      (r : ProbabilityMeasure E) (hr : MapClusterPt r atTop κ) : r = p :=
    ProbabilityMeasure.toMeasure_injective (eq_of_testFun (by simp) fun z =>
      (lintegral_testFun_of_mapClusterPt hr (hκ z)).trans
        (lintegral_testFun_of_mapClusterPt hp (h1 z)).symm)
  exact ⟨p, (hK hμ).tendsto_nhds_of_unique_mapClusterPt (hm μ) fun r _ hr => hu h1 r hr,
    (hK hν).tendsto_nhds_of_unique_mapClusterPt (hm ν) fun r _ hr => hu h2 r hr⟩

end CovarianceLoss.DirectPosterior
