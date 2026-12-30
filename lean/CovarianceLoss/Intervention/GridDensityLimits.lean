import CovarianceLoss.Intervention.DirectingMeasure
import CovarianceLoss.Intervention.FiniteTails
import CovarianceLoss.Intervention.SingularTerminal
























namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open scoped ENNReal Topology

universe u

section Rule

 
theorem futureFiltration_eq_prefixFiltration {H E : Type u} [MeasurableSpace H] [MeasurableSpace E]
    (h : H) : futureFiltration E h = prefixFiltration E := by
  refine Filtration.ext (funext fun k => ?_)
  change (Prod.instMeasurableSpace : MeasurableSpace (History H E k)).comap (withStart h k) =
    MeasurableSpace.pi.comap (samplePrefix k)
  have h1 : (withStart h k : (ℕ → E) → History H E k) = Prod.mk h ∘ samplePrefix k := rfl
  rw [h1, ← MeasurableSpace.comap_comp]
  congr 1
  refine le_antisymm measurable_prodMk_left.comap_le fun s hs => ?_
  exact ⟨Prod.snd ⁻¹' s, measurable_snd hs, rfl⟩

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)

include ha in


theorem cid_future (n : ℕ) (x : Fin n → E) (j k : ℕ) (hjk : j ≤ k) :
    (continuation (R.future n) x).map (fun ω => (samplePrefix j ω, ω k)) =
      (continuation (R.future n) x).map fun ω => (samplePrefix j ω, ω j) :=
  cid_of_harmonicSteps (R.future n) x (add_nonneg ha.le n.cast_nonneg) (R.harmonicSteps n) j k hjk

variable [StandardBorelSpace E] [Nonempty E]



theorem predictiveLimit_future (n : ℕ) (x : Fin n → E) :
    PredictiveLimit (continuation (R.future n) x) (prefixFiltration E)
      (fun k ω => R.future n k (withStart x k ω)) (R.posteriorMean ha n x) where
  condExp k _ hB := by
    rw [← futureFiltration_eq_prefixFiltration x]
    exact future_real_ae_eq_condExp R ha n x hB k
  terminal hB := by
    have h1 : ⨆ k, prefixFiltration E k = (inferInstance : MeasurableSpace (ℕ → E)) :=
      Agreement.Probability.iSup_prefixFiltration E
    rw [h1]
    exact ((R.posteriorMean ha n x).measurable_coe hB).ennreal_toReal.aestronglyMeasurable





theorem posteriorMean_absolutelyContinuous_iff (ν : Measure E) [SigmaFinite ν] (n : ℕ)
    (x : Fin n → E) :
    (∀ᵐ ω ∂(continuation (R.future n) x), R.posteriorMean ha n x ω ≪ ν) ↔
      (∀ᵐ ω ∂(continuation (R.future n) x), Tendsto (fun k =>
        tvDist (R.future n k (withStart x k ω)) (R.posteriorMean ha n x ω) / 2) atTop (𝓝 0)) ∧
        ∀ k, (continuation (R.future n) x).map (samplePrefix k) ≪
          Measure.pi (fun _ : Fin k => ν) :=
  ae_absolutelyContinuous_iff_finite_laws (hasCondDistrib_continuation (R.future n) x) ν
    (predictiveLimit_future R ha n x)

end Rule

section Grid

variable {Q₀ : Measure ℝ} [IsProbabilityMeasure Q₀] {J : ℕ → ℕ} {a : ℝ}



theorem grid_tail_laws_absolutelyContinuous (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (n : ℕ) (x : Fin n → ℝ) (k : ℕ) :
    (continuation (((dyadicGrid hQ hJ).rule ha).future n) x).map (samplePrefix k) ≪
      Measure.pi (fun _ : Fin k => Q₀) := by
  refine (forall_map_samplePrefix_absolutelyContinuous_iff (hasCondDistrib_continuation _ x) Q₀).2
    (fun j => ae_of_all _ fun ω => ?_) k
  have h1 := (dyadicGrid hQ hJ).future_eq_withDensity ha n x j ω
  exact h1 ▸ withDensity_absolutelyContinuous _ _





theorem grid_limit_by_predictive_densities (ha : 0 < a) (hQ : volume ≪ Q₀) (hJ : Monotone J)
    (hs : Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹) (n : ℕ) (x : Fin n → ℝ) :
    let 𝒜 := dyadicGrid hQ hJ
    ∀ᵐ ω ∂(continuation ((𝒜.rule ha).future n) x),
      (𝒜.rule ha).posteriorMean ha n x ω ≪ Q₀ ∧
        Tendsto (fun k => tvDist ((𝒜.rule ha).future n k (withStart x k ω))
          ((𝒜.rule ha).posteriorMean ha n x ω) / 2) atTop (𝓝 0) := by
  intro 𝒜
  obtain ⟨h1, -⟩ := grid_finite_tail_hypotheses ha hQ hJ hs n x
  have h2 : ∀ᵐ ω ∂(continuation ((𝒜.rule ha).future n) x),
      (𝒜.rule ha).posteriorMean ha n x ω ≪ Q₀ := by
    refine (predictiveLimit_future (𝒜.rule ha) ha n x).ae_absolutelyContinuous_of_expected_moments
      (f := fun k z => 𝒜.pathDensity a n x k z.1 z.2) ⟨fun k => 𝒜.measurable_pathDensity n x k,
        fun k z => (𝒜.pathDensity_pos ha n x k z.1 z.2).le,
        fun k => ae_of_all _ fun ω => 𝒜.future_eq_withDensity ha n x k ω⟩ fun C hC _ => ?_
    obtain ⟨M, hM, h3⟩ := h1 C hC
    refine ⟨2, one_lt_two, lt_of_le_of_lt (iSup_le fun k => ?_) hM.lt_top⟩
    refine le_trans (le_of_eq ?_) (h3 k)
    refine lintegral_congr fun ω => lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (𝒜.pathDensity_pos ha n x k ω y).le zero_le_two,
      Real.rpow_two]
  exact h2.and ((posteriorMean_absolutelyContinuous_iff (𝒜.rule ha) ha Q₀ n x).1 h2).1

end Grid

end CovarianceLoss.Intervention
