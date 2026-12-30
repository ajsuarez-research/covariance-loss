import CovarianceLoss.GaussianInterval.PredictiveDistribution
















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.PersistentCoverage
open scoped ENNReal NNReal Topology

section Observations

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace E] {X : ℕ → Ω → E}

 
def firstObservations (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : Fin n → E := fun i => X i ω

theorem measurable_firstObservations (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (firstObservations X n) :=
  measurable_pi_iff.2 fun i => hX i

 
def observedFiltration (X : ℕ → Ω → E) (hX : ∀ n, Measurable (X n)) : Filtration ℕ m₀ where
  seq n := MeasurableSpace.comap (firstObservations X n) inferInstance
  le' n := (measurable_firstObservations hX n).comap_le
  mono' := by
    refine monotone_nat_of_le_succ fun n => ?_
    have h1 : Measurable fun z : Fin (n + 1) → E => fun i : Fin n => z i.castSucc :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    exact (h1.comp (show Measurable[MeasurableSpace.comap (firstObservations X (n + 1))
      inferInstance] (firstObservations X (n + 1)) from Measurable.of_comap_le le_rfl)).comap_le

variable {μ : Measure Ω}

 
theorem setIntegral_observed (hX : ∀ n, Measurable (X n)) (n l : ℕ) {A : Set (Fin n → E)}
    (hA : MeasurableSet A) {B : Set E} (hB : MeasurableSet B) :
    ∫ ω in firstObservations X n ⁻¹' A, (X l ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂μ =
      (μ.map fun ω => (firstObservations X n ω, X l ω)).real (A ×ˢ B) := by
  have hm := (measurable_firstObservations hX n).prodMk (hX l)
  rw [map_measureReal_apply hm (hA.prod hB), setIntegral_indicator (hX l hB), setIntegral_const,
    smul_eq_mul, mul_one]
  rfl

variable [IsProbabilityMeasure μ]





theorem isAdaptedCid_comp_observed (hX : ∀ n, Measurable (X n))
    (h : ∀ n j, μ.map (fun ω => (firstObservations X n ω, X (n + j) ω)) =
      μ.map fun ω => (firstObservations X n ω, X n ω)) {f : E → ℝ} (hf : Measurable f) :
    IsAdaptedCid μ (observedFiltration X hX) fun n ω => f (X n ω) where
  adapted n := (hf.comp ((measurable_pi_apply (Fin.last n)).comp (show
    Measurable[MeasurableSpace.comap (firstObservations X (n + 1)) inferInstance]
      (firstObservations X (n + 1)) from Measurable.of_comap_le le_rfl))).stronglyMeasurable
  same_law n j κ hκ := by
    refine ⟨hκ.measurable, fun B hB => ?_⟩
    have hle := (observedFiltration X hX).le n
    have hint (l : ℕ) : Integrable ((X l ⁻¹' (f ⁻¹' B)).indicator fun _ => (1 : ℝ)) μ :=
      (integrable_const _).indicator (hX l (hf hB))
    refine (hκ.condExp B hB).trans (ae_eq_condExp_of_forall_setIntegral_eq hle (hint (n + j))
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
        stronglyMeasurable_condExp.aestronglyMeasurable)
    rintro _ ⟨A, hA, rfl⟩ _
    refine (setIntegral_condExp hle (hint n) ⟨A, hA, rfl⟩).trans ?_
    exact (setIntegral_observed hX n n hA (hf hB)).trans
      (by rw [← h n j]; exact (setIntegral_observed hX n (n + j) hA (hf hB)).symm)

end Observations

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}




theorem isAdaptedCid_observed_iff (hX : ∀ n, Measurable (X n)) :
    IsAdaptedCid μ (observedFiltration X hX) X ↔ ∀ n j,
      μ.map (fun ω => (firstObservations X n ω, X (n + j) ω)) =
        μ.map fun ω => (firstObservations X n ω, X n ω) := by
  refine ⟨fun h n j => ?_, fun h => isAdaptedCid_comp_observed hX h measurable_id⟩
  have hle := (observedFiltration X hX).le n
  have hint (l : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
      Integrable ((X l ⁻¹' B).indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const _).indicator (hX l hB)
  obtain ⟨κ, hκ⟩ := exists_isCondLaw (μ := μ) hle (hX n).aemeasurable
  have hκ' := h.same_law n j κ hκ
  refine Measure.ext_prod fun {A B} hA hB => (measureReal_eq_measureReal_iff).1 ?_
  have hAm : MeasurableSet[observedFiltration X hX n] (firstObservations X n ⁻¹' A) := ⟨A, hA, rfl⟩
  rw [← setIntegral_observed hX n (n + j) hA hB, ← setIntegral_observed hX n n hA hB,
    ← setIntegral_condExp hle (hint (n + j) hB) hAm, ← setIntegral_condExp hle (hint n hB) hAm]
  refine setIntegral_congr_ae (hle _ hAm) ?_
  filter_upwards [hκ.condExp B hB, hκ'.condExp B hB] with ω h1 h2 _
  rw [← h1, ← h2]







theorem studentizedLimit_printed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hX : ∀ n, Measurable (X n))
    (hcid : ∀ n j, μ.map (fun ω => (firstObservations X n ω, X (n + j) ω)) =
      μ.map fun ω => (firstObservations X n ω, X n ω))
    {Q : ℕ → Ω → ProbabilityMeasure ℝ}
    (hQ : ∀ n, IsCondLaw μ (observedFiltration X hX n) (X n) (Q n)) {t : ι → ℝ}
    {U : Ω → Matrix ι ι ℝ} (hU : UpdateConditions μ (observedFiltration X hX) Q t U)
    (hpos : ∀ᵐ ω ∂μ, (U ω).PosDef) :
    ∃ F : Ω → ProbabilityMeasure ℝ, (∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (F ω))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n =>
        realizedCovariance (fun n ω => distributionVector t (Q n ω)) n ω) atTop (𝓝 (U ω))) ∧
      VectorConditionalLimit μ (fun n => observedFiltration X hX n)
        (fun n ω => √(n : ℝ) •
          whitening (realizedCovariance (fun n ω => distributionVector t (Q n ω)) n ω)
            (distributionVector t (F ω) - distributionVector t (Q n ω)))
        fun _ => ⟨stdGaussian (EuclideanSpace ℝ ι), inferInstance⟩ := by
  have h := (isAdaptedCid_observed_iff hX).2 hcid
  obtain ⟨F, -, hF⟩ := h.exists_limit_law hQ
  exact ⟨F, hF, studentizedLimit_distribution h hQ hF hU hpos⟩

end CovarianceLoss.GaussianInterval
