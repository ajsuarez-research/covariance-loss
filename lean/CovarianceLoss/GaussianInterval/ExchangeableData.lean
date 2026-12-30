import CovarianceLoss.EmpiricalWeak
import CovarianceLoss.GaussianInterval.PredictiveProbability



















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

section Laws

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace E] {μ : Measure Ω}
  {X : ℕ → Ω → E}



def IsExchangeable (μ : Measure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    μ.map (fun ω i => X (σ i) ω) = μ.map fun ω (i : Fin n) => X i ω



theorem IsExchangeable.same_law (h : IsExchangeable μ X) (hX : ∀ n, Measurable (X n)) (n j : ℕ) :
    μ.map (fun ω => (firstObservations X n ω, X (n + j) ω)) =
      μ.map fun ω => (firstObservations X n ω, X n ω) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin (n + j + 1), (a : ℕ) = n := ⟨⟨n, by lia⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin (n + j + 1), (b : ℕ) = n + j := ⟨⟨n + j, by lia⟩, rfl⟩
  have hi (i : Fin n) : (i : ℕ) < n + j + 1 := by lia
  have hg : Measurable fun z : Fin (n + j + 1) → E =>
      ((fun i : Fin n => z ⟨i, hi i⟩ : Fin n → E), z a) :=
    (measurable_pi_iff.2 fun i => measurable_pi_apply _).prodMk (measurable_pi_apply a)
  have h1 := congrArg (Measure.map fun z : Fin (n + j + 1) → E =>
      ((fun i : Fin n => z ⟨i, hi i⟩ : Fin n → E), z a)) (h (n + j + 1) (Equiv.swap a b))
  rw [Measure.map_map hg (measurable_pi_iff.2 fun i => hX _),
    Measure.map_map hg (measurable_pi_iff.2 fun i => hX _)] at h1
  refine Eq.trans (congrArg (fun F => μ.map F) (funext fun ω => ?_)) (h1.trans
    (congrArg (fun F => μ.map F) (funext fun ω => ?_)))
  · refine Prod.ext (funext fun i => ?_) ?_
    · change X i ω = X (Equiv.swap a b ⟨i, hi i⟩) ω
      rw [Equiv.swap_apply_of_ne_of_ne (fun h2 => ?_) fun h2 => ?_]
      · exact absurd (congrArg Fin.val h2) (by rw [ha]; exact i.2.ne)
      · exact absurd (congrArg Fin.val h2) (by rw [hb]; exact (i.2.trans_le (n.le_add_right j)).ne)
    · change X (n + j) ω = X (Equiv.swap a b a) ω
      rw [Equiv.swap_apply_left, hb]
  · refine Prod.ext rfl ?_
    change X a ω = X n ω
    rw [ha]



theorem IsExchangeable.isAdaptedCid [IsProbabilityMeasure μ] (h : IsExchangeable μ X)
    (hX : ∀ n, Measurable (X n)) (f : E → ℝ) (hf : Measurable f) :
    IsAdaptedCid μ (observedFiltration X hX) fun n ω => f (X n ω) :=
  isAdaptedCid_comp_observed hX (h.same_law hX) hf

end Laws

section Empirical

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] {𝒢 : Filtration ℕ m₀}
  {X : ℕ → Ω → E} {Q : ℕ → Ω → ProbabilityMeasure E} {T : Ω → ProbabilityMeasure E}



theorem ae_tendsto_empiricalProbability
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalProbability n fun k => X k ω) atTop (𝓝 (T ω)) := by
  have hset {A : Set E} (hA : MeasurableSet A) : ∀ᵐ ω ∂μ, Tendsto (fun n =>
      (empiricalProbability n fun k => X k ω : Measure E).real A) atTop
        (𝓝 ((T ω : Measure E).real A)) := by
    have hf : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
    have hB (x : E) : ‖A.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
      by_cases hx : x ∈ A <;> simp [hx]
    have hY (k : ℕ) := (h _ hf).adapted k
    have h1 := GeneralGains.ae_tendsto_tail_and_average_succ (μ := μ) (ℱ := 𝒢)
      (V := fun ω => (T ω : Measure E).real A)
      (Y := fun k ω => A.indicator (fun _ => (1 : ℝ)) (X k ω)) hY
      (fun k => MemLp.of_bound ((hY k).mono (𝒢.le _)).aestronglyMeasurable 1
        (ae_of_all _ fun ω => hB _)) ?_ ?_
    · filter_upwards [h1] with ω hω
      refine (hω.2.2.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      rw [empiricalProbability_mass n _ hA, Function.comp_apply, smul_eq_mul]
    · refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
        FixedKernel.summable_one_div_succ_sq
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h2 : ∫ ω, A.indicator (fun _ => (1 : ℝ)) (X k ω) ^ 2 ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (integrable_const _)
          (ae_of_all _ fun ω => ?_)
        by_cases hx : X k ω ∈ A <;> simp [hx]
      rwa [integral_const, probReal_univ, one_smul] at h2
    · filter_upwards [(predictiveProbability_facts h hQ hT hA).2.2.1,
        ae_all_iff.2 fun k => (hQ k).condExp A hA] with ω h2 h3
      exact h2.congr fun k => h3 k
  obtain ⟨S, hSc, hSp, hSo, hSn⟩ := exists_countable_isPiSystem_open E
  filter_upwards [(ae_ball_iff hSc).2 fun s hs => hset (hSo s hs).measurableSet] with ω h1
  exact hSp.tendsto_probabilityMeasure_of_tendsto_of_mem (fun s hs => (hSo s hs).measurableSet) hSn
    fun s hs => NNReal.tendsto_coe.1 (h1 s hs)



theorem ae_tendsto_predictive_of_empirical
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalProbability n fun k => X k ω) atTop (𝓝 (T ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω)) := by
  obtain ⟨T', hT'⟩ := exists_limit_law_of_polish h hQ
  have h1 : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T' ω)) := hT'.mono fun ω hω => hω.1
  filter_upwards [hT, h1, ae_tendsto_empiricalProbability h hQ h1] with ω h2 h3 h4
  rwa [tendsto_nhds_unique h2 h4]

end Empirical

section Printed

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}
  {Q : ℕ → Ω → ProbabilityMeasure E} {T : Ω → ProbabilityMeasure E} {A : Set E} {U : Ω → ℝ}



theorem IsExchangeable.exists_directing_law (h : IsExchangeable μ X) (hX : ∀ n, Measurable (X n))
    (hQ : ∀ n, IsVectorCondLaw μ (observedFiltration X hX n) (X n) (Q n)) :
    ∃ T : Ω → ProbabilityMeasure E, ∀ᵐ ω ∂μ,
      Tendsto (fun n => empiricalProbability n fun k => X k ω) atTop (𝓝 (T ω)) ∧
        Tendsto (fun n => Q n ω) atTop (𝓝 (T ω)) := by
  obtain ⟨T, hT⟩ := exists_limit_law_of_polish (h.isAdaptedCid hX) hQ
  have h1 : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω)) := hT.mono fun ω hω => hω.1
  exact ⟨T, (ae_tendsto_empiricalProbability (h.isAdaptedCid hX) hQ h1).and h1⟩







theorem IsExchangeable.tendsto_cdf (h : IsExchangeable μ X) (hX : ∀ n, Measurable (X n))
    (hQ : ∀ n, IsVectorCondLaw μ (observedFiltration X hX n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalProbability n fun k => X k ω) atTop (𝓝 (T ω)))
    (hA : MeasurableSet A) (hU : TailConditions μ Q A U) {κ : ℕ → Ω → ProbabilityMeasure ℝ}
    (hκ : ∀ n, IsCondLaw μ (observedFiltration X hX n) (fun ω => √(n : ℝ) *
      ((T ω : Measure E).real A - (Q n ω : Measure E).real A)) (κ n)) :
    ∀ᵐ ω ∂μ, ∀ z : ℝ, Tendsto (fun n => (κ n ω : Measure ℝ).real (Set.Iic z)) atTop
      (𝓝 (stdCDF ((√(U ω))⁻¹ * z))) :=
  hU.tendsto_cdf (h.isAdaptedCid hX) hQ
    (ae_tendsto_predictive_of_empirical (h.isAdaptedCid hX) hQ hT) hA hκ





theorem IsExchangeable.tendsto_credible_interval (h : IsExchangeable μ X)
    (hX : ∀ n, Measurable (X n))
    (hQ : ∀ n, IsVectorCondLaw μ (observedFiltration X hX n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalProbability n fun k => X k ω) atTop (𝓝 (T ω)))
    (hA : MeasurableSet A) (hU : TailConditions μ Q A U) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => updateVariance Q A n ω) atTop (𝓝 (U ω)) ∧
      Tendsto (fun n => (μ[{ω | (T ω : Measure E).real A ∈ Set.Icc
        ((Q n ω : Measure E).real A - normalQuantile (1 - α / 2) * √(updateVariance Q A n ω / n))
        ((Q n ω : Measure E).real A + normalQuantile (1 - α / 2) * √(updateVariance Q A n ω / n))
          }.indicator fun _ => (1 : ℝ) | observedFiltration X hX n]) ω) atTop (𝓝 (1 - α)) :=
  hU.tendsto_updateVariance.and (hU.tendsto_credible_interval (h.isAdaptedCid hX) hQ
    (ae_tendsto_predictive_of_empirical (h.isAdaptedCid hX) hQ hT) hA
    (stronglyMeasurable_updateVariance (fun n => (hQ n).measurable) hA) hU.tendsto_updateVariance
      hα0 hα1)

end Printed

end CovarianceLoss.GaussianInterval
