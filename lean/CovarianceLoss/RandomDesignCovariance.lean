import CovarianceLoss.ConditionalScore
import CovarianceLoss.DesignSum

open MeasureTheory ProbabilityTheory Filter InnerProductSpace Finset
open scoped RealInnerProductSpace Real

namespace CovarianceLoss.HilbertCoupling.RandomDesign

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def crossChange (β : ℕ → Ω → H) (u v : H) (i j : ℕ) (ω : Ω) : ℝ :=
  (⟪u, β j ω⟫ - ⟪u, β i ω⟫) * (⟪v, β j ω⟫ - ⟪v, β i ω⟫)

noncomputable def entry (V : ℕ → Ω → H →L[ℝ] H) (u v : H) (j : ℕ) (ω : Ω) : ℝ :=
  ⟪u, V j ω v⟫

theorem random_design_covariance {ℱ : Filtration ℕ m₀} {G : ℕ → MeasurableSpace Ω}
    (hg : ∀ j, ℱ j ≤ G j)
    {β x : ℕ → Ω → H} {A V : ℕ → Ω → H →L[ℝ] H} {w r : ℕ → Ω → ℝ}
    {S : Type*} {m : MeasurableSpace S} {Z : ℕ → Ω → S} {d : ℕ → S → ℝ}
    (hZ : ∀ j, Measurable (Z j)) (hG : ∀ j, G j = m.comap (Z j))
    (hr : ∀ j, AEMeasurable (r j) μ) (hmd : ∀ j, Measurable (d j))
    (hβ : StronglyAdapted ℱ β) (hV : StronglyAdapted ℱ V)
    (hnew : ∀ j, StronglyMeasurable[G j] (V (j + 1)))
    (hx : ∀ j, StronglyMeasurable[G j] (x j)) (hw : ∀ j, StronglyMeasurable[G j] (w j))
    {β₀ : H} {V₀ : H →L[ℝ] H} (hβ₀ : ∀ ω, β 0 ω = β₀) (hV₀ : ∀ ω, V 0 ω = V₀)
    (hA : ∀ j ω, A (j + 1) ω = A j ω + w j ω • rankOne ℝ (x j ω) (x j ω))
    (hAV : ∀ j ω, A j ω * V j ω = 1) (hVA : ∀ j ω, V j ω * A j ω = 1)
    (hp : ∀ j ω, (V j ω).IsPositive) (hw' : ∀ j ω, 0 < w j ω)
    (hd : ∀ j z, 0 < d j z)
    (hstep : ∀ j ω, β (j + 1) ω = β j ω +
      correction (V j ω) (x j ω) (w j ω) (d j (Z j ω)) • V (j + 1) ω (r j ω • x j ω))
    (hlaw : ∀ j, ∀ᵐ z ∂μ.map (Z j), (∫ y, y ∂condDistrib (r j) (Z j) μ z) = 0 ∧
      (∫ y, y ^ 2 ∂condDistrib (r j) (Z j) μ z) = d j z)
    (u v : H) {n N : ℕ} (hn : n ≤ N) :
    μ[(fun ω ↦ ⟪u, β N ω⟫) | ℱ n] =ᵐ[μ] (fun ω ↦ ⟪u, β n ω⟫) ∧
    (∀ j, μ[(fun ω ↦ ⟪u, β (j + 1) ω⟫ - ⟪u, β j ω⟫) | G j] =ᵐ[μ] 0) ∧
    (∀ j, μ[crossChange β u v j (j + 1) | G j] =ᵐ[μ] entry V u v j - entry V u v (j + 1)) ∧
    (∑ j ∈ Ico n N, μ[crossChange β u v j (j + 1) | G j]) =ᵐ[μ]
      entry V u v n - entry V u v N ∧
    μ[crossChange β u v n N | ℱ n] =ᵐ[μ]
      (∑ j ∈ Ico n N, μ[crossChange β u v j (j + 1) | ℱ n]) ∧
    μ[crossChange β u v n N | ℱ n] =ᵐ[μ] entry V u v n - μ[entry V u v N | ℱ n] := by
  have hg' (j : ℕ) : G j ≤ m₀ := (hG j).le.trans (hZ j).comap_le
  have hs (j : ℕ) := conditional_score (hZ j) (hr j) (hmd j) (hd j) (hlaw j)
  have h (t : H) := simulated_design hg hg' hβ hV hnew hx hw hβ₀ hV₀ hA hAV hVA hp hw'
    (d := fun j ω ↦ d j (Z j ω)) (fun j ω ↦ hd j (Z j ω)) hstep
    (fun j ↦ (hs j).1) (fun j ↦ by rw [hG]; exact (hs j).2.1)
    (fun j ↦ by rw [hG]; exact (hs j).2.2) t hn
  have hi (j : ℕ) (t : H) := (h t).1 j
  have hv (j : ℕ) (t : H) := (h t).2.1 j
  have hinc (j : ℕ) :
      μ[crossChange β u v j (j + 1) | G j] =ᵐ[μ] entry V u v j - entry V u v (j + 1) :=
    covariation_step (hg' j) (hnew j) (hp j) (hp (j + 1)) (hi j) (hi (j + 1))
      (hv (j + 1)) (fun t ↦ (h t).2.2.2.1 j) u v
  have hend : μ[crossChange β u v n N | ℱ n] =ᵐ[μ]
      entry V u v n - μ[entry V u v N | ℱ n] :=
    covariation_horizon (ℱ n) (hp n) (hp N) (hi n) (hi N) (hv N)
      (fun t ↦ (h t).2.2.2.2.1) (fun t ↦ (h t).2.2.2.2.2) u v
  have hz (j : ℕ) : Integrable (crossChange β u v j (j + 1)) μ :=
    ((hi (j + 1) u).sub (hi j u)).integrable_mul ((hi (j + 1) v).sub (hi j v))
  have ha : StronglyAdapted ℱ (entry V u v) := fun j ↦
    stronglyMeasurable_const.inner (applied_measurable (hV j) stronglyMeasurable_const)
  have ht := sum_steps hg hg' hz (fun j ↦ integrable_entry (hp j) (hv j) u v) ha hinc hn
  exact ⟨(h u).2.2.2.2.1, (h u).2.2.1, hinc, ht.1, hend.trans ht.2.2.symm, hend⟩

end CovarianceLoss.HilbertCoupling.RandomDesign
