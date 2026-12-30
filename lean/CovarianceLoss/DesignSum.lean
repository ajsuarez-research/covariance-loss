import CovarianceLoss.ConditionalPolarization
import CovarianceLoss.SimulatedDesign
import CovarianceLoss.ExpectedDeficit

open MeasureTheory ProbabilityTheory Filter InnerProductSpace Finset
open scoped RealInnerProductSpace Real

namespace CovarianceLoss.HilbertCoupling.RandomDesign

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ℱ : Filtration ℕ m₀} {G : ℕ → MeasurableSpace Ω}

theorem sum_steps (hg : ∀ j, ℱ j ≤ G j) (hg' : ∀ j, G j ≤ m₀)
    {Z A : ℕ → Ω → ℝ} (iz : ∀ j, Integrable (Z j) μ) (ia : ∀ j, Integrable (A j) μ)
    (ha : StronglyAdapted ℱ A)
    (h : ∀ j, μ[Z j | G j] =ᵐ[μ] A j - A (j + 1)) {n N : ℕ} (hn : n ≤ N) :
    (∑ j ∈ Ico n N, μ[Z j | G j]) =ᵐ[μ] A n - A N ∧
    μ[∑ j ∈ Ico n N, Z j | ℱ n] =ᵐ[μ] (∑ j ∈ Ico n N, μ[Z j | ℱ n]) ∧
    (∑ j ∈ Ico n N, μ[Z j | ℱ n]) =ᵐ[μ] A n - μ[A N | ℱ n] := by
  have ht : (∑ j ∈ Ico n N, μ[Z j | G j]) =ᵐ[μ] A n - A N := by
    filter_upwards [ae_all_iff.2 h] with ω hω
    simp only [Finset.sum_apply, Pi.sub_apply]
    rw [← neg_sub, ← sum_Ico_sub (fun j ↦ A j ω) hn, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [neg_sub]
    exact hω j
  have hs := (condExp_congr_ae (m := ℱ n) ht).trans (condExp_sub (ia n) (ia N) (ℱ n))
  rw [condExp_of_stronglyMeasurable (ℱ.le n) (ha n) (ia n)] at hs
  have hu := (condExp_finsetSum (s := Ico n N) (f := fun j ↦ μ[Z j | G j])
    (fun _ _ ↦ integrable_condExp) (ℱ n)).symm.trans hs
  refine ⟨ht, condExp_finsetSum (fun j _ ↦ iz j) (ℱ n), EventuallyEq.trans ?_ hu⟩
  have hr (j : ℕ) : ∀ᵐ ω ∂μ, n ≤ j → μ[Z j | ℱ n] ω = μ[μ[Z j | G j] | ℱ n] ω := by
    by_cases hj : n ≤ j
    · exact ((condExp_condExp_of_le ((ℱ.mono hj).trans (hg j)) (hg' j)
        (μ := μ) (f := Z j)).symm).mono fun _ hω _ ↦ hω
    · exact ae_of_all _ fun _ hnj ↦ (hj hnj).elim
  filter_upwards [ae_all_iff.2 hr] with ω hω
  simp only [Finset.sum_apply]
  exact sum_congr rfl fun j hj ↦ hω j (mem_Ico.mp hj).1

omit [IsProbabilityMeasure μ] in
theorem integrable_entry {V : Ω → H →L[ℝ] H} (hp : ∀ ω, (V ω).IsPositive)
    (hi : ∀ u : H, Integrable (fun ω ↦ ⟪u, V ω u⟫) μ) (u v : H) :
    Integrable (fun ω ↦ ⟪u, V ω v⟫) μ := by
  have h (w : H) : Integrable (fun ω ↦ ⟪V ω w, w⟫) μ :=
    (hi w).congr (ae_of_all _ fun ω ↦ real_inner_comm _ _)
  exact (integrable_polarized (ae_of_all _ hp) h v u).congr
    (ae_of_all _ fun ω ↦ real_inner_comm _ _)

theorem covariation_step {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X Y : Ω → H} {V W : Ω → H →L[ℝ] H} (hW : StronglyMeasurable[m] W)
    (hp : ∀ ω, (V ω).IsPositive) (hq : ∀ ω, (W ω).IsPositive)
    (ix : ∀ u : H, MemLp (fun ω ↦ ⟪u, X ω⟫) 2 μ)
    (iy : ∀ u : H, MemLp (fun ω ↦ ⟪u, Y ω⟫) 2 μ)
    (iw : ∀ u : H, Integrable (fun ω ↦ ⟪u, W ω u⟫) μ)
    (hdiag : ∀ u : H, μ[(fun ω ↦ (⟪u, Y ω⟫ - ⟪u, X ω⟫) ^ 2) | m] =ᵐ[μ]
      fun ω ↦ ⟪u, V ω u⟫ - ⟪u, W ω u⟫) (u v : H) :
    μ[(fun ω ↦ (⟪u, Y ω⟫ - ⟪u, X ω⟫) * (⟪v, Y ω⟫ - ⟪v, X ω⟫)) | m] =ᵐ[μ]
      fun ω ↦ ⟪u, V ω v⟫ - ⟪u, W ω v⟫ := by
  have he (s t : H) : μ[(fun ω ↦ ⟪s, W ω t⟫) | m] = (fun ω ↦ ⟪s, W ω t⟫) :=
    condExp_of_stronglyMeasurable hm
      (stronglyMeasurable_const.inner (applied_measurable hW stronglyMeasurable_const))
      (integrable_entry hq iw s t)
  have hxy (s : H) : MemLp (fun ω ↦ ⟪s, Y ω - X ω⟫) 2 μ := by
    simp only [inner_sub_right]
    exact (iy s).sub (ix s)
  have h := covariance_drop m hp hq hxy iw (fun s ↦ by
    simp only [inner_sub_right, he]
    exact hdiag s) u v
  simp only [inner_sub_right, he] at h
  exact h

omit [IsProbabilityMeasure μ] in
theorem covariation_horizon (m : MeasurableSpace Ω)
    {X Y : Ω → H} {V W : Ω → H →L[ℝ] H}
    (hp : ∀ ω, (V ω).IsPositive) (hq : ∀ ω, (W ω).IsPositive)
    (ix : ∀ u : H, MemLp (fun ω ↦ ⟪u, X ω⟫) 2 μ)
    (iy : ∀ u : H, MemLp (fun ω ↦ ⟪u, Y ω⟫) 2 μ)
    (iw : ∀ u : H, Integrable (fun ω ↦ ⟪u, W ω u⟫) μ)
    (hmean : ∀ u : H, μ[(fun ω ↦ ⟪u, Y ω⟫) | m] =ᵐ[μ] (fun ω ↦ ⟪u, X ω⟫))
    (hdiag : ∀ u : H, Var[(fun ω ↦ ⟪u, Y ω⟫); μ | m] =ᵐ[μ]
      (fun ω ↦ ⟪u, V ω u⟫) - μ[(fun ω ↦ ⟪u, W ω u⟫) | m]) (u v : H) :
    μ[(fun ω ↦ (⟪u, Y ω⟫ - ⟪u, X ω⟫) * (⟪v, Y ω⟫ - ⟪v, X ω⟫)) | m] =ᵐ[μ]
      (fun ω ↦ ⟪u, V ω v⟫) - μ[(fun ω ↦ ⟪u, W ω v⟫) | m] := by
  have hxy (s : H) : MemLp (fun ω ↦ ⟪s, Y ω - X ω⟫) 2 μ := by
    simp only [inner_sub_right]
    exact (iy s).sub (ix s)
  have h := covariance_drop m hp hq hxy iw (fun s ↦ by
    refine EventuallyEq.trans (condExp_congr_ae ?_) (hdiag s)
    filter_upwards [hmean s] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply, inner_sub_right, hω]) u v
  simp only [inner_sub_right] at h
  exact h

end CovarianceLoss.HilbertCoupling.RandomDesign
