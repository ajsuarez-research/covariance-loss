import CovarianceLoss.GeneralGains.DirectingMean
import CovarianceLoss.RefiningStrategies.Strategies





















namespace CovarianceLoss.RefiningStrategies

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.GeneralGains CovarianceLoss.Intervention
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {ν : Measure E} {K : ℕ → Kernel E E}
  {q : ∀ n, (Fin n → E) → ℝ} {Q : ∀ n, Kernel (Fin n → E) E}

 
noncomputable def pathLimit (ν : Measure E) (K : ℕ → Kernel E E) (q : ∀ n, (Fin n → E) → ℝ)
    (ω : ℕ → E) : Measure E :=
  limitLaw (fun n => q n (samplePrefix n ω)) (fun n => K n (ω n)) ν

 
theorem pathLimit_absolutelyContinuous (hK : ∀ n y, K n y ≪ ν) (ω : ℕ → E) :
    pathLimit ν K q ω ≪ ν :=
  MixingSteps.limitLaw_absolutelyContinuous (p := fun _ => ν) .rfl fun n => hK n (ω n)





theorem exists_tendsto_half_tvDist_of_history {α : ∀ n, Kernel (Fin (n + 1) → E) E}
    [∀ n, IsMarkovKernel (α n)] [∀ n, IsMarkovKernel (Q n)] (h0 : ∀ n x, 0 ≤ q n x)
    (h1 : ∀ n x, q n x ≤ 1)
    (hQ : ∀ n x y, Q (n + 1) (prefixStep n (x, y)) =
      ENNReal.ofReal (q n x) • Q n x + ENNReal.ofReal (1 - q n x) • α n (prefixStep n (x, y)))
    (ω : ℕ → E) (hs : Summable fun n => 1 - q n (samplePrefix n ω)) :
    ∃ m : Measure E, IsProbabilityMeasure m ∧
      (∀ n, tvDist (Q n (samplePrefix n ω)) m / 2 ≤
        ∑' i, (1 - q (n + i) (samplePrefix (n + i) ω))) ∧
      Tendsto (fun n => tvDist (Q n (samplePrefix n ω)) m / 2) atTop (𝓝 0) := by
  have h : MixingSteps (fun n => q n (samplePrefix n ω)) (fun n => α n (samplePrefix (n + 1) ω))
      fun n => Q n (samplePrefix n ω) :=
    { nonneg := fun n => h0 n _
      le_one := fun n => h1 n _
      succ := fun n => by
        rw [samplePrefix_succ]
        exact hQ n (samplePrefix n ω) (ω n) }
  exact ⟨_, h.isProbabilityMeasure_limitLaw hs, fun n => (h.half_tvDist_limitLaw_le hs n).trans
    (one_sub_tailProd_le hs h.nonneg h.le_one n), h.tendsto_half_tvDist_limitLaw hs⟩

namespace IsStrategy

variable [IsProbabilityMeasure ν] [∀ n, IsMarkovKernel (K n)]



theorem half_tvDist_pathLimit_le (h : IsStrategy ν K q Q) (ω : ℕ → E)
    (hs : Summable fun n => 1 - q n (samplePrefix n ω)) :
    IsProbabilityMeasure (pathLimit ν K q ω) ∧
      (∀ n, tvDist (Q n (samplePrefix n ω)) (pathLimit ν K q ω) / 2 ≤
        ∑' i, (1 - q (n + i) (samplePrefix (n + i) ω))) ∧
      Tendsto (fun n => tvDist (Q n (samplePrefix n ω)) (pathLimit ν K q ω) / 2) atTop (𝓝 0) := by
  have := h.isMarkovKernel
  have h1 := h.mixingSteps ω
  have h2 : pathLimit ν K q ω = limitLaw (fun n => q n (samplePrefix n ω)) (fun n => K n (ω n))
      (Q 0 (samplePrefix 0 ω)) := by rw [h.zero, pathLimit]
  rw [h2]
  exact ⟨h1.isProbabilityMeasure_limitLaw hs, fun n => (h1.half_tvDist_limitLaw_le hs n).trans
    (one_sub_tailProd_le hs h1.nonneg h1.le_one n), h1.tendsto_half_tvDist_limitLaw hs⟩




theorem exists_tendsto_half_tvDist (h : IsStrategy ν K q Q) (ω : ℕ → E)
    (hs : Summable fun n => 1 - q n (samplePrefix n ω)) :
    ∃ m : Measure E, IsProbabilityMeasure m ∧
      Tendsto (fun n => tvDist (Q n (samplePrefix n ω)) m / 2) atTop (𝓝 0) :=
  ⟨pathLimit ν K q ω, (h.half_tvDist_pathLimit_le ω hs).1, (h.half_tvDist_pathLimit_le ω hs).2.2⟩

variable [StandardBorelSpace E] {P : Measure (ℕ → E)} [IsProbabilityMeasure P]
  {M : Kernel (ℕ → E) E} [IsMarkovKernel M]



theorem ae_eq_pathLimit (h : IsStrategy ν K q Q) (hM : IsDirectingMeasure P Q M) :
    ∀ᵐ ω ∂P, (Summable fun n => 1 - q n (samplePrefix n ω)) → M ω = pathLimit ν K q ω := by
  classical
  have := h.isMarkovKernel
  have h1 : ∀ᵐ ω ∂P, M ω = if Summable fun n => 1 - q n (samplePrefix n ω)
      then pathLimit ν K q ω else M ω := by
    refine ae_eq_of_forall_measurableSet (fun ω => inferInstance) fun B hB => ?_
    filter_upwards [hM.ae_tendsto hB (integrable_kernel_real hB)] with ω hω
    split_ifs with hs
    · obtain ⟨h2, -, h3⟩ := h.half_tvDist_pathLimit_le ω hs
      have h4 : Tendsto (fun n => (Q n (samplePrefix n ω)).real B) atTop
          (𝓝 ((pathLimit ν K q ω).real B)) :=
        tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
          (fun n => abs_real_sub_le_half_tvDist _ _ hB) h3)
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
        (tendsto_nhds_unique hω h4)
    · rfl
  filter_upwards [h1] with ω hω hs
  rwa [ite_eq_left hs] at hω




theorem ae_tendsto_half_tvDist_directing (h : IsStrategy ν K q Q) (hK : ∀ n y, K n y ≪ ν)
    (hM : IsDirectingMeasure P Q M) :
    ∀ᵐ ω ∂P, (Summable fun n => 1 - q n (samplePrefix n ω)) →
      M ω ≪ ν ∧ Tendsto (fun n => tvDist (Q n (samplePrefix n ω)) (M ω) / 2) atTop (𝓝 0) := by
  filter_upwards [h.ae_eq_pathLimit hM] with ω hω hs
  rw [hω hs]
  exact ⟨pathLimit_absolutelyContinuous hK ω, (h.half_tvDist_pathLimit_le ω hs).2.2⟩

end IsStrategy

end CovarianceLoss.RefiningStrategies
