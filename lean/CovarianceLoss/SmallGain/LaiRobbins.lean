import CovarianceLoss.SmallGain.CriticalLimit
import Mathlib.Probability.BorelCantelli

























namespace CovarianceLoss.SmallGain

open MeasureTheory ProbabilityTheory Filter Finset BergerCorollary
open scoped Topology ENNReal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {M : ℝ → ℝ}
  {θ β B σ : ℝ} {x b ε : ℕ → Ω → ℝ}



structure IsIidNoise (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (ε : ℕ → Ω → ℝ) (σ : ℝ) : Prop where
  adapted : ∀ i, Measurable[ℱ (i + 1)] (ε (i + 1))
  indep : ∀ i, Indep (MeasurableSpace.comap (ε (i + 1)) inferInstance) (ℱ i) μ
  identDistrib : ∀ i, IdentDistrib (ε (i + 1)) (ε 1) μ μ
  memLp : MemLp (ε 1) 2 μ
  mean : ∫ ω, ε 1 ω ∂μ = 0
  variance : ∫ ω, ε 1 ω ^ 2 ∂μ = σ ^ 2

namespace IsIidNoise

theorem measurable (h : IsIidNoise μ ℱ ε σ) (i : ℕ) : Measurable (ε (i + 1)) :=
  (h.adapted i).mono (ℱ.le _) le_rfl

variable [IsProbabilityMeasure μ]

 
theorem condExp_comp (h : IsIidNoise μ ℱ ε σ) {g : ℝ → ℝ} (hg : Measurable g) (i : ℕ) :
    μ[fun ω => g (ε (i + 1) ω) | ℱ i] =ᵐ[μ] fun _ => ∫ ω, g (ε 1 ω) ∂μ := by
  have h1 := condExp_indep_eq (μ := μ) (f := fun ω => g (ε (i + 1) ω)) (h.measurable i).comap_le
    (ℱ.le i) (hg.comp (comap_measurable _)).stronglyMeasurable (h.indep i)
  refine h1.trans (ae_of_all _ fun _ => ?_)
  exact ((h.identDistrib i).comp hg).integral_eq

theorem condMean_comp (h : IsIidNoise μ ℱ ε σ) {g : ℝ → ℝ} (hg : Measurable g)
    (h0 : ∀ t, 0 ≤ g t) (hi : Integrable (fun ω => g (ε 1 ω)) μ) (i : ℕ) :
    condMean μ (ℱ i) (fun ω => g (ε (i + 1) ω)) =ᵐ[μ] fun _ => ∫ ω, g (ε 1 ω) ∂μ :=
  (condMean_eq_condExp (((h.identDistrib i).comp hg).integrable_iff.2 hi) fun _ => h0 _).trans
    (h.condExp_comp hg i)

omit [IsProbabilityMeasure μ] in
theorem memLp_noise (h : IsIidNoise μ ℱ ε σ) (i : ℕ) : MemLp (ε (i + 1)) 2 μ :=
  (h.identDistrib i).memLp_iff.2 h.memLp

theorem localDifferences (h : IsIidNoise μ ℱ ε σ) : LocalDifferences μ ℱ ε where
  adapted i := (h.adapted i).stronglyMeasurable
  finite i := by
    refine condLExp_ne_top ?_
    have h1 := (h.memLp_noise i).norm.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  centred i A hA _ := by
    have h1 : μ[ε (i + 1) | ℱ i] =ᵐ[μ] fun _ => ∫ ω, ε 1 ω ∂μ := h.condExp_comp measurable_id i
    rw [← setIntegral_condExp (ℱ.le i) ((h.memLp_noise i).integrable one_le_two) hA,
      integral_congr_ae (ae_restrict_of_ae h1), h.mean, integral_zero]

 
theorem ae_condSq_eq (h : IsIidNoise μ ℱ ε σ) : ∀ᵐ ω ∂μ, ∀ i, condSq μ ℱ ε i ω = σ ^ 2 := by
  refine ae_all_iff.2 fun i => ?_
  have h1 := h.condMean_comp (measurable_id.pow_const 2) (fun t => sq_nonneg t)
    h.memLp.integrable_sq i
  filter_upwards [h1] with ω hω
  rw [condSq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact hω.trans h.variance

omit [IsProbabilityMeasure μ] in
 
theorem tendsto_integral_largeSq {X : Ω → ℝ} (hX : MemLp X 2 μ) (hm : Measurable X) :
    Tendsto (fun n : ℕ => ∫ ω, largeSq X n ω ∂μ) atTop (𝓝 0) := by
  have h1 := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun (n : ℕ) => largeSq X n)
    (f := fun _ => (0 : ℝ)) (fun ω => X ω ^ 2)
    (fun n => (measurable_largeSq hm n).aestronglyMeasurable) hX.integrable_sq
    (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · simpa using h1
  · rw [Real.norm_of_nonneg (largeSq_nonneg _ _ _)]
    exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) ω
  · obtain ⟨N, hN⟩ := exists_nat_gt |X ω|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (Set.indicator_of_notMem (fun h2 : (n : ℝ) ≤ |X ω| => ?_) _).symm
    have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith

theorem tailSquares (h : IsIidNoise μ ℱ ε σ) : TailSquares μ ℱ ε := by
  intro δ hδ
  have h1 := tendsto_integral_largeSq h.memLp (h.measurable 0)
  obtain ⟨n, hn⟩ := (h1.eventually_le_const hδ).exists
  refine ⟨n, ?_⟩
  have h2 : ∀ᵐ ω ∂μ, ∀ i, condMean μ (ℱ i) (largeSq (ε (i + 1)) n) ω =
      ∫ ω, largeSq (ε 1) n ω ∂μ := ae_all_iff.2 fun i =>
    h.condMean_comp (g := {t : ℝ | (n : ℝ) ≤ |t|}.indicator fun t => t ^ 2)
      ((measurable_id.pow_const 2).indicator
        (measurableSet_le measurable_const continuous_abs.measurable))
      (fun t => Set.indicator_nonneg (fun _ _ => sq_nonneg _) t)
      (h.memLp.integrable_sq.indicator
        (measurableSet_le measurable_const (continuous_abs.measurable.comp (h.measurable 0)))) i
  filter_upwards [h2] with ω hω
  exact Eventually.of_forall fun i => (hω i).trans_le hn

end IsIidNoise




theorem isIidNoise_natural {f : ℕ → Ω → ℝ} (hf : ∀ i, StronglyMeasurable (f i))
    (hindep : iIndepFun f μ) (hident : ∀ i, IdentDistrib (f (i + 1)) (f 1) μ μ)
    (hL : MemLp (f 1) 2 μ) (hmean : ∫ ω, f 1 ω ∂μ = 0) (hvar : ∫ ω, f 1 ω ^ 2 ∂μ = σ ^ 2) :
    IsIidNoise μ (Filtration.natural f hf) f σ where
  adapted i := (Filtration.stronglyAdapted_natural hf (i + 1)).measurable
  indep i := hindep.indep_comap_natural_of_lt hf i.lt_succ_self
  identDistrib := hident
  memLp := hL
  mean := hmean
  variance := hvar

 
structure LaiRobbinsScheme (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (M : ℝ → ℝ) (B σ : ℝ)
    (x b ε : ℕ → Ω → ℝ) : Prop where
  noise : IsIidNoise μ ℱ ε σ
  measurable_regression : Measurable M
  start : Measurable[ℱ 0] (x 1)
  gain : ∀ i, Measurable[ℱ i] (b (i + 1))
  gain_pos : ∀ i ω, 0 < b (i + 1) ω
  gain_lim : ∀ᵐ ω ∂μ, Tendsto (fun i => b i ω) atTop (𝓝 B)
  step : ∀ (i : ℕ) (ω : Ω), x (i + 2) ω =
    x (i + 1) ω - (M (x (i + 1) ω) + ε (i + 1) ω) / ((i + 1) * b (i + 1) ω)

namespace LaiRobbinsScheme

theorem measurable_state (h : LaiRobbinsScheme μ ℱ M B σ x b ε) (i : ℕ) :
    Measurable[ℱ i] (x (i + 1)) := by
  induction i with
  | zero => exact h.start
  | succ i ih =>
    have h1 : Measurable[ℱ (i + 1)] (x (i + 1)) := ih.mono (ℱ.mono i.le_succ) le_rfl
    have h2 : Measurable[ℱ (i + 1)] (b (i + 1)) := (h.gain i).mono (ℱ.mono i.le_succ) le_rfl
    have h3 : x (i + 1 + 1) = fun ω => x (i + 1) ω -
        (M (x (i + 1) ω) + ε (i + 1) ω) / ((i + 1) * b (i + 1) ω) := funext (h.step i)
    rw [h3]
    exact h1.sub (((h.measurable_regression.comp h1).add (h.noise.adapted i)).div
      (h2.const_mul _))

variable [IsProbabilityMeasure μ]

theorem quasiAdaptive (h : LaiRobbinsScheme μ ℱ M B σ x b ε) : QuasiAdaptive μ ℱ M B x b ε where
  state := h.measurable_state
  gain := h.gain
  gain_pos i := ae_of_all _ (h.gain_pos i)
  gain_lim := h.gain_lim
  noise := h.noise.localDifferences
  bounded := by
    filter_upwards [h.noise.ae_condSq_eq] with ω hω
    exact ⟨σ ^ 2, fun i => (hω i).le⟩
  step i := ae_of_all _ (h.step i)

 
theorem ae_tendsto_state (h : LaiRobbinsScheme μ ℱ M B σ x b ε) (hB : 0 < B)
    (hM : RegressionFunction M θ β) : ∀ᵐ ω ∂μ, Tendsto (fun n => x n ω) atTop (𝓝 θ) :=
  h.quasiAdaptive.ae_tendsto_state hB hM.toRestoring



theorem theorem4_ii (h : LaiRobbinsScheme μ ℱ M B σ x b ε) (hM : RegressionFunction M θ β)
    (hγ : 2 * β < B) {η κ : ℝ} (hη : 0 < η) (hH : HasHolderSlope M θ β η) (hκ : 0 < κ)
    (hb : HasGainRate μ b B κ) :
    ∃ z : Ω → ℝ, Measurable z ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ) ^ (β / B) * (x n ω - θ)) atTop (𝓝 (z ω))) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ range n, (x (i + 1) ω - θ) ^ 2) /
        (n : ℝ) ^ (1 - 2 * (β / B))) atTop (𝓝 (z ω ^ 2 / (1 - 2 * (β / B)))) := by
  have hB : 0 < B := by linarith [hM.slope_pos]
  have h1 : β / B < 1 / 2 := by
    rw [div_lt_iff₀ hB]
    linarith
  obtain ⟨z, hz, h2⟩ := h.quasiAdaptive.exists_limit hB hM h1 hη hH hκ hb
  refine ⟨z, hz, h2, ?_⟩
  filter_upwards [h2] with ω hω
  exact tendsto_cost (x := fun n => x n ω) h1 hω

variable {Ω' : Type*} {m' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]
  {Z : Ω' → ℝ}




theorem theorem4_iii (h : LaiRobbinsScheme μ ℱ M B σ x b ε) (hM : RegressionFunction M θ β)
    (hγ : B = 2 * β) {η κ : ℝ} (hη : 0 < η) (hH : HasHolderSlope M θ β η) (hκ : 0 < κ)
    (hb : HasGainRate μ b B κ) (hZ : HasLaw Z (gaussianReal 0 (σ ^ 2 / B ^ 2).toNNReal) P) :
    TendstoInDistribution (fun (n : ℕ) ω =>
      √(((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)) * (x (n + 1) ω - θ)) atTop Z (fun _ => μ) P := by
  have hβ := hM.slope_pos
  refine h.quasiAdaptive.tendstoInDistribution_critical (by linarith) hM ?_ hη hH hκ hb
    (sq_nonneg σ) ?_ h.noise.tailSquares hZ
  · rw [hγ]
    field_simp
  · filter_upwards [h.noise.ae_condSq_eq] with ω hω
    simp only [hω]
    exact tendsto_const_nhds

end LaiRobbinsScheme

end CovarianceLoss.SmallGain
