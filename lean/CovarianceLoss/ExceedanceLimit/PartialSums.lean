import CovarianceLoss.ExceedanceCounts.SmallThresholds
import CovarianceLoss.ExceedanceLimit.BlockSums
import CovarianceLoss.ExceedanceLimit.BrownianPath
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi















namespace CovarianceLoss.ExceedanceLimit

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.ExceedanceCounts
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Product

variable {ι Ω Ω' F : Type*} {l : Filter ι} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {m' : MeasurableSpace Ω'} {ν : Measure Ω'} [IsProbabilityMeasure ν]
  [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {k : ℕ}



theorem tendstoInDistribution_of_map_eq_pi {X : ι → Ω → Fin k → F} {Y : Fin k → ι → Ω → F}
    {Z : Ω' → Fin k → F} {W : Fin k → Ω' → F} (hX : ∀ i, AEMeasurable (X i) μ)
    (hZ : AEMeasurable Z ν)
    (h1 : ∀ᶠ i in l, μ.map (X i) = Measure.pi fun j => μ.map (Y j i))
    (h2 : ν.map Z = Measure.pi fun j => ν.map (W j))
    (h : ∀ j, TendstoInDistribution (Y j) l (W j) (fun _ => μ) ν) :
    TendstoInDistribution X l Z (fun _ => μ) ν := by
  refine ⟨hX, hZ, ?_⟩
  have h3 := (ProbabilityMeasure.continuous_pi.tendsto
    fun j => (ν.map (W j)).toProbabilityMeasure).comp (tendsto_pi_nhds.2 fun j => (h j).tendsto)
  have h4 : (ν.map Z).toProbabilityMeasure =
      ProbabilityMeasure.pi fun j => (ν.map (W j)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (by
      rw [Measure.coe_toProbabilityMeasure, h2]
      rfl)
  rw [h4]
  refine h3.congr' ?_
  filter_upwards [h1] with i hi
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [Measure.coe_toProbabilityMeasure, hi]
  rfl

end Product

 
theorem tendsto_ceil_div_mul_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun t : ℝ => (⌈x / t⌉₊ : ℝ) * t) (𝓝[>] 0) (𝓝 x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · exact tendsto_ceil_div_mul hx

theorem monotone_cons_zero {k : ℕ} {x : Fin k → ℝ} (hx : Monotone x) (h0 : ∀ j, 0 ≤ x j) :
    Monotone (Fin.cons 0 x : Fin (k + 1) → ℝ) := by
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · intro _
    refine Fin.cases le_rfl (fun j' => ?_) j
    exact h0 j'
  · refine Fin.cases ?_ (fun j' h => ?_) j
    · intro h
      exact absurd h (by simp)
    · exact hx (Fin.succ_le_succ_iff.1 h)

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {Ω' : Type*} {m' : MeasurableSpace Ω'}
  {ν : Measure Ω'} [IsProbabilityMeasure ν] {B : ℝ≥0 → Ω' → H} {k : ℕ} {x : Fin k → ℝ}



theorem tendstoInDistribution_partialSums (hB : IsBrownianPath ν (featureCovariance P Φ) B)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P) (hx : Monotone x) (h0 : ∀ j, 0 ≤ x j) :
    TendstoInDistribution
      (fun t ω (j : Fin k) => √t • featureSum (fun y => Φ y - ∫ y, Φ y ∂P) ⌈x j / t⌉₊ ω) (𝓝[>] 0)
      (fun ω j => B (x j).toNNReal ω) (fun _ => Measure.infinitePi fun _ : ℕ => P) ν := by
  set Ψ : E → H := fun y => Φ y - ∫ y, Φ y ∂P with hΨd
  have hΨ : Measurable Ψ := hΦ.measurable.sub_const _
  set y : Fin (k + 1) → ℝ := Fin.cons 0 x with hy
  have hy0 : y 0 = 0 := rfl
  have hys (j : Fin k) : y j.succ = x j := rfl
  have hym : Monotone y := monotone_cons_zero hx h0
  have hyn (j : Fin (k + 1)) : 0 ≤ y j := hy0.symm.trans_le (hym (Fin.zero_le j))
  set n : ℝ → Fin (k + 1) → ℕ := fun t j => ⌈y j / t⌉₊ with hn
  have hnm {t : ℝ} (ht : 0 < t) : Monotone (n t) := fun i j hij =>
    Nat.ceil_mono (div_le_div_of_nonneg_right (hym hij) ht.le)
  have hfs (m : ℕ) : Measurable (featureSum Ψ m) :=
    Finset.measurable_fun_sum _ fun i _ => hΨ.comp (measurable_pi_apply i)
  have hB1 := hB.measurable_eval 1
  have hG (u : H) : ν.map (fun ω => ⟪u, B 1 ω⟫) =
      gaussianReal 0 (featureVariance P fun y => ⟪u, Φ y⟫).toNNReal := by
    rw [hB.map_inner_eval 1 u, NNReal.coe_one, one_mul, featureCovariance_diagonal hi]
  have hδ (j : Fin k) : 0 ≤ y j.succ - y j.castSucc :=
    sub_nonneg.2 (hym (Fin.castSucc_le_succ j))
  have hm (j : Fin k) : Tendsto (fun t => ((n t j.succ - n t j.castSucc : ℕ) : ℝ) * t) (𝓝[>] 0)
      (𝓝 (y j.succ - y j.castSucc)) := by
    refine ((tendsto_ceil_div_mul_of_nonneg (hyn j.succ)).sub
      (tendsto_ceil_div_mul_of_nonneg (hyn j.castSucc))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Nat.cast_sub (hnm ht (Fin.castSucc_le_succ j)), sub_mul]
  have h1 := tendstoInDistribution_of_map_eq_pi (l := 𝓝[>] (0 : ℝ))
    (μ := Measure.infinitePi fun _ : ℕ => P) (ν := ν)
    (X := fun t ω (j : Fin k) =>
      √t • (featureSum Ψ (n t j.succ) ω - featureSum Ψ (n t j.castSucc) ω))
    (Y := fun j t ω => √t • featureSum Ψ (n t j.succ - n t j.castSucc) ω)
    (Z := fun ω (j : Fin k) => B (y j.succ).toNNReal ω - B (y j.castSucc).toNNReal ω)
    (W := fun j ω => √(y j.succ - y j.castSucc) • B 1 ω)
    (fun t => (Measurable.of_eval fun j => ((hfs _).sub (hfs _)).const_smul _).aemeasurable)
    (Measurable.of_eval fun j =>
      (hB.measurable_eval _).sub (hB.measurable_eval _)).aemeasurable ?_ ?_
    fun j => tendstoInDistribution_sqrt_smul_featureSum hΦ hi hB1.aemeasurable hG (hδ j) (hm j)
  · have h2 : Continuous fun (w : Fin k → H) (j : Fin k) => ∑ i ∈ Iic j, w i := by fun_prop
    have h3 := h1.continuous_comp h2
    have h4 : (fun (t : ℝ) (ω : ℕ → E) (j : Fin k) => √t • featureSum Ψ ⌈x j / t⌉₊ ω) =
        fun t => (fun (w : Fin k → H) (j : Fin k) => ∑ i ∈ Iic j, w i) ∘ fun ω (j : Fin k) =>
          √t • (featureSum Ψ (n t j.succ) ω - featureSum Ψ (n t j.castSucc) ω) := by
      funext t ω j
      rw [Function.comp_apply, ← Finset.smul_sum,
        Fin.sum_Iic_sub j fun i => featureSum Ψ (n t i) ω]
      have h5 : n t 0 = 0 := by simp [hn, hy0]
      have h6 : featureSum Ψ 0 ω = 0 := Finset.sum_range_zero _
      rw [h5, h6, sub_zero]
      rfl
    rw [h4]
    refine tendstoInDistribution_of_map_eq h3
      (Measurable.of_eval fun j => hB.measurable_eval _).aemeasurable (Measure.map_congr ?_)
    filter_upwards [hB.zero] with ω hω
    funext j
    rw [Function.comp_apply, Fin.sum_Iic_sub j fun i => B (y i).toNNReal ω, hy0,
      Real.toNNReal_zero, hω, sub_zero, hys]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have h5 : Measurable fun (ω : ℕ → E) (j : Fin k) =>
        featureSum Ψ (n t j.succ) ω - featureSum Ψ (n t j.castSucc) ω :=
      Measurable.of_eval fun j => (hfs _).sub (hfs _)
    have h6 : Measurable fun (w : Fin k → H) (j : Fin k) => √t • w j :=
      Measurable.of_eval fun j => (measurable_pi_apply j).const_smul _
    have h7 := congrArg (Measure.map fun (w : Fin k → H) (j : Fin k) => √t • w j)
      (map_blockSums (P := P) (hnm ht) hΨ)
    rw [Measure.map_map h6 h5, Measure.pi_map_pi fun j =>
      (measurable_const_smul (√t)).aemeasurable] at h7
    refine h7.trans (congrArg Measure.pi (funext fun j => ?_))
    rw [Measure.map_map (measurable_const_smul (√t)) (hfs _)]
    rfl
  · have h5 := (hB.indep k (fun j => (y j).toNNReal)
      fun i j hij => Real.toNNReal_le_toNNReal (hym hij)).map_fun_eq_pi_map
        fun j => ((hB.measurable_eval _).sub (hB.measurable_eval _)).aemeasurable
    refine h5.trans (congrArg Measure.pi (funext fun j => ?_))
    have h6 := hB.map_increment
      (Real.toNNReal_le_toNNReal (hym (Fin.castSucc_le_succ j)))
    rwa [Real.coe_toNNReal _ (hyn _), Real.coe_toNNReal _ (hyn _)] at h6

end CovarianceLoss.ExceedanceLimit
