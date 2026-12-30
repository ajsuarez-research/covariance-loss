import CovarianceLoss.GaussianInterval.VariationBounds


















namespace CovarianceLoss.RefiningStrategies

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

section Products

variable {g : ℕ → ℝ}

 
noncomputable def tailProd (g : ℕ → ℝ) (i : ℕ) : ℝ :=
  ⨅ n, ∏ j ∈ range n, g (i + j)

theorem prod_mem_Icc (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) (i n : ℕ) :
    ∏ j ∈ range n, g (i + j) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun _ _ => h0 _, prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _⟩

theorem tendsto_tailProd (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) (i : ℕ) :
    Tendsto (fun n => ∏ j ∈ range n, g (i + j)) atTop (𝓝 (tailProd g i)) := by
  refine tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => ?_)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (prod_mem_Icc h0 h1 i n).1⟩
  rw [prod_range_succ]
  exact mul_le_of_le_one_right (prod_mem_Icc h0 h1 i n).1 (h1 _)

theorem tailProd_mem_Icc (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) (i : ℕ) :
    tailProd g i ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_tailProd h0 h1 i)
    (Eventually.of_forall fun n => prod_mem_Icc h0 h1 i n)

theorem tailProd_eq_mul (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) (i : ℕ) :
    tailProd g i = g i * tailProd g (i + 1) := by
  have h2 := (tendsto_tailProd h0 h1 i).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique h2 (((tendsto_tailProd h0 h1 (i + 1)).const_mul (g i)).congr
    fun n => ?_)
  rw [Function.comp_apply, prod_range_succ', mul_comm, Nat.add_zero]
  exact congrArg (· * g i) (prod_congr rfl fun j _ => by rw [Nat.add_assoc, Nat.add_comm 1 j])

 
theorem one_sub_prod_le (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) (i n : ℕ) :
    1 - ∏ j ∈ range n, g (i + j) ≤ ∑ j ∈ range n, (1 - g (i + j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, sum_range_succ]
    have h2 := prod_mem_Icc h0 h1 i n
    nlinarith [mul_nonneg (sub_nonneg.2 h2.2) (sub_nonneg.2 (h1 (i + n)))]

variable (hs : Summable fun n => 1 - g n)

include hs in
theorem one_sub_tailProd_le (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) (i : ℕ) :
    1 - tailProd g i ≤ ∑' j, (1 - g (i + j)) := by
  have h2 : Summable fun j => 1 - g (i + j) := by
    simpa only [add_comm i] using (summable_nat_add_iff i).2 hs
  exact le_of_tendsto_of_tendsto' ((tendsto_tailProd h0 h1 i).const_sub 1)
    h2.hasSum.tendsto_sum_nat fun n => one_sub_prod_le h0 h1 i n

include hs in
theorem tendsto_tailProd_one (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) :
    Tendsto (tailProd g) atTop (𝓝 1) := by
  have h2 := tendsto_sum_nat_add fun n => 1 - g n
  have h3 : Tendsto (fun i => 1 - tailProd g i) atTop (𝓝 0) :=
    squeeze_zero (fun i => sub_nonneg.2 (tailProd_mem_Icc h0 h1 i).2)
      (fun i => (one_sub_tailProd_le hs h0 h1 i).trans_eq
        (tsum_congr fun j => by rw [add_comm])) h2
  simpa using h3.const_sub 1

 
theorem hasSum_tail (hs : Summable fun n => 1 - g n) (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1)
    (n : ℕ) : HasSum (fun i => (1 - g (n + i)) * tailProd g (n + i + 1)) (1 - tailProd g n) := by
  have h2 (i : ℕ) : (1 - g (n + i)) * tailProd g (n + i + 1) =
      tailProd g (n + (i + 1)) - tailProd g (n + i) := by
    rw [tailProd_eq_mul h0 h1 (n + i), ← Nat.add_assoc]
    ring
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i =>
    mul_nonneg (sub_nonneg.2 (h1 _)) (tailProd_mem_Icc h0 h1 _).1]
  have h3 (m : ℕ) : ∑ i ∈ range m, (1 - g (n + i)) * tailProd g (n + i + 1) =
      tailProd g (n + m) - tailProd g n := by
    simp only [h2]
    exact sum_range_sub (fun i => tailProd g (n + i)) m
  simp only [h3]
  exact ((tendsto_tailProd_one hs h0 h1).comp
    (tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id)).sub_const _

end Products

variable {E : Type*} [MeasurableSpace E]

 
structure MixingSteps (g : ℕ → ℝ) (κ p : ℕ → Measure E) : Prop where
  nonneg : ∀ n, 0 ≤ g n
  le_one : ∀ n, g n ≤ 1
  succ : ∀ n, p (n + 1) = ENNReal.ofReal (g n) • p n + ENNReal.ofReal (1 - g n) • κ n

 
noncomputable def limitLaw (g : ℕ → ℝ) (κ : ℕ → Measure E) (p₀ : Measure E) : Measure E :=
  ENNReal.ofReal (tailProd g 0) • p₀ +
    Measure.sum fun i => ENNReal.ofReal ((1 - g i) * tailProd g (i + 1)) • κ i

namespace MixingSteps

variable {g : ℕ → ℝ} {κ p : ℕ → Measure E}

 
theorem eq_sum (h : MixingSteps g κ p) (n : ℕ) :
    p n = ENNReal.ofReal (∏ j ∈ range n, g j) • p 0 +
      ∑ i ∈ range n, ENNReal.ofReal ((1 - g i) * ∏ j ∈ Ico (i + 1) n, g j) • κ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ i ∈ range n, ENNReal.ofReal ((1 - g i) * ∏ j ∈ Ico (i + 1) (n + 1), g j) • κ i =
        ENNReal.ofReal (g n) •
          ∑ i ∈ range n, ENNReal.ofReal ((1 - g i) * ∏ j ∈ Ico (i + 1) n, g j) • κ i := by
      rw [smul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [smul_smul, ← ENNReal.ofReal_mul (h.nonneg n),
        prod_Ico_succ_top (Nat.succ_le_of_lt (mem_range.1 hi))]
      congr 2
      ring
    rw [h.succ, sum_range_succ, h1, prod_range_succ, Ico_self, prod_empty, mul_one,
      mul_comm (∏ j ∈ range n, g j), ENNReal.ofReal_mul (h.nonneg n), ← smul_smul, ← add_assoc,
      ← smul_add, ← ih]



theorem limitLaw_eq (h : MixingSteps g κ p) (n : ℕ) :
    limitLaw g κ (p 0) = ENNReal.ofReal (tailProd g n) • p n + Measure.sum fun i =>
      ENNReal.ofReal ((1 - g (n + i)) * tailProd g (n + i + 1)) • κ (n + i) := by
  induction n with
  | zero => simp only [Nat.zero_add, limitLaw]
  | succ n ih =>
    rw [ih]
    ext A hA
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.sum_apply _ hA]
    have h1 := (tailProd_mem_Icc h.nonneg h.le_one (n + 1)).1
    have h2 : ∑' i, ENNReal.ofReal ((1 - g (n + (i + 1))) * tailProd g (n + (i + 1) + 1)) *
        κ (n + (i + 1)) A = ∑' i, ENNReal.ofReal ((1 - g (n + 1 + i)) *
          tailProd g (n + 1 + i + 1)) * κ (n + 1 + i) A :=
      tsum_congr fun i => by rw [show n + (i + 1) = n + 1 + i by omega]
    rw [tsum_eq_zero_add' CompleteLattice.summable, h2, h.succ,
      tailProd_eq_mul h.nonneg h.le_one n]
    simp only [add_apply, smul_apply, smul_eq_mul, Nat.add_zero]
    rw [mul_comm (g n), ENNReal.ofReal_mul h1, mul_comm (1 - g n), ENNReal.ofReal_mul h1, mul_add,
      ← mul_assoc, ← mul_assoc, add_assoc]

variable [∀ n, IsProbabilityMeasure (κ n)]

 
theorem tail_apply_univ (h : MixingSteps g κ p) (hs : Summable fun n => 1 - g n) (n : ℕ) :
    (Measure.sum fun i => ENNReal.ofReal ((1 - g (n + i)) * tailProd g (n + i + 1)) • κ (n + i))
      Set.univ = ENNReal.ofReal (1 - tailProd g n) := by
  have h1 := hasSum_tail hs h.nonneg h.le_one n
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (sub_nonneg.2 (h.le_one _))
    (tailProd_mem_Icc h.nonneg h.le_one _).1) h1.summable, h1.tsum_eq]

variable [∀ n, IsProbabilityMeasure (p n)]

theorem isProbabilityMeasure_limitLaw (h : MixingSteps g κ p) (hs : Summable fun n => 1 - g n) :
    IsProbabilityMeasure (limitLaw g κ (p 0)) := by
  refine ⟨?_⟩
  have h1 := tailProd_mem_Icc h.nonneg h.le_one 0
  rw [h.limitLaw_eq 0, add_apply, h.tail_apply_univ hs, smul_apply, measure_univ, smul_eq_mul,
    mul_one, ← ENNReal.ofReal_add h1.1 (sub_nonneg.2 h1.2), add_sub_cancel, ENNReal.ofReal_one]

 
theorem half_tvDist_limitLaw_le (h : MixingSteps g κ p) (hs : Summable fun n => 1 - g n) (n : ℕ) :
    tvDist (p n) (limitLaw g κ (p 0)) / 2 ≤ 1 - tailProd g n := by
  have := h.isProbabilityMeasure_limitLaw hs
  have h1 := tailProd_mem_Icc h.nonneg h.le_one n
  refine half_tvDist_le_of_events _ _ fun A _ => ?_
  set T := Measure.sum fun i =>
    ENNReal.ofReal ((1 - g (n + i)) * tailProd g (n + i + 1)) • κ (n + i) with hT
  have h2 : T Set.univ = ENNReal.ofReal (1 - tailProd g n) := h.tail_apply_univ hs n
  have h3 : IsFiniteMeasure T := ⟨by rw [h2]; exact ENNReal.ofReal_lt_top⟩
  have h4 : T.real A ≤ 1 - tailProd g n := by
    refine (measureReal_mono (Set.subset_univ A)).trans_eq ?_
    rw [measureReal_def, h2, ENNReal.toReal_ofReal (sub_nonneg.2 h1.2)]
  have h5 : (limitLaw g κ (p 0)).real A = tailProd g n * (p n).real A + T.real A := by
    rw [h.limitLaw_eq n, measureReal_def, add_apply, ENNReal.toReal_add
      (by rw [smul_apply]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (measure_ne_top T A), smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1.1]
    rfl
  have h6 : 0 ≤ (p n).real A := measureReal_nonneg
  have h7 : (p n).real A ≤ 1 := measureReal_le_one
  have h8 : 0 ≤ T.real A := measureReal_nonneg
  rw [h5, abs_le]
  constructor
  · nlinarith [mul_nonneg h6 (sub_nonneg.2 h1.2)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h7) (sub_nonneg.2 h1.2)]

 
theorem tendsto_half_tvDist_limitLaw (h : MixingSteps g κ p) (hs : Summable fun n => 1 - g n) :
    Tendsto (fun n => tvDist (p n) (limitLaw g κ (p 0)) / 2) atTop (𝓝 0) := by
  have h1 := (tendsto_tailProd_one hs h.nonneg h.le_one).const_sub 1
  rw [sub_self] at h1
  exact squeeze_zero (fun n => div_nonneg tvDist_nonneg zero_le_two)
    (h.half_tvDist_limitLaw_le hs) h1

omit [∀ n, IsProbabilityMeasure (κ n)] [∀ n, IsProbabilityMeasure (p n)] in
 
theorem limitLaw_absolutelyContinuous {ν : Measure E} (h0 : p 0 ≪ ν) (hκ : ∀ n, κ n ≪ ν) :
    limitLaw g κ (p 0) ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h1 => ?_
  rw [limitLaw, add_apply, Measure.sum_apply _ hA, smul_apply, h0 h1]
  simp [hκ _ h1]

end MixingSteps

end CovarianceLoss.RefiningStrategies
