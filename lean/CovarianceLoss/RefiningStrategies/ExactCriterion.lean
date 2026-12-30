import CovarianceLoss.RefiningStrategies.PointMass

























namespace CovarianceLoss.RefiningStrategies

open MeasureTheory ProbabilityTheory Filter Finset TopologicalSpace
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.GeneralGains CovarianceLoss.Intervention CovarianceLoss.FixedKernel
open CovarianceLoss.StationaryPrediction
open scoped ENNReal Topology

universe u

theorem tailProd_pos {g : ℕ → ℝ} (hs : Summable fun n => 1 - g n) (h0 : ∀ n, 0 < g n)
    (h1 : ∀ n, g n ≤ 1) : 0 < tailProd g 0 := by
  have h2 := (tendsto_tailProd_one hs (fun n => (h0 n).le) h1).eventually_const_lt one_half_lt_one
  obtain ⟨n, hn⟩ := h2.exists
  have h3 (m : ℕ) (hm : 0 < tailProd g m) : 0 < tailProd g 0 := by
    induction m with
    | zero => exact hm
    | succ m ih =>
      refine ih ?_
      rw [tailProd_eq_mul (fun n => (h0 n).le) h1 m]
      exact mul_pos (h0 m) hm
  exact h3 n (one_half_pos.trans hn)

section Variance

variable {E : Type u} [MeasurableSpace E] {f : E → ℝ} {C : ℝ} {m : Measure E}
  [IsProbabilityMeasure m]

omit [MeasurableSpace E] in
theorem abs_sq_le (hC : ∀ y, |f y| ≤ C) (y : E) : |f y ^ 2| ≤ C ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC y) 2

theorem variance_eq_of_abs_le (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) :
    Var[f; m] = ∫ y, f y ^ 2 ∂m - (∫ y, f y ∂m) ^ 2 :=
  variance_eq_sub (.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC))

theorem variance_le_sq (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) : Var[f; m] ≤ C ^ 2 := by
  have h1 : |∫ y, f y ^ 2 ∂m| ≤ C ^ 2 := abs_integral_le_of_abs_le (abs_sq_le hC)
  rw [variance_eq_of_abs_le hf hC]
  linarith [sq_nonneg (∫ y, f y ∂m), le_abs_self (∫ y, f y ^ 2 ∂m)]

variable {κ : Kernel E E} [IsMarkovKernel κ]

 
theorem integral_sq_row_le (hκ : κ ∘ₘ m = m) (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) :
    ∫ y, (∫ z, f z ∂κ y - ∫ z, f z ∂m) ^ 2 ∂m ≤ Var[f; m] := by
  have h1 : MemLp f 2 m := .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have h2 := HilbertCoupling.invariant_step_variance hκ h1 1
  simp only [inv_one, one_smul, one_pow, div_one, Real.norm_eq_abs, sq_abs] at h2
  rw [h2, featureVariance_eq_variance h1]
  exact sub_le_self _ (HilbertCoupling.invariant_variance hκ h1).2.2.2.1

end Variance

namespace IsStrategy

section Steps

variable {E : Type u} [MeasurableSpace E] {ν : Measure E} {K : ℕ → Kernel E E}
  {q : ∀ n, (Fin n → E) → ℝ} {Q : ∀ n, Kernel (Fin n → E) E} {f : E → ℝ} {C : ℝ}
  [∀ n, IsMarkovKernel (K n)] [∀ n, IsMarkovKernel (Q n)]



theorem integral_variance_succ (h : IsStrategy ν K q Q) (hK : NestedKernels ν K)
    (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) (n : ℕ) (x : Fin n → E) :
    ∫ y, Var[f; Q (n + 1) (prefixStep n (x, y))] ∂Q n x =
      Var[f; Q n x] - (1 - q n x) ^ 2 * rowVar K Q f n x := by
  have hi (c : ℝ) (m : Measure E) [IsProbabilityMeasure m] : Integrable f (ENNReal.ofReal c • m) :=
    (integrable_of_abs_le hf hC).smul_measure ENNReal.ofReal_ne_top
  have hi2 (c : ℝ) (m : Measure E) [IsProbabilityMeasure m] :
      Integrable (fun z => f z ^ 2) (ENNReal.ofReal c • m) :=
    (integrable_of_abs_le (hf.pow_const 2) (abs_sq_le hC)).smul_measure ENNReal.ofReal_ne_top
  have hinv := h.comp_eq hK n x n le_rfl
  have h1 (y : E) : Var[f; Q (n + 1) (prefixStep n (x, y))] =
      q n x * ∫ z, f z ^ 2 ∂Q n x - (∫ z, f z ∂Q n x) ^ 2 + (1 - q n x) * ∫ z, f z ^ 2 ∂K n y -
        2 * (1 - q n x) * (∫ z, f z ∂Q n x) * (∫ z, f z ∂K n y - ∫ z, f z ∂Q n x) -
          (1 - q n x) ^ 2 * (∫ z, f z ∂K n y - ∫ z, f z ∂Q n x) ^ 2 := by
    rw [variance_eq_of_abs_le hf hC, h.succ, integral_add_measure (hi _ _) (hi _ _),
      integral_add_measure (hi2 _ _) (hi2 _ _), integral_smul_measure, integral_smul_measure,
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (h.nonneg n _),
      ENNReal.toReal_ofReal (sub_nonneg.2 (h.le_one n _))]
    simp only [smul_eq_mul]
    ring
  have hm : Measurable fun y => ∫ z, f z ∂K n y :=
    (hf.stronglyMeasurable.integral_kernel (κ := K n)).measurable
  have h2 : Integrable (fun y => ∫ z, f z ∂K n y) (Q n x) :=
    integrable_of_abs_le hm fun y => abs_integral_le_of_abs_le hC
  have h3 : Integrable (fun y => ∫ z, f z ^ 2 ∂K n y) (Q n x) :=
    integrable_of_abs_le ((hf.pow_const 2).stronglyMeasurable.integral_kernel (κ := K n)).measurable
      fun y => abs_integral_le_of_abs_le (abs_sq_le hC)
  have h4 : Integrable (fun y => (∫ z, f z ∂K n y - ∫ z, f z ∂Q n x) ^ 2) (Q n x) :=
    .of_bound ((measurable_centredRow_sq hf n).comp measurable_prodMk_left).aestronglyMeasurable
      ((2 * C) ^ 2) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact centredRow_sq_le hC n x y)
  have h5 : Integrable (fun y => ∫ z, f z ∂K n y - ∫ z, f z ∂Q n x) (Q n x) :=
    h2.sub (integrable_const _)
  have h6 (c₀ c₁ : ℝ) : Integrable (fun y => c₀ + c₁ * ∫ z, f z ^ 2 ∂K n y) (Q n x) :=
    (integrable_const _).add (h3.const_mul _)
  have h7 (c₀ c₁ c₂ : ℝ) : Integrable (fun y => c₀ + c₁ * ∫ z, f z ^ 2 ∂K n y -
      c₂ * (∫ z, f z ∂K n y - ∫ z, f z ∂Q n x)) (Q n x) :=
    (h6 c₀ c₁).sub (h5.const_mul _)
  simp only [h1]
  rw [integral_sub (h7 _ _ _) (h4.const_mul _), integral_sub (h6 _ _) (h5.const_mul _),
    integral_add (integrable_const _) (h3.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub h2 (integrable_const _), integral_const, integral_const,
    probReal_univ, one_smul, one_smul, HilbertCoupling.invariant_average hinv
      (integrable_of_abs_le hf hC), HilbertCoupling.invariant_average hinv
        (integrable_of_abs_le (hf.pow_const 2) (abs_sq_le hC)), variance_eq_of_abs_le hf hC, rowVar]
  ring

variable {P : Measure (ℕ → E)} [IsProbabilityMeasure P]

omit [∀ n, IsMarkovKernel (K n)] in
theorem measurable_variance (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) (n : ℕ) :
    Measurable fun x => Var[f; Q n x] := by
  simp only [variance_eq_of_abs_le hf hC]
  exact ((hf.pow_const 2).stronglyMeasurable.integral_kernel (κ := Q n)).measurable.sub
    ((hf.stronglyMeasurable.integral_kernel (κ := Q n)).measurable.pow_const 2)

 
theorem le_lintegral_variance_succ (h : IsStrategy ν K q Q) (hK : NestedKernels ν K)
    (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) {n : ℕ}
    (hP : HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1)
    (hd : ∀ᵐ ω ∂P, 1 - q n (samplePrefix n ω) ≤ d) :
    ENNReal.ofReal (1 - d ^ 2) * ∫⁻ ω, ENNReal.ofReal Var[f; Q n (samplePrefix n ω)] ∂P ≤
      ∫⁻ ω, ENNReal.ofReal Var[f; Q (n + 1) (samplePrefix (n + 1) ω)] ∂P := by
  have h2 : Measurable (Function.uncurry fun (x : Fin n → E) (y : E) =>
      ENNReal.ofReal Var[f; Q (n + 1) (prefixStep n (x, y))]) :=
    ((measurable_variance hf hC (n + 1)).comp (measurable_prefixStep n)).ennreal_ofReal
  have h6 : ∫⁻ ω, ENNReal.ofReal Var[f; Q (n + 1) (samplePrefix (n + 1) ω)] ∂P =
      ∫⁻ ω, ENNReal.ofReal Var[f; Q (n + 1) (prefixStep n (samplePrefix n ω, ω n))] ∂P :=
    lintegral_congr fun ω => by rw [samplePrefix_succ]; rfl
  rw [h6, lintegral_next hP h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hd.mono fun ω hω => ?_)
  have hi : Integrable (fun y => Var[f; Q (n + 1) (prefixStep n (samplePrefix n ω, y))])
      (Q n (samplePrefix n ω)) :=
    .of_bound ((measurable_variance hf hC (n + 1)).comp
      ((measurable_prefixStep n).comp measurable_prodMk_left)).aestronglyMeasurable (C ^ 2)
        (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (variance_nonneg _ _)]
          exact variance_le_sq hf hC)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => variance_nonneg _ _),
    h.integral_variance_succ hK hf hC, ← ENNReal.ofReal_mul (by nlinarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : rowVar K Q f n (samplePrefix n ω) ≤ Var[f; Q n (samplePrefix n ω)] :=
    integral_sq_row_le (h.comp_eq hK n _ n le_rfl) hf hC
  have h4 : (1 - q n (samplePrefix n ω)) ^ 2 ≤ d ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.2 (h.le_one n _)) hω 2
  have h5 := mul_le_mul h4 h3 (rowVar_nonneg _ _) (sq_nonneg d)
  linarith

 
theorem prod_mul_le_lintegral_variance (h : IsStrategy ν K q Q) (hK : NestedKernels ν K)
    (hP : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P) (hf : Measurable f)
    (hC : ∀ y, |f y| ≤ C) {d : ℕ → ℝ} (h0 : ∀ n, 0 ≤ d n) (h1 : ∀ n, d n ≤ 1)
    (hd : ∀ n, ∀ᵐ ω ∂P, 1 - q n (samplePrefix n ω) ≤ d n) (n : ℕ) :
    ENNReal.ofReal ((∏ j ∈ range n, (1 - d (0 + j) ^ 2)) * Var[f; ν]) ≤
      ∫⁻ ω, ENNReal.ofReal Var[f; Q n (samplePrefix n ω)] ∂P := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    refine le_trans ?_ (h.le_lintegral_variance_succ hK hf hC (hP n) (h0 n) (h1 n) (hd n))
    rw [prod_range_succ, zero_add, mul_right_comm, mul_comm, ENNReal.ofReal_mul
      (by nlinarith [h0 n, h1 n])]
    exact mul_le_mul_right ih _

variable {M : Kernel (ℕ → E) E} [IsMarkovKernel M]

 
theorem tailProd_mul_le_lintegral_variance (h : IsStrategy ν K q Q) (hK : NestedKernels ν K)
    (hP : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hM : IsDirectingMeasure P Q M) (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) {d : ℕ → ℝ}
    (h0 : ∀ n, 0 ≤ d n) (h1 : ∀ n, d n ≤ 1)
    (hd : ∀ n, ∀ᵐ ω ∂P, 1 - q n (samplePrefix n ω) ≤ d n) :
    ENNReal.ofReal (tailProd (fun j => 1 - d j ^ 2) 0 * Var[f; ν]) ≤
      ∫⁻ ω, ENNReal.ofReal Var[f; M ω] ∂P := by
  have h2 : Tendsto (fun n => ENNReal.ofReal ((∏ j ∈ range n, (1 - d (0 + j) ^ 2)) * Var[f; ν]))
      atTop (𝓝 (ENNReal.ofReal (tailProd (fun j => 1 - d j ^ 2) 0 * Var[f; ν]))) :=
    ENNReal.tendsto_ofReal ((tendsto_tailProd (fun n => by nlinarith [h0 n, h1 n])
      (fun n => by nlinarith [sq_nonneg (d n)]) 0).mul_const _)
  have h3 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal Var[f; Q n (samplePrefix n ω)] ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal Var[f; M ω] ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (C ^ 2))
      (fun n => ((measurable_variance hf hC n).comp (measurable_samplePrefix n)).ennreal_ofReal)
      (fun n => ae_of_all _ fun ω => ENNReal.ofReal_le_ofReal (variance_le_sq hf hC)) (by simp) ?_
    filter_upwards [ae_tendsto_variance hM hf hC] with ω hω
    exact ENNReal.tendsto_ofReal hω
  exact le_of_tendsto_of_tendsto' h2 h3 (h.prod_mul_le_lintegral_variance hK hP hf hC h0 h1 hd)

end Steps

section Points

variable {E : Type u} [MetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
  [Nonempty E] {ν : Measure E} [IsProbabilityMeasure ν] {q : ∀ n, (Fin n → E) → ℝ}
  {Q : ∀ n, Kernel (Fin n → E) E} {P : Measure (ℕ → E)} [IsProbabilityMeasure P]
  {M : Kernel (ℕ → E) E} [IsMarkovKernel M]




theorem not_ae_exists_eq_dirac {K : ℕ → Kernel E E} [∀ n, IsMarkovKernel (K n)]
    (h : IsStrategy ν K q Q) (hK : NestedKernels ν K)
    (hP : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hM : IsDirectingMeasure P Q M) (hν : ¬ ∃ z, ν = Measure.dirac z) {d : ℕ → ℝ}
    (h0 : ∀ n, 0 ≤ d n) (h1 : ∀ n, d n < 1) (hs : Summable fun n => d n ^ 2)
    (hd : ∀ n, ∀ᵐ ω ∂P, 1 - q n (samplePrefix n ω) ≤ d n) :
    ¬ ∀ᵐ ω ∂P, ∃ z, M ω = Measure.dirac z := by
  have := h.isMarkovKernel
  intro h2
  refine hν (exists_eq_dirac_iff.2 fun k => ?_)
  have h3 := h.tailProd_mul_le_lintegral_variance hK hP hM
    (lipschitzWith_cutDist (E := E) k).continuous.measurable (abs_cutDist_le k) h0
    (fun n => (h1 n).le) hd
  have h4 : ∫⁻ ω, ENNReal.ofReal Var[cutDist E k; M ω] ∂P = 0 := by
    rw [lintegral_congr_ae (h2.mono fun ω hω => by
      rw [exists_eq_dirac_iff.1 hω k, ENNReal.ofReal_zero]), lintegral_zero]
  rw [h4, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h3
  have h5 : 0 < tailProd (fun j => 1 - d j ^ 2) 0 :=
    tailProd_pos (by simpa using hs) (fun n => by nlinarith [h0 n, h1 n])
      fun n => by linarith [sq_nonneg (d n)]
  exact le_antisymm (nonpos_of_mul_nonpos_right h3 h5) (variance_nonneg _ _)








theorem ae_exists_eq_dirac_iff [StandardBorelSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {𝒜 : RefiningPartition ν J} {q : ℕ → ℝ}
    (h : IsStrategy ν 𝒜.kernel (fun n _ => q n) Q) (hU : Tendsto (mesh 𝒜) atTop (𝓝 0))
    (hP : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P)
    (hM : IsDirectingMeasure P Q M) (hν : ¬ ∃ z, ν = Measure.dirac z) (hq : ∀ n, 0 < q n) :
    (∀ᵐ ω ∂P, ∃ z, M ω = Measure.dirac z) ↔ ¬ Summable fun n => (1 - q n) ^ 2 := by
  refine ⟨fun h1 hs => ?_, fun hs => ?_⟩
  · exact h.not_ae_exists_eq_dirac 𝒜.nestedKernels hP hM hν
      (fun n => sub_nonneg.2 (h.le_one n fun _ => Classical.arbitrary E))
      (fun n => sub_lt_self _ (hq n)) hs (fun n => ae_of_all _ fun _ => le_rfl) h1
  · filter_upwards [h.ae_exists_eq_dirac hU (fun _ => measurable_const) hP hM] with ω hω
    exact hω hs

end Points

end IsStrategy

end CovarianceLoss.RefiningStrategies
