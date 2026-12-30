import CovarianceLoss.Intervention.ExactMeanSquare
import CovarianceLoss.Intervention.LocalIncrement
import CovarianceLoss.Intervention.MeanOpinion




















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

 
theorem sum_integral_abs_sub_mean_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (t : Finset ι) {X : ι → Ω → ℝ} (hX : ∀ j, MemLp (X j) 2 μ) :
    ∑ j ∈ t, ∫ ω, |X j ω - ∫ ω', X j ω' ∂μ| ∂μ ≤ √t.card * √(∑ j ∈ t, Var[X j; μ]) := by
  have h1 (j : ι) : ∫ ω, |X j ω - ∫ ω', X j ω' ∂μ| ∂μ ≤ √1 * √(Var[X j; μ]) := by
    rw [Real.sqrt_one, one_mul, variance_eq_integral (hX j).aestronglyMeasurable.aemeasurable]
    exact integral_abs_le_sqrt ((hX j).sub (memLp_const _))
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  refine (Real.sum_sqrt_mul_sqrt_le t (fun _ => zero_le_one)
    fun j => variance_nonneg (X j) μ).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, mul_one]

section Nested

variable {E : Type u} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]

 
theorem variance_sum_draws {ζ : ℕ → E → ℝ} (hm : ∀ i, Measurable (ζ i))
    (hζ : ∀ i, MemLp (ζ i) 2 P) (n : ℕ) :
    Var[fun ω : ℕ → E => ∑ i ∈ range n, ζ i (ω i); Measure.infinitePi fun _ : ℕ => P] =
      ∑ i ∈ range n, Var[ζ i; P] := by
  exact variance_sum_infinitePi hm hζ n

variable {Q₀ : Measure E} [IsProbabilityMeasure Q₀] {K : ℕ → Kernel E E} [∀ i, IsMarkovKernel (K i)]
  {a : ℝ}

theorem nestedOpinion_real_samplePrefix (ha : 0 < a) (n : ℕ) (ω : ℕ → E) (S : Set E) :
    (nestedOpinion Q₀ K a n (samplePrefix n ω)).real S =
      a / (a + n) * Q₀.real S + (a + n)⁻¹ * ∑ i ∈ range n, (K i (ω i)).real S := by
  have hn : (0 : ℝ) < a + n := by positivity
  have h1 : ∑ i : Fin n, (K i (samplePrefix n ω i)).real S =
      ∑ i ∈ range n, (K i (ω i)).real S :=
    Fin.sum_univ_eq_sum_range (fun i => (K i (ω i)).real S) n
  rw [← h1, nestedOpinion_apply, Measure.real]
  simp only [add_apply, smul_apply, sum_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
    mul_sum]
  refine congrArg₂ _ rfl (sum_congr rfl fun i _ => ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Measure.real]

theorem measurable_kernel_real {X : Type*} [MeasurableSpace X] (κ : Kernel X E) {S : Set E}
    (hS : MeasurableSet S) : Measurable fun e => (κ e).real S :=
  (κ.measurable_coe hS).ennreal_toReal

theorem memLp_kernel_real {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    (κ : Kernel X E) [IsMarkovKernel κ] {S : Set E} (hS : MeasurableSet S) (p : ℝ≥0∞) :
    MemLp (fun e => (κ e).real S) p ν :=
  MemLp.of_bound (measurable_kernel_real κ hS).aestronglyMeasurable 1 (ae_of_all _ fun e => by
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one)

 
theorem variance_nestedOpinion (ha : 0 < a) (n : ℕ) {S : Set E} (hS : MeasurableSet S) :
    Var[fun ω => (nestedOpinion Q₀ K a n (samplePrefix n ω)).real S;
        Measure.infinitePi fun _ : ℕ => P] =
      (a + n)⁻¹ ^ 2 * ∑ i ∈ range n, Var[fun e => (K i e).real S; P] := by
  have hm : Measurable fun ω : ℕ → E => ∑ i ∈ range n, (K i (ω i)).real S :=
    Finset.measurable_fun_sum _ fun i _ =>
      (measurable_kernel_real (K i) hS).comp (measurable_pi_apply i)
  simp_rw [nestedOpinion_real_samplePrefix ha]
  rw [variance_const_add (hm.const_mul _).aestronglyMeasurable, variance_const_mul,
    variance_sum_draws (fun i => measurable_kernel_real (K i) hS)
      fun i => memLp_kernel_real (K i) hS 2]



theorem sum_variance_kernel_le (κ : Kernel E E) [IsMarkovKernel κ] {ι : Type*} (t : Finset ι)
    {A : ι → Set E} (hA : ∀ j, MeasurableSet (A j)) (hd : Pairwise (Function.onFun Disjoint A)) :
    ∑ j ∈ t, Var[fun e => (κ e).real (A j); P] ≤ 1 := by
  have h1 (j : ι) : Integrable (fun e => (κ e).real (A j) ^ 2) P :=
    (memLp_kernel_real κ (hA j) 2).integrable_sq
  calc ∑ j ∈ t, Var[fun e => (κ e).real (A j); P]
      ≤ ∑ j ∈ t, ∫ e, (κ e).real (A j) ^ 2 ∂P := sum_le_sum fun j _ =>
        variance_le_expectation_sq (measurable_kernel_real κ (hA j)).aestronglyMeasurable
    _ = ∫ e, ∑ j ∈ t, (κ e).real (A j) ^ 2 ∂P := (integral_finsetSum _ fun j _ => h1 j).symm
    _ ≤ ∫ _, (1 : ℝ) ∂P := by
        refine integral_mono (integrable_finsetSum _ fun j _ => h1 j) (integrable_const _)
          fun e => ?_
        calc ∑ j ∈ t, (κ e).real (A j) ^ 2 ≤ ∑ j ∈ t, (κ e).real (A j) := sum_le_sum fun j _ =>
              pow_le_of_le_one measureReal_nonneg measureReal_le_one two_ne_zero
          _ = (κ e).real (⋃ j ∈ t, A j) :=
              (measureReal_biUnion_finset (fun i _ j _ hij => hd hij) fun j _ => hA j).symm
          _ ≤ 1 := measureReal_le_one
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

 
theorem sum_variance_nestedOpinion_le (ha : 0 < a) (n : ℕ) {ι : Type*} (t : Finset ι)
    {A : ι → Set E} (hA : ∀ j, MeasurableSet (A j)) (hd : Pairwise (Function.onFun Disjoint A)) :
    ∑ j ∈ t, Var[fun ω => (nestedOpinion Q₀ K a n (samplePrefix n ω)).real (A j);
        Measure.infinitePi fun _ : ℕ => P] ≤ n / (a + n) ^ 2 := by
  have h1 (j : ι) := variance_nestedOpinion (P := P) (Q₀ := Q₀) (K := K) ha n (hA j)
  simp_rw [h1]
  rw [← mul_sum, sum_comm, div_eq_inv_mul, inv_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum fun i _ => sum_variance_kernel_le (K i) t hA hd).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_one]

end Nested

namespace RefiningPartition

variable {E : Type u} [MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q₀ : Measure E} [IsProbabilityMeasure Q₀]
  (𝒜 : RefiningPartition Q₀ J) {a : ℝ} {P : Measure E}

omit [IsProbabilityMeasure Q₀] in
 
theorem meanDensity_congr {n m : ℕ} (hnm : n ≤ m) {y z : E}
    (h : 𝒜.index m y = 𝒜.index m z) : 𝒜.meanDensity P a n y = 𝒜.meanDensity P a n z := by
  rw [meanDensity, meanDensity]
  refine congrArg₂ _ rfl (congrArg₂ _ (sum_congr rfl fun i hi => ?_) rfl)
  have h1 : 𝒜.index i y = 𝒜.index i z := 𝒜.refines ((mem_range.1 hi).le.trans hnm) h
  rw [cellRatio, cellRatio, cell, cell, h1]

omit [IsProbabilityMeasure Q₀] in
theorem measurableSet_index (n : ℕ) (S : Set J) : MeasurableSet (𝒜.index n ⁻¹' S) :=
  (𝒜.charges n).measurable (Set.to_countable S).measurableSet

omit [IsProbabilityMeasure Q₀] in
theorem disjoint_index (n : ℕ) : Pairwise (Function.onFun Disjoint fun j => 𝒜.index n ⁻¹' {j}) :=
  fun _ _ hij => Disjoint.preimage _ (Set.disjoint_singleton.2 hij)

variable [IsProbabilityMeasure P]

theorem integrable_meanDensity (ha : 0 < a) (n : ℕ) : Integrable (𝒜.meanDensity P a n) Q₀ := by
  have h : IsProbabilityMeasure (Q₀.withDensity fun y => ENNReal.ofReal (𝒜.meanDensity P a n y)) :=
    𝒜.isProbabilityMeasure_meanOpinion ha n
  exact integrable_of_withDensity (𝒜.measurable_meanDensity n) (𝒜.meanDensity_nonneg ha n)

theorem meanOpinion_real_apply (ha : 0 < a) (n : ℕ) {S : Set E} (hS : MeasurableSet S) :
    (𝒜.meanOpinion P a n).real S = ∫ y in S, 𝒜.meanDensity P a n y ∂Q₀ :=
  withDensity_real_apply (𝒜.meanDensity_nonneg ha n) (𝒜.integrable_meanDensity ha n) hS

omit [IsProbabilityMeasure P] in
theorem opinion_real_apply (ha : 0 < a) (n : ℕ) (x : Fin n → E) {S : Set E}
    (hS : MeasurableSet S) :
    ((𝒜.rule ha).opinion n x).real S = ∫ y in S, 𝒜.density a n x y ∂Q₀ := by
  rw [𝒜.opinion_eq_withDensity ha]
  exact withDensity_real_apply (fun y => (𝒜.density_pos ha n x y).le)
    (𝒜.integrable_density ha n x) hS



theorem setIntegral_abs_density_sub (ha : 0 < a) (n : ℕ) (x : Fin n → E) (t : Finset J) :
    ∫ y in 𝒜.index n ⁻¹' t, |𝒜.density a n x y - 𝒜.meanDensity P a n y| ∂Q₀ =
      ∑ j ∈ t, |((𝒜.rule ha).opinion n x).real (𝒜.index n ⁻¹' {j}) -
        (𝒜.meanOpinion P a n).real (𝒜.index n ⁻¹' {j})| := by
  have hi : Integrable (fun y => 𝒜.density a n x y - 𝒜.meanDensity P a n y) Q₀ :=
    (𝒜.integrable_density ha n x).sub (𝒜.integrable_meanDensity ha n)
  have hU : 𝒜.index n ⁻¹' (t : Set J) = ⋃ j ∈ t, 𝒜.index n ⁻¹' {j} :=
    (Set.biUnion_preimage_singleton (𝒜.index n) (t : Set J)).symm
  rw [hU, integral_biUnion_finset t (fun j _ => 𝒜.measurableSet_index n {j})
    (fun i _ j _ hij => 𝒜.disjoint_index n hij) fun j _ => hi.abs.integrableOn]
  refine sum_congr rfl fun j _ => ?_
  have hA := 𝒜.measurableSet_index n {j}
  rw [𝒜.opinion_real_apply ha n x hA, 𝒜.meanOpinion_real_apply ha n hA,
    ← integral_sub (𝒜.integrable_density ha n x).integrableOn
      (𝒜.integrable_meanDensity ha n).integrableOn]
  rcases Set.eq_empty_or_nonempty (𝒜.index n ⁻¹' {j}) with h | ⟨z, hz⟩
  · rw [h, setIntegral_empty, setIntegral_empty, abs_zero]
  · have h1 (y : E) (hy : y ∈ 𝒜.index n ⁻¹' {j}) :
        𝒜.density a n x y - 𝒜.meanDensity P a n y =
          𝒜.density a n x z - 𝒜.meanDensity P a n z := by
      have h2 : 𝒜.index n y = 𝒜.index n z :=
        (Set.mem_singleton_iff.1 hy).trans (Set.mem_singleton_iff.1 hz).symm
      rw [𝒜.density_congr le_rfl x h2, 𝒜.meanDensity_congr le_rfl h2]
    rw [setIntegral_congr_fun hA fun y hy => h1 y hy,
      setIntegral_congr_fun hA fun y hy => congrArg abs (h1 y hy), setIntegral_const,
      setIntegral_const, smul_eq_mul, smul_eq_mul, abs_mul, abs_of_nonneg measureReal_nonneg]

theorem rule_opinion_eq (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    (𝒜.rule ha).opinion n x = nestedOpinion Q₀ 𝒜.kernel a n x :=
  rfl

theorem memLp_opinion_real (ha : 0 < a) (n : ℕ) {S : Set E} (hS : MeasurableSet S) (p : ℝ≥0∞) :
    MemLp (fun ω : ℕ → E => ((𝒜.rule ha).opinion n (samplePrefix n ω)).real S) p
      (Measure.infinitePi fun _ : ℕ => P) :=
  memLp_kernel_real (((𝒜.rule ha).opinion n).comap (samplePrefix n) (measurable_samplePrefix n))
    hS p

 
theorem sum_variance_opinion_le (ha : 0 < a) (n : ℕ) (t : Finset J) :
    ∑ j ∈ t, Var[fun ω => ((𝒜.rule ha).opinion n (samplePrefix n ω)).real (𝒜.index n ⁻¹' {j});
      Measure.infinitePi fun _ : ℕ => P] ≤ n / (a + n) ^ 2 := by
  simp_rw [𝒜.rule_opinion_eq ha]
  exact sum_variance_nestedOpinion_le ha n t (fun j => 𝒜.measurableSet_index n {j})
    (𝒜.disjoint_index n)




theorem integral_abs_density_sub_le_variance (ha : 0 < a) (n : ℕ) (t : Finset J) :
    ∫ ω, ∫ y in 𝒜.index n ⁻¹' t, |𝒜.density a n (samplePrefix n ω) y - 𝒜.meanDensity P a n y| ∂Q₀
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      √t.card * √(∑ j ∈ t, Var[fun ω => ((𝒜.rule ha).opinion n (samplePrefix n ω)).real
        (𝒜.index n ⁻¹' {j}); Measure.infinitePi fun _ : ℕ => P]) := by
  have hL (j : J) := 𝒜.memLp_opinion_real (P := P) ha n (𝒜.measurableSet_index n {j}) 2
  have h1 (j : J) := 𝒜.integral_opinion_samplePrefix (P := P) ha n (𝒜.measurableSet_index n {j})
  have h2 := sum_integral_abs_sub_mean_le t hL
  simp_rw [h1] at h2
  refine Eq.trans_le ?_ h2
  simp_rw [𝒜.setIntegral_abs_density_sub ha]
  exact integral_finsetSum _ fun j _ =>
    (((hL j).integrable one_le_two).sub (integrable_const _)).abs

 
theorem integral_abs_density_sub_le (ha : 0 < a) (n : ℕ) (t : Finset J) :
    ∫ ω, ∫ y in 𝒜.index n ⁻¹' t, |𝒜.density a n (samplePrefix n ω) y - 𝒜.meanDensity P a n y| ∂Q₀
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤ √(t.card * n) / (a + n) := by
  have hn : (0 : ℝ) < a + n := by positivity
  refine (𝒜.integral_abs_density_sub_le_variance ha n t).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (𝒜.sum_variance_opinion_le ha n t))
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← mul_div_assoc, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq hn.le]

theorem setIntegral_abs_density_sub_le_mass (ha : 0 < a) (n : ℕ) (x : Fin n → E) {S : Set E}
    (hS : MeasurableSet S) :
    ∫ y in S, |𝒜.density a n x y - 𝒜.meanDensity P a n y| ∂Q₀ ≤
      ((𝒜.rule ha).opinion n x).real S + (𝒜.meanOpinion P a n).real S := by
  have h1 := 𝒜.integrable_density ha n x
  have h2 := 𝒜.integrable_meanDensity (P := P) ha n
  rw [𝒜.opinion_real_apply ha n x hS, 𝒜.meanOpinion_real_apply ha n hS,
    ← integral_add h1.integrableOn h2.integrableOn]
  refine integral_mono (h1.sub h2).abs.integrableOn (h1.add h2).integrableOn fun y => ?_
  refine (abs_sub _ _).trans_eq ?_
  rw [abs_of_pos (𝒜.density_pos ha n x y), abs_of_nonneg (𝒜.meanDensity_nonneg ha n y)]

omit [IsProbabilityMeasure P] in
theorem measurable_setIntegral_abs_density_sub (n : ℕ) (S : Set E) :
    Measurable fun ω : ℕ → E =>
      ∫ y in S, |𝒜.density a n (samplePrefix n ω) y - 𝒜.meanDensity P a n y| ∂Q₀ := by
  have h1 : Measurable fun p : (ℕ → E) × E =>
      𝒜.density a n (samplePrefix n p.1) p.2 - 𝒜.meanDensity P a n p.2 :=
    (𝒜.measurable_density_samplePrefix n).sub ((𝒜.measurable_meanDensity n).comp measurable_snd)
  have h2 : Measurable fun p : (ℕ → E) × E =>
      |𝒜.density a n (samplePrefix n p.1) p.2 - 𝒜.meanDensity P a n p.2| := h1.norm
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := Q₀.restrict S)).measurable

theorem integrable_setIntegral_abs_density_sub (ha : 0 < a) (n : ℕ) {S : Set E}
    (hS : MeasurableSet S) :
    Integrable (fun ω : ℕ → E =>
      ∫ y in S, |𝒜.density a n (samplePrefix n ω) y - 𝒜.meanDensity P a n y| ∂Q₀)
        (Measure.infinitePi fun _ : ℕ => P) := by
  have h := 𝒜.isProbabilityMeasure_meanOpinion (P := P) ha n
  refine Integrable.of_bound (𝒜.measurable_setIntegral_abs_density_sub n S).aestronglyMeasurable
    (1 + 1) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun y => abs_nonneg _)]
  exact (𝒜.setIntegral_abs_density_sub_le_mass ha n _ hS).trans
    (add_le_add measureReal_le_one measureReal_le_one)

 
theorem integral_abs_density_sub_le_mass (ha : 0 < a) (n : ℕ) {S : Set E} (hS : MeasurableSet S) :
    ∫ ω, ∫ y in S, |𝒜.density a n (samplePrefix n ω) y - 𝒜.meanDensity P a n y| ∂Q₀
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤ 2 * (𝒜.meanOpinion P a n).real S := by
  have h1 := (𝒜.memLp_opinion_real (P := P) ha n hS 1).integrable le_rfl
  refine (integral_mono (𝒜.integrable_setIntegral_abs_density_sub ha n hS)
    (h1.add (integrable_const _)) fun ω =>
      𝒜.setIntegral_abs_density_sub_le_mass ha n _ hS).trans_eq ?_
  rw [integral_add' h1 (integrable_const _), 𝒜.integral_opinion_samplePrefix ha n hS,
    integral_const, probReal_univ, one_smul, two_mul]

 
theorem half_tvDist_mean_eq (ha : 0 < a) (n : ℕ) (x : Fin n → E) :
    tvDist ((𝒜.rule ha).opinion n x) (𝒜.meanOpinion P a n) / 2 =
      (∫ y, |𝒜.density a n x y - 𝒜.meanDensity P a n y| ∂Q₀) / 2 := by
  have h1 : IsProbabilityMeasure (Q₀.withDensity fun y => ENNReal.ofReal (𝒜.density a n x y)) := by
    rw [← 𝒜.opinion_eq_withDensity ha]
    infer_instance
  have h2 : IsProbabilityMeasure
      (Q₀.withDensity fun y => ENNReal.ofReal (𝒜.meanDensity P a n y)) :=
    𝒜.isProbabilityMeasure_meanOpinion ha n
  rw [𝒜.opinion_eq_withDensity ha, meanOpinion, tvDist_withDensity_eq
    (𝒜.measurable_density_right n x) (𝒜.measurable_meanDensity n)
      (fun y => (𝒜.density_pos ha n x y).le) (𝒜.meanDensity_nonneg ha n)]



theorem integral_half_tvDist_mean_le (ha : 0 < a) (n : ℕ) (t : Finset J) :
    ∫ ω, tvDist ((𝒜.rule ha).opinion n (samplePrefix n ω)) (𝒜.meanOpinion P a n) / 2
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      √(t.card * n) / (a + n) / 2 + (𝒜.meanOpinion P a n).real (𝒜.index n ⁻¹' t)ᶜ := by
  have hU := 𝒜.measurableSet_index n (t : Set J)
  have h1 (ω : ℕ → E) : ∫ y, |𝒜.density a n (samplePrefix n ω) y - 𝒜.meanDensity P a n y| ∂Q₀ =
      ∫ y in 𝒜.index n ⁻¹' t, |𝒜.density a n (samplePrefix n ω) y - 𝒜.meanDensity P a n y| ∂Q₀ +
        ∫ y in (𝒜.index n ⁻¹' t)ᶜ,
          |𝒜.density a n (samplePrefix n ω) y - 𝒜.meanDensity P a n y| ∂Q₀ :=
    (integral_add_compl hU
      ((𝒜.integrable_density ha n _).sub (𝒜.integrable_meanDensity ha n)).abs).symm
  simp_rw [𝒜.half_tvDist_mean_eq ha, h1]
  rw [integral_div, integral_add (𝒜.integrable_setIntegral_abs_density_sub ha n hU)
    (𝒜.integrable_setIntegral_abs_density_sub ha n hU.compl)]
  linarith [𝒜.integral_abs_density_sub_le (P := P) ha n t,
    𝒜.integral_abs_density_sub_le_mass (P := P) ha n hU.compl]

end RefiningPartition

end CovarianceLoss.Intervention
