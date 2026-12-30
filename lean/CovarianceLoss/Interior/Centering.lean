import CovarianceLoss.Interior.InProbability
import CovarianceLoss.Interior.WindowTransfer












namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

universe u

section Moments

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
  {Z : ℕ → Ω → ℝ} {C : ℝ}



theorem tendsto_integral_sq_of_fourth (hm : ∀ n, AEStronglyMeasurable (Z n) (μ n))
    (h4 : ∀ n, Integrable (fun ω => Z n ω ^ 4) (μ n))
    (hC : ∀ᶠ n in atTop, ∫ ω, Z n ω ^ 4 ∂(μ n) ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ n).real {ω | ε ≤ |Z n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, Z n ω ^ 2 ∂(μ n)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun u hu => Eventually.of_forall fun n =>
    hu.trans_le (integral_nonneg fun ω => sq_nonneg _), fun u hu => ?_⟩
  set ε := √(u / 4) with hεdef
  have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hε2 : ε ^ 2 = u / 4 := Real.sq_sqrt (by positivity)
  set D := max C 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  set M := 4 * D / u + 1 with hM
  have hM0 : 0 < M := by positivity
  have hDM : D / M ≤ u / 4 := by
    rw [div_le_iff₀ hM0, hM]
    field_simp
    nlinarith
  have h1 : Tendsto (fun n => M * (μ n).real {ω | ε ≤ |Z n ω|}) atTop (𝓝 0) := by
    simpa using (h ε hε).const_mul M
  filter_upwards [hC, h1.eventually_lt_const (show 0 < u / 4 by positivity)] with n hn h2
  have hS : NullMeasurableSet {ω | ε ≤ |Z n ω|} (μ n) :=
    aestronglyMeasurable_const.nullMeasurableSet_le (hm n).norm
  have hi1 : Integrable ({ω | ε ≤ |Z n ω|}.indicator fun _ => (1 : ℝ)) (μ n) :=
    (integrable_const 1).indicator₀ hS
  have hi2 : Integrable (fun ω => ε ^ 2 + M * {ω | ε ≤ |Z n ω|}.indicator (fun _ => (1 : ℝ)) ω)
      (μ n) := (integrable_const _).add (hi1.const_mul M)
  have h3 : ∫ ω, Z n ω ^ 2 ∂(μ n) ≤ ∫ ω, (ε ^ 2 +
      M * {ω | ε ≤ |Z n ω|}.indicator (fun _ => (1 : ℝ)) ω + M⁻¹ * Z n ω ^ 4) ∂(μ n) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
      (hi2.add ((h4 n).const_mul _))
      (ae_of_all _ fun ω => ?_)
    have h5 : 0 ≤ M⁻¹ * Z n ω ^ 4 := by positivity
    beta_reduce
    by_cases hω : ε ≤ |Z n ω|
    · rw [Set.indicator_of_mem (by exact hω), mul_one]
      rcases le_total (Z n ω ^ 2) M with h6 | h6
      · nlinarith [sq_nonneg ε]
      · have h7 : Z n ω ^ 2 ≤ M⁻¹ * Z n ω ^ 4 := by
          rw [le_inv_mul_iff₀ hM0]
          calc M * Z n ω ^ 2 ≤ Z n ω ^ 2 * Z n ω ^ 2 :=
                mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
            _ = Z n ω ^ 4 := by ring
        nlinarith [sq_nonneg ε]
    · rw [Set.indicator_of_notMem (by exact hω), mul_zero, add_zero]
      have h6 : Z n ω ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (not_le.mp hω).le 2
      linarith
  rw [integral_add hi2 ((h4 n).const_mul _),
    integral_add (integrable_const _) (hi1.const_mul M), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_indicator₀ hS, integral_const, smul_eq_mul,
    mul_one, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter] at h3
  have h8 : M⁻¹ * ∫ ω, Z n ω ^ 4 ∂(μ n) ≤ u / 4 := by
    refine le_trans ?_ hDM
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hn.trans (le_max_left _ _)) (inv_nonneg.mpr hM0.le)
  linarith

end Moments

section Deficit

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {B : ℝ}

 
noncomputable def deficit (Φ : E → H) (i : ℕ) (x : Fin i → E) : ℝ :=
  kernelLoss (R.opinion i x) ((R.smoothing i).sectR x) Φ

 
noncomputable def displacementSq (Φ : E → H) (i : ℕ) (x : Fin i → E) : ℝ :=
  ∫ y, ‖R.displacement Φ i x y‖ ^ 2 ∂(R.opinion i x)

theorem stronglyMeasurable_deficit (hΦ : StronglyMeasurable Φ) (i : ℕ) :
    StronglyMeasurable (deficit R Φ i) :=
  stronglyMeasurable_kernelLoss hΦ (R.opinion i) (R.smoothing i)

theorem stronglyMeasurable_displacementSq (hΦ : StronglyMeasurable Φ) (i : ℕ) :
    StronglyMeasurable (displacementSq R Φ i) :=
  ((R.stronglyMeasurable_displacement hΦ i).norm.pow 2).integral_kernel_prod_right'
    (κ := R.opinion i)

theorem stepDeficit_withStart (Φ : E → H) (n k : ℕ) (x : Fin n → E) (y : ℕ → E) :
    R.stepDeficit Φ n k (withStart x k y) =
      deficit R Φ (n + k) (samplePrefix (n + k) (joinedPath x y)) := by
  rw [samplePrefix_joinedPath]
  rfl

theorem displacementSq_nonneg (i : ℕ) (x : Fin i → E) : 0 ≤ displacementSq R Φ i x :=
  integral_nonneg fun _ => sq_nonneg _

theorem displacementSq_le (hB : ∀ y, ‖Φ y‖ ≤ B) (i : ℕ) (x : Fin i → E) :
    displacementSq R Φ i x ≤ (2 * B) ^ 2 := by
  have h := norm_integral_le_of_norm_le_const (μ := R.opinion i x)
    (f := fun y => ‖R.displacement Φ i x y‖ ^ 2) (C := (2 * B) ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (R.norm_displacement_le hB i x y) 2)
  rw [probReal_univ, mul_one] at h
  exact (Real.le_norm_self _).trans h

variable [CompleteSpace H]

theorem deficit_nonneg (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (i : ℕ)
    (x : Fin i → E) : 0 ≤ deficit R Φ i x :=
  integral_nonneg fun _ => featureVariance_nonneg hΦ hB _

theorem deficit_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (i : ℕ) (x : Fin i → E) :
    deficit R Φ i x ≤ B ^ 2 :=
  (invariant_variance (R.invariant i x) (memLp_two_of_norm_le hΦ hB _)).2.2.2.2.trans
    (featureVariance_le hB _)



theorem deficit_le_sqrt (hΦ : StronglyMeasurable Φ) (hB0 : 0 ≤ B) (hB : ∀ y, ‖Φ y‖ ≤ B) (i : ℕ)
    (x : Fin i → E) : deficit R Φ i x ≤ 2 * B * √(displacementSq R Φ i x) :=
  kernelLoss_le_sqrt (R.invariant i x) hΦ hB0 hB

 
theorem deficit_le_add (hΦ : StronglyMeasurable Φ) (hB0 : 0 ≤ B) (hB : ∀ y, ‖Φ y‖ ≤ B) {η : ℝ}
    (hη : 0 < η) (i : ℕ) (x : Fin i → E) :
    deficit R Φ i x ≤ η + B ^ 2 / η * displacementSq R Φ i x := by
  refine (deficit_le_sqrt R hΦ hB0 hB i x).trans ?_
  set s := √(displacementSq R Φ i x) with hs
  have h1 : displacementSq R Φ i x = s ^ 2 := (Real.sq_sqrt (displacementSq_nonneg R i x)).symm
  have h2 : η + B ^ 2 / η * s ^ 2 - 2 * B * s = (η - B * s) ^ 2 / η := by
    field_simp
    ring
  have h3 : 0 ≤ (η - B * s) ^ 2 / η := by positivity
  rw [h1]
  linarith

end Deficit

section Martingale

variable {E : Type u} [MeasurableSpace E]

 
def shiftedFiltration (E : Type*) [MeasurableSpace E] (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → E)) where
  seq k := prefixFiltration E (n + k)
  mono' _ _ h := (prefixFiltration E).mono (Nat.add_le_add_left h n)
  le' k := (prefixFiltration E).le (n + k)



theorem DrawsFrom.condExp_next [StandardBorelSpace E] [Nonempty E] {ν : Measure (ℕ → E)}
    [IsProbabilityMeasure ν] {κ : ∀ m, Kernel (Fin m → E) E} [∀ m, IsMarkovKernel (κ m)] {n m : ℕ}
    (h : DrawsFrom ν κ n) (hm : n ≤ m) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : (Fin m → E) × E → F} (hg : StronglyMeasurable g) {C : ℝ}
    (hC : ∀ z, ‖g z‖ ≤ C) :
    ν[fun ω => g (samplePrefix m ω, ω m) | prefixFiltration E m] =ᵐ[ν]
      fun ω => ∫ y, g (samplePrefix m ω, y) ∂(κ m (samplePrefix m ω)) := by
  have hi : Integrable (fun ω => g (samplePrefix m ω, ω m)) ν :=
    Integrable.of_bound (hg.comp_measurable (measurable_prefix_pair m)).aestronglyMeasurable C
      (ae_of_all _ fun ω => hC _)
  have h1 := condExp_prod_ae_eq_integral_condDistrib (μ := ν) (measurable_samplePrefix m)
    (measurable_pi_apply m).aemeasurable hg hi
  have h2 := ae_of_ae_map (measurable_samplePrefix m).aemeasurable
    ((hasCondDistrib_iff_condDistrib_ae_eq (measurable_samplePrefix m).aemeasurable
      (measurable_pi_apply m).aemeasurable).mp (h m hm))
  refine h1.trans ?_
  filter_upwards [h2] with ω hω
  rw [hω]

variable {a : ℝ} (R : HarmonicRule E a) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Φ : E → H} {B : ℝ}

 
noncomputable def displacementSum (Φ : E → H) (n : ℕ) (ω : ℕ → E) : H :=
  ∑ i ∈ range n, R.displacement Φ i (samplePrefix i ω) (ω i)

theorem displacementSum_succ_sub (n k : ℕ) (ω : ℕ → E) :
    (displacementSum R Φ (n + (k + 1)) ω - displacementSum R Φ n ω) -
      (displacementSum R Φ (n + k) ω - displacementSum R Φ n ω) =
      R.displacement Φ (n + k) (samplePrefix (n + k) ω) (ω (n + k)) := by
  rw [sub_sub_sub_cancel_right, ← Nat.add_assoc, displacementSum, sum_range_succ, displacementSum,
    add_sub_cancel_left]

theorem stronglyMeasurable_displacementSum (hΦ : StronglyMeasurable Φ) {n N : ℕ} (h : n ≤ N) :
    StronglyMeasurable[prefixFiltration E N] (displacementSum R Φ n) := by
  have h1 (i : ℕ) (hi : i ∈ range n) : StronglyMeasurable[prefixFiltration E N]
      fun ω : ℕ → E => R.displacement Φ i (samplePrefix i ω) (ω i) :=
    StronglyMeasurable.comp_measurable
      (f := fun z : (Fin i → E) × E => R.displacement Φ i z.1 z.2)
      (g := fun ω : ℕ → E => (samplePrefix i ω, ω i)) (R.stronglyMeasurable_displacement hΦ i)
      (measurable_prefix_next ((mem_range.mp hi).trans_le h))
  exact Finset.stronglyMeasurable_fun_sum _ h1

variable [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] {ν : Measure (ℕ → E)}
  [IsProbabilityMeasure ν] {n : ℕ}



theorem boundedMartingale_displacementSum (h : DrawsFrom ν R.opinion n)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    BoundedMartingale ν (shiftedFiltration E n)
      (fun k ω => displacementSum R Φ (n + k) ω - displacementSum R Φ n ω) fun _ => 2 * B where
  start := ae_of_all _ fun ω => by simp
  adapted k := (stronglyMeasurable_displacementSum R hΦ le_rfl).sub
    (stronglyMeasurable_displacementSum R hΦ (Nat.le_add_right n k))
  bound k := ae_of_all _ fun ω => by
    rw [displacementSum_succ_sub]
    exact R.norm_displacement_le hB _ _ _
  centred k := by
    simp only [displacementSum_succ_sub]
    refine (h.condExp_next (Nat.le_add_right n k) (R.stronglyMeasurable_displacement hΦ (n + k))
      fun z => R.norm_displacement_le hB _ _ _).trans (ae_of_all _ fun ω => ?_)
    exact R.integral_displacement_opinion hΦ hB _ _

 
theorem integral_sq_displacementSum (h : DrawsFrom ν R.opinion n) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (K : ℕ) :
    ∫ ω, ‖displacementSum R Φ (n + K) ω - displacementSum R Φ n ω‖ ^ 2 ∂ν =
      ∑ j ∈ range K, ∫ ω, displacementSq R Φ (n + j) (samplePrefix (n + j) ω) ∂ν := by
  have hM := boundedMartingale_displacementSum R h hΦ hB
  induction K with
  | zero => simp
  | succ K ih =>
    rw [hM.second_moment_succ K, ih, sum_range_succ]
    congr 1
    simp only [displacementSum_succ_sub]
    exact h.integral_next (Nat.le_add_right n K)
      (g := fun z => ‖R.displacement Φ (n + K) z.1 z.2‖ ^ 2)
      ((R.stronglyMeasurable_displacement hΦ (n + K)).norm.pow 2) (C := (2 * B) ^ 2) fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (R.norm_displacement_le hB _ _ _) 2

 
theorem integral_pow_four_displacementSum_le (h : DrawsFrom ν R.opinion n)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (K : ℕ) :
    ∫ ω, ‖displacementSum R Φ (n + K) ω - displacementSum R Φ n ω‖ ^ 4 ∂ν ≤
      4 * (K * (2 * B) ^ 2) ^ 2 := by
  have h1 := (boundedMartingale_displacementSum R h hΦ hB).fourth_moment_le K
  rwa [sum_const, card_range, nsmul_eq_mul] at h1

end Martingale

section Series

variable {c : ℕ → ℝ} {C s : ℝ}

theorem sum_harmonic_tail_le (h0 : ∀ k, 0 ≤ c k) (hC : ∀ k, c k ≤ C) (hs : 0 ≤ s) (M : ℕ) :
    ∑ k ∈ range M, c k / ((s + k + 1) * (s + k + 2)) ≤ C * ((s + 1)⁻¹ - (s + M + 1)⁻¹) := by
  have hC0 : 0 ≤ C := (h0 0).trans (hC 0)
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have h1 : c M / ((s + M + 1) * (s + M + 2)) ≤
        C * ((s + M + 1)⁻¹ - (s + (M + 1 : ℕ) + 1)⁻¹) := by
      have h2 : (s + M + 1)⁻¹ - (s + (M + 1 : ℕ) + 1)⁻¹ = 1 / ((s + M + 1) * (s + M + 2)) := by
        push_cast
        field_simp
        ring
      rw [h2, mul_one_div]
      exact div_le_div_of_nonneg_right (hC M) (by positivity)
    linarith

 
theorem loss_series_le (h0 : ∀ k, 0 ≤ c k) (hC : ∀ k, c k ≤ C) {n : ℕ} (hn : 0 < n)
    (hns : (n : ℝ) ≤ s) (K : ℕ) :
    n * ∑' k : ℕ, c k / ((s + k + 1) * (s + k + 2)) ≤
      (n : ℝ)⁻¹ * ∑ k ∈ range K, c k + C * (n / (s + K + 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 ≤ s := hn'.le.trans hns
  have hC0 : 0 ≤ C := (h0 0).trans (hC 0)
  have h1 : ∑' k : ℕ, c k / ((s + k + 1) * (s + k + 2)) ≤
      (n ^ 2 : ℝ)⁻¹ * ∑ k ∈ range K, c k + C * (s + K + 1)⁻¹ := by
    refine Real.tsum_le_of_sum_range_le (fun k => div_nonneg (h0 k) (by positivity)) fun M => ?_
    have h2 : ∑ k ∈ range M, c k / ((s + k + 1) * (s + k + 2)) ≤
        ∑ k ∈ range (K + M), c k / ((s + k + 1) * (s + k + 2)) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left M K))
        fun k _ _ => div_nonneg (h0 k) (by positivity)
    refine h2.trans ?_
    rw [sum_range_add]
    refine add_le_add ?_ ?_
    · rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (h0 k)
      have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    · have h3 := sum_harmonic_tail_le (c := fun k => c (K + k)) (s := s + K)
        (fun k => h0 _) (fun k => hC _) (by positivity) M
      have h4 : 0 ≤ C * (s + K + M + 1)⁻¹ := by positivity
      have h5 (k : ℕ) : c (K + k) / ((s + (K + k : ℕ) + 1) * (s + (K + k : ℕ) + 2)) =
          c (K + k) / ((s + K + k + 1) * (s + K + k + 2)) := by
        push_cast
        ring_nf
      simp only [h5]
      rw [mul_sub] at h3
      linarith
  refine (mul_le_mul_of_nonneg_left h1 hn'.le).trans (le_of_eq ?_)
  field_simp

 
theorem le_loss_series (h0 : ∀ k, 0 ≤ c k) (hC : ∀ k, c k ≤ C) {n : ℕ} (hn : 0 < n) (hs : 0 ≤ s)
    (K : ℕ) :
    (n : ℝ)⁻¹ * ∑ k ∈ range K, c k ≤ (s + K) * (s + K + 1) / n ^ 2 *
      (n * ∑' k : ℕ, c k / ((s + k + 1) * (s + k + 2))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum := summable_harmonic_loss hs h0 hC
  have h1 := hsum.sum_le_tsum (range K) fun k _ => div_nonneg (h0 k) (by positivity)
  have h2 : ∑ k ∈ range K, c k ≤
      (s + K) * (s + K + 1) * ∑ k ∈ range K, c k / ((s + k + 1) * (s + k + 2)) := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have h3 : ((k : ℝ) + 1) ≤ K := by exact_mod_cast mem_range.mp hk
    have h4 : (s + k + 1) * (s + k + 2) ≤ (s + K) * (s + K + 1) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right h4 (h0 k)
  calc (n : ℝ)⁻¹ * ∑ k ∈ range K, c k
      ≤ (n : ℝ)⁻¹ * ((s + K) * (s + K + 1) * ∑' k : ℕ, c k / ((s + k + 1) * (s + k + 2))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
          (by positivity)
    _ = _ := by field_simp

end Series

end CovarianceLoss.Interior
