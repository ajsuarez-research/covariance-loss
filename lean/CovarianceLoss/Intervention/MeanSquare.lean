import CovarianceLoss.Intervention.Budget












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

namespace Mixture

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} {M : Mixture R} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {Ψ : E → H} {B L : ℝ} {m : ℕ → ℝ}
  (P : Measure E) [IsProbabilityMeasure P]

variable (R Ψ) in
 
noncomputable def scaledError (n : ℕ) (ω : ℕ → E) : H :=
  (a + n) • (∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, Ψ y ∂P)

variable (R Ψ) in
 
noncomputable def noise (n : ℕ) (ω : ℕ → E) : H :=
  ∫ z, Ψ z ∂(R.smoothing n (samplePrefix n ω, ω n)) -
    nextMean P (fun n x y => ∫ z, Ψ z ∂(R.smoothing n (x, y))) n (samplePrefix n ω)

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
theorem norm_scaledError_le (ha : 0 ≤ a) (hB : ∀ y, ‖Ψ y‖ ≤ B) (n : ℕ) (ω : ℕ → E) :
    ‖scaledError R Ψ P n ω‖ ≤ 2 * B * (a + n) := by
  have h (q : Measure E) [IsProbabilityMeasure q] : ‖∫ y, Ψ y ∂q‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := q) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  rw [scaledError, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith [norm_sub_le (∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω))) (∫ y, Ψ y ∂P),
    h (R.opinion n (samplePrefix n ω)), h P]




theorem budgetedRecursion (ha : 0 < a) (hm : M.WithinBudget m) (S : M.BoundedOperators Ψ L)
    (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) :
    BudgetedRecursion (Measure.infinitePi fun _ : ℕ => P) (prefixFiltration E) a (1 + L) (2 * B) m
      (fun n ω => M.weight n (samplePrefix n ω))
      (fun n ω => nextMean P (R.displacement Ψ) n (samplePrefix n ω)) (noise R Ψ P)
      (scaledError R Ψ P) where
  step n ω := by
    have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable Ψ q :=
      Integrable.of_bound hΨ.aestronglyMeasurable B (ae_of_all _ hB)
    have hK (x : Fin n → E) (y : E) : ‖∫ z, Ψ z ∂(R.smoothing n (x, y))‖ ≤ B := by
      have h := norm_integral_le_of_norm_le_const (μ := R.smoothing n (x, y)) (ae_of_all _ hB)
      rwa [probReal_univ, mul_one] at h
    have hiK : Integrable (fun y => ∫ z, Ψ z ∂(R.smoothing n (samplePrefix n ω, y))) P :=
      Integrable.of_bound ((hΨ.integral_kernel (κ := R.smoothing n)).comp_measurable
        measurable_prodMk_left).aestronglyMeasurable B (ae_of_all _ (hK _))
    have h1 : nextMean P (R.displacement Ψ) n (samplePrefix n ω) =
        nextMean P (fun n x y => ∫ z, Ψ z ∂(R.smoothing n (x, y))) n (samplePrefix n ω) -
          ∫ y, Ψ y ∂P := by
      simp only [nextMean, HarmonicRule.displacement]
      exact integral_sub hiK (hi P)
    rw [scaledError, smul_sub, R.smul_opinion_succ ha.le hΨ hB n ω, scaledError, noise, h1]
    push_cast
    module
  adapted n := by
    have h1 : StronglyMeasurable fun x : Fin n → E =>
        (a + n) • (∫ y, Ψ y ∂(R.opinion n x) - ∫ y, Ψ y ∂P) :=
      ((hΨ.integral_kernel (κ := R.opinion n)).sub stronglyMeasurable_const).const_smul _
    exact h1.comp_measurable (comap_measurable (samplePrefix n))
  adapted_drift n :=
    (stronglyMeasurable_nextMean (R.stronglyMeasurable_displacement hΨ) n).comp_measurable
      (comap_measurable (samplePrefix n))
  adapted_weight n :=
    (M.measurable_weight n).stronglyMeasurable.comp_measurable (comap_measurable (samplePrefix n))
  weight_nonneg n ω := M.weight_nonneg n _
  weight_le_one n ω := M.weight_le_one n _
  budget n ω := by
    rw [spent, ← M.used_samplePrefix]
    exact hm n _
  drift_le n ω := by
    refine (S.norm_nextMean_displacement_le hΨ hB n _).trans_eq ?_
    have hc : 0 < a + n := by positivity
    rw [scaledError, norm_smul, Real.norm_of_nonneg hc.le]
    field_simp
  noise_le n := ae_of_all _ fun ω =>
    norm_sub_nextMean_le (P := P) (g := fun n x y => ∫ z, Ψ z ∂(R.smoothing n (x, y)))
      (fun n x y => by
        have h := norm_integral_le_of_norm_le_const (μ := R.smoothing n (x, y)) (ae_of_all _ hB)
        rwa [probReal_univ, mul_one] at h) n (samplePrefix n ω) (ω n)
  centred n := by
    have h1 := (boundedMartingale_centredSum (P := P)
      (g := fun n x y => ∫ z, Ψ z ∂(R.smoothing n (x, y))) (C := B)
      (fun n => hΨ.integral_kernel (κ := R.smoothing n)) (fun n x y => by
        have h := norm_integral_le_of_norm_le_const (μ := R.smoothing n (x, y)) (ae_of_all _ hB)
        rwa [probReal_univ, mul_one] at h)).centred n
    simp only [centredSum_succ_sub] at h1
    exact h1

 
theorem integral_sq_centredSum_le (hm : M.WithinBudget m) (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) (n : ℕ) :
    ∫ ω, ‖centredSum P (R.displacement Ψ) n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      4 * B ^ 2 * m n := by
  rw [integral_sq_centredSum (R.stronglyMeasurable_displacement hΨ) (R.norm_displacement_le hB)]
  have hwm (i : ℕ) : StronglyMeasurable fun ω : ℕ → E => M.weight i (samplePrefix i ω) :=
    (M.measurable_weight i).stronglyMeasurable.comp_measurable (measurable_samplePrefix i)
  have hwi (i : ℕ) : Integrable (fun ω : ℕ → E => M.weight i (samplePrefix i ω))
      (Measure.infinitePi fun _ : ℕ => P) :=
    Integrable.of_bound (hwm i).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (M.weight_nonneg i _)]
      exact M.weight_le_one i _)
  have h1 (i : ℕ) : ∫ ω, nextVariance P (R.displacement Ψ) i (samplePrefix i ω)
      ∂(Measure.infinitePi fun _ : ℕ => P) ≤
        ∫ ω, 4 * B ^ 2 * M.weight i (samplePrefix i ω) ∂(Measure.infinitePi fun _ : ℕ => P) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => nextVariance_nonneg i _)
      ((hwi i).const_mul _) (ae_of_all _ fun ω => ?_)
    refine (R.nextVariance_displacement_le hΨ i (samplePrefix i ω)
      (M.norm_displacement_le hΨ hB i (samplePrefix i ω))).trans ?_
    have h2 := M.weight_nonneg i (samplePrefix i ω)
    have h3 := M.weight_le_one i (samplePrefix i ω)
    have h4 : M.weight i (samplePrefix i ω) ^ 2 ≤ M.weight i (samplePrefix i ω) := by nlinarith
    calc (2 * B * M.weight i (samplePrefix i ω)) ^ 2 =
          4 * B ^ 2 * M.weight i (samplePrefix i ω) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← integral_finsetSum _ fun i _ => (hwi i).const_mul _]
  have h5 (ω : ℕ → E) : ∑ i ∈ range n, 4 * B ^ 2 * M.weight i (samplePrefix i ω) ≤
      4 * B ^ 2 * m n := by
    rw [← mul_sum, ← M.used_samplePrefix]
    exact mul_le_mul_of_nonneg_left (hm n _) (by positivity)
  have h6 := integral_mono (integrable_finsetSum (range n) fun i _ => (hwi i).const_mul (4 * B ^ 2))
    (integrable_const (4 * B ^ 2 * m n)) h5
  rwa [integral_const, probReal_univ, one_smul] at h6

 
theorem integral_sq_sum_nextMean_le (ha : 0 < a) (hm : M.WithinBudget m)
    (S : M.BoundedOperators Ψ L) (hL : 0 ≤ L) (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B)
    {l θ : ℝ} {n₀ : ℕ} (hr : BudgetRegime a (1 + L) l θ m n₀) (n : ℕ) :
    ∫ ω, ‖∑ i ∈ range n, nextMean P (R.displacement Ψ) i (samplePrefix i ω)‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      504 * ((1 + L) * (a + n₀) * B) ^ 2 * (1 + m n) := by
  have h := budgetedRecursion P ha hm S hΨ hB
  have hU := norm_scaledError_le (Ψ := Ψ) (R := R) P ha.le hB
  have hc := hr.one_le_mass
  have hn0 : (n₀ : ℝ) ≤ a + n₀ := by linarith
  have hr0 := hm.nonneg n
  set c := a + (n₀ : ℝ) with hcdef
  set r := m n with hrdef
  have h0 : MemLp (scaledError R Ψ P 0) 2 (Measure.infinitePi fun _ : ℕ => P) :=
    MemLp.of_bound (h.aestronglyMeasurable 0) _ (ae_of_all _ fun ω => hU 0 ω)
  have hstart : ∫ ω, ‖scaledError R Ψ P n₀ ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      4 * B ^ 2 * c * c := by
    have h1 := integral_mono_of_nonneg (μ := Measure.infinitePi fun _ : ℕ => P)
      (ae_of_all _ fun ω => sq_nonneg _) (integrable_const ((2 * B * c) ^ 2))
      (ae_of_all _ fun ω => pow_le_pow_left₀ (norm_nonneg _) (hU n₀ ω) 2)
    rw [integral_const, probReal_univ, one_smul] at h1
    exact h1.trans_eq (by ring)
  have hβ : 2 * (2 * B) ^ 2 ≤ (1 - θ) * (4 * B ^ 2 * c) := by
    nlinarith [mul_le_mul_of_nonneg_left hr.large (by positivity : 0 ≤ 4 * B ^ 2)]
  have hbudget (ω : ℕ → E) : spent (fun n ω => M.weight n (samplePrefix n ω)) n ω ≤ r :=
    h.budget n ω
  have h1 := h.integral_sq_sum_le hr h0 hstart hβ (b := 2 * B) (fun i _ ω => hU i ω) hbudget
  have h2 (ω : ℕ → E) : ‖∑ i ∈ range n, nextMean P (R.displacement Ψ) i (samplePrefix i ω)‖ ^ 2 ≤
      (1 + L) ^ 2 * (∑ i ∈ range n, M.weight i (samplePrefix i ω) *
        (‖scaledError R Ψ P i ω‖ / (a + i))) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => (h.drift_le i ω).trans_eq ?_
    ring
  have hi : Integrable (fun ω => (∑ i ∈ range n, M.weight i (samplePrefix i ω) *
      (‖scaledError R Ψ P i ω‖ / (a + i))) ^ 2) (Measure.infinitePi fun _ : ℕ => P) :=
    (memLp_finsetSum _ fun i _ =>
      h.memLp_overlap (h.memLp ha (by positivity) h0 i)).integrable_sq
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (hi.const_mul _)
    (ae_of_all _ h2)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans ?_
  have h3 : 3 * ((2 * B) ^ 2 * (n₀ : ℝ) ^ 2 + 27 * (4 * B ^ 2 * c) * (c + 1 + r) +
      3 * r * (4 * B ^ 2 * c + (2 * B) ^ 2)) ≤ 504 * (c * B) ^ 2 * (1 + r) := by
    have h4 : (n₀ : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn0 2
    have h5 : (n₀ : ℝ) ^ 2 + 27 * c * (c + 1 + r) + 3 * r * (c + 1) ≤ 42 * c ^ 2 * (1 + r) := by
      nlinarith [mul_nonneg hr0 (by linarith : 0 ≤ c - 2), mul_nonneg hr0 (sq_nonneg (c - 2)),
        mul_nonneg (by linarith : 0 ≤ c - 2) (by linarith : 0 ≤ c)]
    nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 12 * B ^ 2)]
  calc (1 + L) ^ 2 * (3 * ((2 * B) ^ 2 * (n₀ : ℝ) ^ 2 + 27 * (4 * B ^ 2 * c) * (c + 1 + r) +
        3 * r * (4 * B ^ 2 * c + (2 * B) ^ 2))) ≤
      (1 + L) ^ 2 * (504 * (c * B) ^ 2 * (1 + r)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = _ := by ring



theorem integral_sq_centering_le (ha : 0 < a) (hm : M.WithinBudget m)
    (S : M.BoundedOperators Ψ L) (hL : 0 ≤ L) (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B)
    {l θ : ℝ} {n₀ : ℕ} (hr : BudgetRegime a (1 + L) l θ m n₀) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ‖√n • (∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Ψ n (samplePrefix n ω))‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      (40 * ((1 + L) * (a + n₀) * B)) ^ 2 * ((1 + m n) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
  have hs2 : ((√(n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hn0.le]
  have hmart := boundedMartingale_centredSum (P := P) (R.stronglyMeasurable_displacement hΨ)
    (R.norm_displacement_le hB)
  have hmean : MemLp (fun ω : ℕ → E =>
      ∑ i ∈ range n, nextMean P (R.displacement Ψ) i (samplePrefix i ω)) 2
      (Measure.infinitePi fun _ : ℕ => P) := by
    refine memLp_finsetSum _ fun i _ => MemLp.of_bound ((stronglyMeasurable_nextMean
      (R.stronglyMeasurable_displacement hΨ) i).comp_measurable
        (measurable_samplePrefix i)).aestronglyMeasurable (2 * B) (ae_of_all _ fun ω => ?_)
    exact norm_nextMean_le (R.norm_displacement_le hB) i _
  have h1 (ω : ℕ → E) : ‖√n • (∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Ψ n (samplePrefix n ω))‖ ^ 2 ≤ 3 * (n : ℝ)⁻¹ * ((a * (2 * B)) ^ 2 +
        ‖∑ i ∈ range n, nextMean P (R.displacement Ψ) i (samplePrefix i ω)‖ ^ 2 +
          ‖centredSum P (R.displacement Ψ) n ω‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (R.norm_centering_le (P := P) ha.le hΨ hB hn ω)
      2).trans ((add_sq_three_le _ _ _).trans_eq ?_)
    rw [norm_mul, norm_norm, norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
    simp only [mul_pow, hs2]
    ring
  have hi1 : Integrable (fun ω : ℕ → E => (a * (2 * B)) ^ 2 +
      ‖∑ i ∈ range n, nextMean P (R.displacement Ψ) i (samplePrefix i ω)‖ ^ 2)
      (Measure.infinitePi fun _ : ℕ => P) :=
    (integrable_const _).add hmean.norm.integrable_sq
  have hi2 := (hmart.memLp n 2).norm.integrable_sq
  have hi3 : Integrable (fun ω : ℕ → E => (a * (2 * B)) ^ 2 +
      ‖∑ i ∈ range n, nextMean P (R.displacement Ψ) i (samplePrefix i ω)‖ ^ 2 +
        ‖centredSum P (R.displacement Ψ) n ω‖ ^ 2) (Measure.infinitePi fun _ : ℕ => P) :=
    hi1.add hi2
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (hi3.const_mul _)
    (ae_of_all _ h1)).trans ?_
  rw [integral_const_mul, integral_add hi1 hi2,
    integral_add (integrable_const _) hmean.norm.integrable_sq, integral_const, probReal_univ,
    one_smul]
  have h2 := integral_sq_sum_nextMean_le P ha hm S hL hΨ hB hr n
  have h3 := integral_sq_centredSum_le P hm hΨ hB n
  have hc := hr.one_le_mass
  have hr0 := hm.nonneg n
  have hac : a ≤ a + n₀ := by linarith [Nat.cast_nonneg (α := ℝ) n₀]
  set c := a + (n₀ : ℝ) with hcdef
  set r := m n with hrdef
  have h4 : (a * (2 * B)) ^ 2 + 504 * ((1 + L) * c * B) ^ 2 * (1 + r) + 4 * B ^ 2 * r ≤
      508 * ((1 + L) * c * B) ^ 2 * (1 + r) := by
    have h5 : a ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ha.le hac 2
    have h6 : 1 ≤ (1 + L) ^ 2 := one_le_pow₀ (by linarith)
    have h7 : c ^ 2 ≤ (1 + L) ^ 2 * c ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h6
    have h8 : a ^ 2 + r ≤ (1 + L) ^ 2 * c ^ 2 * (1 + r) := by
      have h9 : 1 ≤ (1 + L) ^ 2 * c ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h9 hr0]
    nlinarith [mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 4 * B ^ 2)]
  have h9 : 0 ≤ 3 * (n : ℝ)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_left (by linarith : _ ≤ 508 * ((1 + L) * c * B) ^ 2 * (1 + r))
    h9).trans ?_
  have h10 : 0 ≤ ((1 + L) * c * B) ^ 2 * ((1 + r) / n) :=
    mul_nonneg (sq_nonneg _) (div_nonneg (by linarith) hn0.le)
  calc 3 * (n : ℝ)⁻¹ * (508 * ((1 + L) * c * B) ^ 2 * (1 + r)) =
        1524 * (((1 + L) * c * B) ^ 2 * ((1 + r) / n)) := by ring
    _ ≤ 1600 * (((1 + L) * c * B) ^ 2 * ((1 + r) / n)) := by linarith
    _ = _ := by ring

end Mixture

section Affine

variable {E : Type*} [MeasurableSpace E] {H₀ H : Type*} [NormedAddCommGroup H₀]
  [InnerProductSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {Ψ : E → H₀} {B : ℝ}

 
theorem integral_affine (c₀ : H) (T : H₀ →L[ℝ] H) (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) (q : Measure E) [IsProbabilityMeasure q] :
    ∫ y, (c₀ + T (Ψ y)) ∂q = c₀ + T (∫ y, Ψ y ∂q) := by
  have hi : Integrable Ψ q := Integrable.of_bound hΨ.aestronglyMeasurable B (ae_of_all _ hB)
  rw [integral_add (integrable_const _) (T.integrable_comp hi), integral_const, probReal_univ,
    one_smul, T.integral_comp_comm hi]

omit [MeasurableSpace E] [CompleteSpace H₀] [CompleteSpace H] in
theorem empiricalMean_affine (c₀ : H) (T : H₀ →L[ℝ] H) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    empiricalMean (fun y => c₀ + T (Ψ y)) n x = c₀ + T (empiricalMean Ψ n x) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [empiricalMean, empiricalMean, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_add, map_smul, map_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn0,
    one_smul]

 
theorem centering_affine (c₀ : H) (T : H₀ →L[ℝ] H) (hΨ : StronglyMeasurable Ψ)
    (hB : ∀ y, ‖Ψ y‖ ≤ B) (q : Measure E) [IsProbabilityMeasure q] {n : ℕ} (hn : 0 < n)
    (x : Fin n → E) :
    √n • (∫ y, (c₀ + T (Ψ y)) ∂q - empiricalMean (fun y => c₀ + T (Ψ y)) n x) =
      T (√n • (∫ y, Ψ y ∂q - empiricalMean Ψ n x)) := by
  rw [integral_affine c₀ T hΨ hB q, empiricalMean_affine c₀ T hn, add_sub_add_left_eq_sub,
    map_smul, map_sub]

end Affine

 
theorem sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

 
theorem tendsto_rate {m : ℕ → ℝ} (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ + √(m n / n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 := (Real.continuous_sqrt.tendsto 0).comp hm
  rw [Real.sqrt_zero] at h2
  simpa using h1.add h2

section Uniform

universe v w







theorem exists_uniform_centering_bound_of_lt {a : ℝ} (ha : 0 < a) {m : ℕ → ℝ} {B L τ ρ : ℝ}
    (hρ : ρ < 1) (hm : ∀ᶠ n : ℕ in atTop, 2 * (1 + L) * m n ≤ ρ * n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type u) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
      (H₀ : Type v) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
      (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (R : HarmonicRule E a) (M : Mixture R) (Ψ : E → H₀) (c₀ : H) (T : H₀ →L[ℝ] H)
      (P : Measure E) [IsProbabilityMeasure P], M.WithinBudget m → M.BoundedOperators Ψ L →
      StronglyMeasurable Ψ → (∀ y, ‖Ψ y‖ ≤ B) → ‖T‖ ≤ τ → ∀ n : ℕ, 0 < n →
        √(∫ ω, ‖√n • (∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) -
          empiricalMean (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω))‖ ^ 2
            ∂(Measure.infinitePi fun _ : ℕ => P)) ≤ C * ((√n)⁻¹ + √(m n / n)) := by
  rcases lt_or_ge L 0 with hL | hL
  · refine ⟨0, le_rfl, fun E _ _ _ H₀ _ _ _ H _ _ _ R M Ψ c₀ T P _ _ S => ?_⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty (Fin 0 → E))
    exact absurd ((norm_nonneg _).trans (S.norm_op_le 0 x)) (not_le.2 hL)
  have hκ : 0 ≤ 1 + L := by linarith
  have hreg : ∀ᶠ n : ℕ in atTop, 2 * (1 + L) * m n ≤ max ρ 0 * (a + n) := by
    filter_upwards [hm] with n hn
    refine hn.trans ((mul_le_mul_of_nonneg_right (le_max_left ρ 0) (Nat.cast_nonneg n)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (le_max_right ρ 0)))
  obtain ⟨l, θ, n₀, hr⟩ := exists_budgetRegime ha hκ (max_lt hρ one_pos) hreg
  refine ⟨|τ| * (40 * ((1 + L) * (a + n₀) * |B|)), by positivity,
    fun E _ _ _ H₀ _ _ _ H _ _ _ R M Ψ c₀ T P _ hbud S hΨ hB hT n hn => ?_⟩
  have hB' (y : E) : ‖Ψ y‖ ≤ |B| := (hB y).trans (le_abs_self B)
  have h1 := Mixture.integral_sq_centering_le P ha hbud S hL hΨ hB' hr hn
  have hr0 := hbud.nonneg n
  set K := 40 * ((1 + L) * (a + n₀) * |B|) with hK
  have hK0 : 0 ≤ K := by positivity
  have hm2 : MemLp (fun ω : ℕ → E => √n • (∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Ψ n (samplePrefix n ω))) 2 (Measure.infinitePi fun _ : ℕ => P) := by
    refine MemLp.of_bound ?_ (√n * (2 * |B|)) (ae_of_all _ fun ω => ?_)
    · exact ((((hΨ.integral_kernel (κ := R.opinion n)).sub
        (stronglyMeasurable_empiricalMean hΨ n)).const_smul _).comp_measurable
          (measurable_samplePrefix n)).aestronglyMeasurable
    · have h3 := norm_integral_le_of_norm_le_const (μ := R.opinion n (samplePrefix n ω))
        (ae_of_all _ hB')
      rw [probReal_univ, mul_one] at h3
      have h4 := norm_empiricalMean_le hB' hn (samplePrefix n ω)
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      linarith [norm_sub_le (∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)))
        (empiricalMean Ψ n (samplePrefix n ω))]
  have h2 : ∫ ω, ‖√n • (∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω))‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤ (|τ| * K) ^ 2 * ((1 + m n) / n) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
      (hm2.norm.integrable_sq.const_mul (|τ| ^ 2)) (ae_of_all _ fun ω => ?_)).trans ?_
    · beta_reduce
      rw [centering_affine c₀ T hΨ hB _ hn, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (T.le_of_opNorm_le (hT.trans (le_abs_self τ)) _) 2
    · rw [integral_const_mul, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  refine (Real.sqrt_le_sqrt h2).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), add_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sqrt_add_le (by positivity) (by positivity)).trans_eq ?_
  rw [one_div, Real.sqrt_inv]







theorem exists_uniform_centering_bound {a : ℝ} (ha : 0 < a) {m : ℕ → ℝ} (B L τ : ℝ)
    (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ + √(m n / n)) atTop (𝓝 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type u) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
      (H₀ : Type v) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
      (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (R : HarmonicRule E a) (M : Mixture R) (Ψ : E → H₀) (c₀ : H) (T : H₀ →L[ℝ] H)
      (P : Measure E) [IsProbabilityMeasure P], M.WithinBudget m → M.BoundedOperators Ψ L →
      StronglyMeasurable Ψ → (∀ y, ‖Ψ y‖ ≤ B) → ‖T‖ ≤ τ → ∀ n : ℕ, 0 < n →
        √(∫ ω, ‖√n • (∫ y, (c₀ + T (Ψ y)) ∂(R.opinion n (samplePrefix n ω)) -
          empiricalMean (fun y => c₀ + T (Ψ y)) n (samplePrefix n ω))‖ ^ 2
            ∂(Measure.infinitePi fun _ : ℕ => P)) ≤ C * ((√n)⁻¹ + √(m n / n)) := by
  refine ⟨tendsto_rate hm, exists_uniform_centering_bound_of_lt ha (ρ := 1 / 2) (by norm_num) ?_⟩
  have h1 := hm.const_mul (2 * (1 + L))
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2), eventually_gt_atTop 0]
    with n hn hn0
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [← mul_div_assoc, div_le_iff₀ hn1] at hn
  exact hn

end Uniform

end CovarianceLoss.Intervention
