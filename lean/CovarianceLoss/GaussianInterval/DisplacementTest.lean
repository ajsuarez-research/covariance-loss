import Statlib.Divergence.Hellinger.TotalVariation
import Statlib.Divergence.TotalVariation.Integral
import CovarianceLoss.GaussianInterval.PastOccupation










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology RealInnerProductSpace

universe u

 
noncomputable def hellingerDist {E : Type*} [MeasurableSpace E] (P Q : Measure E) : ℝ :=
  √(sqHellinger P Q).toReal

section Distances

variable {E : Type*} [MeasurableSpace E] {P Q : Measure E} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem hellingerDist_nonneg : 0 ≤ hellingerDist P Q :=
  Real.sqrt_nonneg _

theorem hellingerDist_le_one : hellingerDist P Q ≤ 1 :=
  Real.sqrt_le_one.2 toReal_sqHellinger_le_one

 
theorem tvDist_le_hellingerDist : tvDist P Q ≤ 2 * √2 * hellingerDist P Q := by
  have h1 := tvDist_div_two_le_sqrt_sqHellinger_mul (μ := P) (ν := Q)
  have h2 : (0 : ℝ) ≤ (sqHellinger P Q).toReal := ENNReal.toReal_nonneg
  have h3 : √((sqHellinger P Q).toReal * (2 - (sqHellinger P Q).toReal)) ≤
      √2 * hellingerDist P Q := by
    rw [hellingerDist, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

 
theorem norm_integral_sub_le_tvDist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {g : E → H} (hg : StronglyMeasurable g) {δ : ℝ} (hδ : ∀ y, ‖g y‖ ≤ δ) :
    ‖∫ y, g y ∂P - ∫ y, g y ∂Q‖ ≤ tvDist P Q * δ := by
  have hi (p : Measure E) [IsProbabilityMeasure p] : Integrable g p :=
    Integrable.of_bound hg.aestronglyMeasurable δ (ae_of_all _ hδ)
  have hδ0 : 0 ≤ δ := by
    obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure P
    exact (norm_nonneg _).trans (hδ y)
  rcases hδ0.eq_or_lt with h0 | h0
  · have hz : g = fun _ => 0 := funext fun y => norm_le_zero_iff.1 (h0 ▸ hδ y)
    simp [hz, ← h0]
  set D := ∫ y, g y ∂P - ∫ y, g y ∂Q with hD
  rcases eq_or_ne D 0 with h1 | h1
  · rw [h1, norm_zero]
    exact mul_nonneg tvDist_nonneg hδ0
  have hD0 : 0 < ‖D‖ := norm_pos_iff.2 h1
  have h2 := integral_sub_integral_le_tvDist (μ := P) (ν := Q)
    (f := fun y => ⟪(‖D‖ * δ)⁻¹ • D, g y⟫)
    (stronglyMeasurable_const.inner hg).aestronglyMeasurable (ae_of_all _ fun y => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_smul, norm_inv, norm_mul, norm_norm, Real.norm_of_nonneg hδ0]
      calc (‖D‖ * δ)⁻¹ * ‖D‖ * ‖g y‖ ≤ (‖D‖ * δ)⁻¹ * ‖D‖ * δ :=
            mul_le_mul_of_nonneg_left (hδ y) (by positivity)
        _ = 1 := by field_simp)
  rw [integral_inner (hi P), integral_inner (hi Q), ← inner_sub_right, ← hD,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at h2
  have h3 : (‖D‖ * δ)⁻¹ * ‖D‖ ^ 2 = ‖D‖ / δ := by field_simp
  rwa [h3, div_le_iff₀ h0] at h2

end Distances

 
theorem tendstoInMeasure_of_norm_le_const_mul {Ω F G : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup F] [NormedAddCommGroup G] {X : ℕ → Ω → F} {Y : ℕ → Ω → G}
    {C : ℝ} (hC : 0 < C) (hY : TendstoInMeasure μ Y atTop 0)
    (h : ∀ n ω, ‖X n ω‖ ≤ C * ‖Y n ω‖) : TendstoInMeasure μ X atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hY ⊢
  simp only [Pi.zero_apply, sub_zero] at hY ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY (ε / C) (by positivity))
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [div_le_iff₀ hC, mul_comm]
  exact hω.trans (h n ω)

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {B : ℝ}
  {P : Measure E} [IsProbabilityMeasure P]

theorem stronglyMeasurable_displacement_next (hΦ : StronglyMeasurable Φ) (n : ℕ) (x : Fin n → E) :
    StronglyMeasurable (R.displacement Φ n x) := by
  have h := (R.stronglyMeasurable_displacement hΦ n).comp_measurable
    (measurable_prodMk_left (x := x))
  exact h

omit [IsProbabilityMeasure P] in
 
theorem nextMean_displacement (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (n : ℕ)
    (x : Fin n → E) : nextMean P (R.displacement Φ) n x =
      ∫ y, R.displacement Φ n x y ∂P - ∫ y, R.displacement Φ n x y ∂(R.opinion n x) := by
  rw [R.integral_displacement_opinion hΦ hB, sub_zero, nextMean]



theorem norm_nextMean_displacement_le [CompleteSpace H] (hΦ : StronglyMeasurable Φ)
    (hB : ∀ x, ‖Φ x‖ ≤ B) (n : ℕ) (x : Fin n → E) {δ : ℝ}
    (hδ : ∀ y, ‖R.displacement Φ n x y‖ ≤ δ) :
    ‖nextMean P (R.displacement Φ) n x‖ ≤ tvDist P (R.opinion n x) * δ ∧
      tvDist P (R.opinion n x) * δ ≤ 2 * √2 * hellingerDist P (R.opinion n x) * δ := by
  have hδ0 : 0 ≤ δ := by
    obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure P
    exact (norm_nonneg _).trans (hδ y)
  refine ⟨?_, mul_le_mul_of_nonneg_right tvDist_le_hellingerDist hδ0⟩
  rw [R.nextMean_displacement hΦ hB]
  exact norm_integral_sub_le_tvDist (R.stronglyMeasurable_displacement_next hΦ n x) hδ

 
theorem nextVariance_displacement_le [CompleteSpace H] (hΦ : StronglyMeasurable Φ)
    (n : ℕ) (x : Fin n → E) {δ : ℝ} (hδ : ∀ y, ‖R.displacement Φ n x y‖ ≤ δ) :
    nextVariance P (R.displacement Φ) n x ≤ δ ^ 2 := by
  have hm := R.stronglyMeasurable_displacement_next hΦ n x
  have h1 := HilbertCoupling.featureVariance_eq (q := P)
    (MemLp.of_bound (p := 2) hm.aestronglyMeasurable δ (ae_of_all _ hδ))
  have h2 : nextVariance P (R.displacement Φ) n x =
      HilbertCoupling.featureVariance P (R.displacement Φ n x) := h1.symm
  have h3 : ∫ y, ‖R.displacement Φ n x y‖ ^ 2 ∂P ≤ δ ^ 2 :=
    (le_abs_self _).trans (abs_integral_le_of_abs_le fun y => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hδ y) 2)
  rw [h2, HilbertCoupling.featureVariance]
  linarith [sq_nonneg ‖∫ y, R.displacement Φ n x y ∂P‖]

variable [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] {δ : ∀ n, (Fin n → E) → ℝ}

omit [StandardBorelSpace E] [Nonempty E] in



theorem past_occupation_of_hellinger (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B)
    (hδ : ∀ n x y, ‖R.displacement Φ n x y‖ ≤ δ n x)
    (h1 : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, δ i (samplePrefix i ω) ^ 2) atTop 0)
    (h2 : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => (√n)⁻¹ * ∑ i ∈ range n,
        hellingerDist P (R.opinion i (samplePrefix i ω)) * δ i (samplePrefix i ω)) atTop 0) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
        ∑ i ∈ range n, nextVariance P (R.displacement Φ) i (samplePrefix i ω)) atTop 0 ∧
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => (√n)⁻¹ *
        ‖∑ i ∈ range n, nextMean P (R.displacement Φ) i (samplePrefix i ω)‖) atTop 0 := by
  have hδ0 (n : ℕ) (x : Fin n → E) : 0 ≤ δ n x := by
    obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure P
    exact (norm_nonneg _).trans (hδ n x y)
  constructor
  · refine tendstoInMeasure_of_norm_le_const_mul one_pos h1 fun n ω => ?_
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (by positivity)
      (sum_nonneg fun i _ => nextVariance_nonneg i _)), Real.norm_of_nonneg
        (mul_nonneg (by positivity) (sum_nonneg fun i _ => sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      R.nextVariance_displacement_le hΦ i _ (hδ i _)) (by positivity)
  · refine tendstoInMeasure_of_norm_le_const_mul (C := 2 * √2) (by positivity) h2 fun n ω => ?_
    have h3 : 0 ≤ ∑ i ∈ range n,
        hellingerDist P (R.opinion i (samplePrefix i ω)) * δ i (samplePrefix i ω) :=
      sum_nonneg fun i _ => mul_nonneg hellingerDist_nonneg (hδ0 i _)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg (by positivity) h3), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨h4, h5⟩ := R.norm_nextMean_displacement_le (P := P) hΦ hB i (samplePrefix i ω)
      (hδ i _)
    exact (h4.trans h5).trans_eq (mul_assoc _ _ _)

 
theorem tendstoInMeasure_centering_of_hellinger (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ x, ‖Φ x‖ ≤ B) (hδ : ∀ n x y, ‖R.displacement Φ n x y‖ ≤ δ n x)
    (h1 : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, δ i (samplePrefix i ω) ^ 2) atTop 0)
    (h2 : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => (√n)⁻¹ * ∑ i ∈ range n,
        hellingerDist P (R.opinion i (samplePrefix i ω)) * δ i (samplePrefix i ω)) atTop 0) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0 :=
  have h := R.past_occupation_of_hellinger hΦ hB hδ h1 h2
  R.tendstoInMeasure_centering ha hΦ hB h.1 h.2

end HarmonicRule

section LayerCake

private theorem intervalIntegrable_threshold (c k M : ℝ) :
    IntervalIntegrable (fun v : ℝ => if v < c then k else 0) volume 0 M := by
  have h : (fun v : ℝ => if v < c then k else 0) = Set.indicator (Set.Iio c) fun _ => k := by
    funext v
    simp [Set.indicator_apply]
  rw [h]
  exact ⟨(integrable_const k).indicator measurableSet_Iio,
    (integrable_const k).indicator measurableSet_Iio⟩

private theorem integral_threshold {c M : ℝ} (h0 : 0 ≤ c) (hM : c ≤ M) (k : ℝ) :
    ∫ v in (0 : ℝ)..M, (if v < c then k else 0) = c * k := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (intervalIntegrable_threshold c k c)
    ((intervalIntegrable_threshold c k c).symm.trans (intervalIntegrable_threshold c k M))
  have h2 : ∫ v in (0 : ℝ)..c, (if v < c then k else 0) = ∫ _ in (0 : ℝ)..c, k := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume c] with v hv hv'
    rw [Set.uIoc_of_le h0] at hv'
    rw [ite_eq_left (lt_of_le_of_ne hv'.2 hv)]
  have h3 : ∫ v in c..M, (if v < c then k else 0) = ∫ _ in c..M, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv => ?_)
    rw [Set.uIoc_of_le hM] at hv
    rw [ite_eq_right (not_lt.2 hv.1.le)]
  rw [← h1, h2, h3, intervalIntegral.integral_const, intervalIntegral.integral_zero, sub_zero,
    add_zero, smul_eq_mul]



theorem sum_mul_eq_layerCake {d δ : ℕ → ℝ} {M : ℝ} (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1)
    (hδ : ∀ i, 0 ≤ δ i ∧ δ i ≤ M) (n : ℕ) :
    ∑ i ∈ range n, d i * δ i = ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..M,
      ∑ i ∈ range n, if u < d i ∧ v < δ i then (1 : ℝ) else 0 := by
  have h1 (u : ℝ) (i : ℕ) : (fun v : ℝ => if u < d i ∧ v < δ i then (1 : ℝ) else 0) =
      fun v => if v < δ i then (if u < d i then 1 else 0) else 0 := by
    funext v
    by_cases h2 : u < d i <;> by_cases h3 : v < δ i <;> simp [h2, h3]
  have h2 (u : ℝ) : ∫ v in (0 : ℝ)..M,
      ∑ i ∈ range n, (if u < d i ∧ v < δ i then (1 : ℝ) else 0) =
        ∑ i ∈ range n, if u < d i then δ i else 0 := by
    rw [intervalIntegral.integral_finsetSum fun i _ => by
      rw [h1]
      exact intervalIntegrable_threshold _ _ _]
    refine sum_congr rfl fun i _ => ?_
    rw [h1, integral_threshold (hδ i).1 (hδ i).2, mul_ite, mul_one, mul_zero]
  simp only [h2]
  rw [intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_threshold _ _ _]
  exact sum_congr rfl fun i _ => (integral_threshold (hd i).1 (hd i).2 _).symm

 
theorem HarmonicRule.sum_hellinger_mul_eq_layerCake {E : Type u} [MeasurableSpace E] {a B : ℝ}
    (R : HarmonicRule E a) (P : Measure E) [IsProbabilityMeasure P] {δ : ∀ n, (Fin n → E) → ℝ}
    (hδ : ∀ n x, 0 ≤ δ n x ∧ δ n x ≤ 2 * B) (n : ℕ) (ω : ℕ → E) :
    ∑ i ∈ range n, hellingerDist P (R.opinion i (samplePrefix i ω)) * δ i (samplePrefix i ω) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..2 * B, ∑ i ∈ range n,
        if u < hellingerDist P (R.opinion i (samplePrefix i ω)) ∧ v < δ i (samplePrefix i ω)
          then (1 : ℝ) else 0 :=
  sum_mul_eq_layerCake (fun _ => ⟨hellingerDist_nonneg, hellingerDist_le_one⟩)
    (fun i => hδ i (samplePrefix i ω)) n

end LayerCake

end CovarianceLoss.GaussianInterval
