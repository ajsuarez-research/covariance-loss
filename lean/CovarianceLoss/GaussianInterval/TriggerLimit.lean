import CovarianceLoss.GaussianInterval.HarmonicLimit
import CovarianceLoss.GaussianInterval.TriggerRule
import CovarianceLoss.GaussianInterval.TriggerStep












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology

universe u

theorem sum_clockStep_zero_le {a : ℝ} (ha : 0 < a) (n K : ℕ) :
    ∑ k ∈ Finset.range K, clockStep a n ((n + k : ℕ) : ℝ) ≤ 1 := by
  have h1 (K : ℕ) : ∑ k ∈ Finset.range K, clockStep a n ((n + k : ℕ) : ℝ) =
      1 - (a + n) / (a + (n + K : ℕ)) := by
    induction K with
    | zero =>
      have h2 : (a + n : ℝ) ≠ 0 := by positivity
      rw [Finset.sum_range_zero, Nat.add_zero, div_self h2, sub_self]
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, ← clockStep_eq ha (Nat.cast_nonneg n)
        (by exact_mod_cast Nat.le_add_right n K)]
      have h2 : a + ((n + (K + 1) : ℕ) : ℝ) = a + ((n + K : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      rw [h2]
      ring
  rw [h1]
  have h4 : 0 ≤ (a + n) / (a + (n + K : ℕ)) := by positivity
  linarith

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {f : E → ℝ} {B : ℝ}

section Variance

variable (R : HarmonicRule E a) (ha : 0 < a) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {n : ℕ}
  (x : Fin n → E)

include ha hf hB

 
theorem integrable_abs_variance_sub (k : ℕ) (v : ℝ) :
    Integrable (fun p => |Var[f; R.opinion (n + k) (joinedHistory x k p)] - v|)
        (continuation (R.future n) x) ∧
      ∫ p, |Var[f; R.opinion (n + k) (joinedHistory x k p)] - v| ∂(continuation (R.future n) x) ≤
        |Var[f; R.opinion n x] - v| + 5 * B ^ 2 / √(a + n) := by
  have hs : 0 < a + n := by positivity
  set μ := continuation (R.future n) x with hμ
  have hP := (R.harmonicSteps n).harmonicPath hs.le hf hB x
  set X := pathMean (R.future n) f x with hX
  set Y := pathMean (R.future n) (fun y => f y ^ 2) x with hY
  rw [R.future_zero] at hP
  set c := ∫ y, f y ∂(R.opinion n x) with hc
  set w := ∫ y, f y ^ 2 ∂(R.opinion n x) with hw
  have hB0 : 0 ≤ B := hP.bound_nonneg
  have hvar (m : ℕ) (z : Fin m → E) : Var[f; R.opinion m z] =
      ∫ y, f y ^ 2 ∂(R.opinion m z) - (∫ y, f y ∂(R.opinion m z)) ^ 2 := by
    have := R.markov_opinion m
    exact variance_eq_sub (memLp_two_of_abs_le hf hB)
  have h1 (p : ℕ → E) : Var[f; R.opinion (n + k) (joinedHistory x k p)] = Y k p - X k p ^ 2 :=
    hvar _ _
  have hXi : Integrable (fun p => |X k p - c|) μ :=
    (((hP.memLp_mean k 1).integrable le_rfl).sub (integrable_const c)).abs
  have hYi : Integrable (fun p => |Y k p - w|) μ :=
    ((hP.integrable_square k).sub (integrable_const w)).abs
  have hle : ∀ᵐ p ∂μ, |Y k p - X k p ^ 2 - v| ≤
      |Y k p - w| + 2 * B * |X k p - c| + |w - c ^ 2 - v| := by
    filter_upwards [hP.mean_bound k] with p hp
    have h2 : Y k p - X k p ^ 2 - v =
        (Y k p - w) + (-(X k p + c)) * (X k p - c) + (w - c ^ 2 - v) := by ring
    have h3 : |-(X k p + c)| ≤ 2 * B := by
      rw [abs_neg]
      exact (abs_add_le _ _).trans (by linarith [hP.abs_center_le])
    rw [h2]
    refine (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans ?_) _)
    rw [abs_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)) _
  have hYXi : Integrable (fun p => |Y k p - w| + 2 * B * |X k p - c|) μ :=
    hYi.add (hXi.const_mul _)
  have hsum : Integrable (fun p => |Y k p - w| + 2 * B * |X k p - c| + |w - c ^ 2 - v|) μ :=
    hYXi.add (integrable_const _)
  have hint : Integrable (fun p => |Y k p - X k p ^ 2 - v|) μ := by
    refine hsum.mono' ?_ (hle.mono fun p hp => by rwa [Real.norm_eq_abs, abs_abs])
    exact ((((hP.integrable_square k).aestronglyMeasurable).sub
      ((hP.memLp_mean k 1).aestronglyMeasurable.pow 2)).sub aestronglyMeasurable_const).norm
  simp only [h1]
  refine ⟨hint, (integral_mono_ae hint hsum hle).trans ?_⟩
  rw [integral_add hYXi (integrable_const _),
    integral_add hYi (hXi.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul,
    hvar n x]
  have h2 := hP.integral_abs_square_sub_le hs k
  have h3 := mul_le_mul_of_nonneg_left (hP.integral_abs_mean_sub_le hs k)
    (by positivity : 0 ≤ 2 * B)
  have h4 : 5 * B ^ 2 / √(a + n) = B ^ 2 / √(a + n) + 2 * B * (2 * B / √(a + n)) := by ring
  rw [h4]
  linarith

end Variance

variable (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E}
  [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {k : ℕ}

 
noncomputable def triggerTest (A : Set E) [DecidablePred (· ∈ A)] (f : E → ℝ) (θ φ v c : ℝ)
    (r n m : ℕ) (x : Fin m → E) : ℝ :=
  clockWeight r (a * Q₀.real A + hitCount A x) (a + n) (a + m) *
    (Real.exp (-(θ ^ 2 / 2 * v * ((a + n) / (a + m)))) *
      Real.sin (θ * (√n * ((polyaRule Q₀ ha).predictiveMean f m x - c)) + φ))

include hA in
omit [Nonempty E] in
 
theorem abs_triggerTest_step_le (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hB0 : 0 ≤ B)
    (hη : 0 < a * Q₀.real A) (θ φ : ℝ) {v : ℝ} (hv : 0 ≤ v) (c : ℝ) (r : ℕ) {n m : ℕ}
    (hnm : n ≤ m) {z : Fin m → E} (hz : hitCount A z < k) :
    |∫ y, triggerTest Q₀ ha A f θ φ v c r n (m + 1) (Fin.snoc (α := fun _ => E) z y)
        ∂((polyaRule Q₀ ha).opinion m z) - triggerTest Q₀ ha A f θ φ v c r n m z| ≤
      (ascPochhammer ℝ r).eval (a * Q₀.real A + k) * (clockStep a n m *
        (θ ^ 2 / 2 * |Var[f; (polyaRule Q₀ ha).opinion m z] - v| + triggerError a θ v B r n)) := by
  have := (polyaRule Q₀ ha).markov_opinion m
  set Q := (polyaRule Q₀ ha).opinion m z with hQ
  set η := a * Q₀.real A with hηdef
  set e := η + hitCount A z with he
  have he0 : 0 < e := by positivity
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hN : 0 < a + n := by positivity
  have hT : 0 < a + m := by positivity
  set M := (polyaRule Q₀ ha).predictiveMean f m z with hM
  have hMi : ∫ t, f t ∂Q = M := rfl
  set u := θ * (√n * (M - c)) + φ with hu
  set s := θ * (√n / (a + m + 1)) with hs
  set W := clockWeight r e (a + n) (a + m) with hW
  set κ := (a + m) / (a + m + r) with hκ
  set E' := Real.exp (-(θ ^ 2 / 2 * v * ((a + n) / (a + m + 1)))) with hE'
  have h1 (y : E) : triggerTest Q₀ ha A f θ φ v c r n (m + 1) (Fin.snoc (α := fun _ => E) z y) =
      W * (E' * (κ * ((1 + if y ∈ A then r / e else 0) *
        Real.sin (u + s * (f y - ∫ t, f t ∂Q))))) := by
    have h2 : a + ((m + 1 : ℕ) : ℝ) = a + m + 1 := by
      push_cast
      ring
    have h3 : clockWeight r (η + hitCount A (Fin.snoc (α := fun _ => E) z y)) (a + n) (a + m + 1) =
        W * κ * (1 + if y ∈ A then r / e else 0) := by
      rw [hitCount_snoc]
      by_cases hy : y ∈ A
      · rw [ite_eq_left hy, ite_eq_left hy, Nat.cast_add, Nat.cast_one, ← add_assoc, ← he,
          clockWeight_add_one_left he0, clockWeight_add_one_right hT]
      · rw [ite_eq_right hy, ite_eq_right hy, Nat.add_zero, ← he, clockWeight_add_one_right hT,
          add_zero, mul_one]
    have h4 : θ * (√n * ((polyaRule Q₀ ha).predictiveMean f (m + 1)
        (Fin.snoc (α := fun _ => E) z y) - c)) + φ = u + s * (f y - ∫ t, f t ∂Q) := by
      rw [predictiveMean_snoc _ ha.le hf hB, polyaRule_smoothing, integral_dirac, hMi, ← hM, hu, hs]
      ring
    rw [triggerTest, h2, h3, h4]
    ring
  have h2 : triggerTest Q₀ ha A f θ φ v c r n m z =
      W * (Real.exp (-(θ ^ 2 / 2 * v * ((a + n) / (a + m)))) * Real.sin u) := rfl
  simp only [h1]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, h2, ← mul_sub, abs_mul,
    abs_of_nonneg (clockWeight_nonneg he0.le hN.le hT.le)]
  have h3 : (r / e) * Q.real A = r / (a + m) := by
    rw [hQ, polyaRule_real Q₀ ha hA z, ← hηdef, ← he]
    field_simp
  have h4 := abs_integral_weighted_sin_sub_le (Q := Q) hf hB hA (ρ := r / e) (by positivity) u s
  rw [h3] at h4
  have h5 := abs_trigger_step_le ha hn0 hnm' hB0 hv (variance_nonneg f Q)
    ((variance_le_expectation_sq hf.aestronglyMeasurable).trans (by
      have h6 := abs_integral_le_of_abs_le (q := Q) (g := fun y => f y ^ 2) (C := B ^ 2)
        fun y => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
      exact (le_abs_self _).trans h6)) (Real.abs_sin_le_one u) h4
  have h6 : W ≤ (ascPochhammer ℝ r).eval (η + k) :=
    (clockWeight_le he0.le hN (by linarith)).trans (rising_mono r he0.le (by
      rw [he]
      have h7 : (hitCount A z : ℝ) ≤ k := by exact_mod_cast hz.le
      linarith))
  exact mul_le_mul h6 h5 (abs_nonneg _) (rising_nonneg r (by positivity))

include hA in
omit [Nonempty E] in
theorem measurable_triggerTest (hf : Measurable f) (θ φ v c : ℝ) (r n m : ℕ) :
    Measurable (triggerTest Q₀ ha A f θ φ v c r n m) := by
  have h1 : Measurable fun x : Fin m → E => (hitCount A x : ℝ) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_hitCount hA m)
  have h2 := (polyaRule Q₀ ha).measurable_predictiveMean hf m
  have h3 : Measurable fun t : ℝ => (ascPochhammer ℝ r).eval t :=
    (Polynomial.continuous _).measurable
  unfold triggerTest clockWeight
  exact ((h3.comp (h1.const_add _)).mul_const _).mul (measurable_const.mul
    (Real.measurable_sin.comp ((((h2.sub_const c).const_mul _).const_mul θ).add_const φ)))

omit [Nonempty E] in
theorem abs_stopAt_triggerTest_le (θ φ : ℝ) {v : ℝ} (hv : 0 ≤ v) (c : ℝ)
    (r n m : ℕ) (x : Fin m → E) :
    |stopAt (visited A k) (triggerTest Q₀ ha A f θ φ v c r n) m x| ≤
      (ascPochhammer ℝ r).eval (a * Q₀.real A + k) *
        ((ascPochhammer ℝ r).eval (a + n) / (ascPochhammer ℝ r).eval a) := by
  refine stopAt_visited_induction (p := fun t : ℝ => |t| ≤ _) (fun m x hx => ?_) m x
  have hx' : (hitCount A x : ℝ) ≤ k := by exact_mod_cast hx
  have h1 : 0 ≤ a * Q₀.real A + hitCount A x := by positivity
  have h2 : (0 : ℝ) ≤ m := m.cast_nonneg
  have h3 : |Real.exp (-(θ ^ 2 / 2 * v * ((a + n) / (a + m)))) *
      Real.sin (θ * (√n * ((polyaRule Q₀ ha).predictiveMean f m x - c)) + φ)| ≤ 1 := by
    rw [abs_mul, Real.abs_exp]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2
      (neg_nonpos.2 (by positivity)))).trans (Real.abs_sin_le_one _)
  rw [triggerTest, abs_mul, abs_of_nonneg (clockWeight_nonneg h1 (by positivity) (by positivity))]
  refine (mul_le_of_le_one_right (clockWeight_nonneg h1 (by positivity) (by positivity))
    h3).trans ?_
  refine mul_le_mul (rising_mono r h1 (by linarith)) ?_
    (div_nonneg (rising_nonneg r (by positivity)) (rising_nonneg r (by positivity)))
    (rising_nonneg r (by positivity))
  exact div_le_div_of_nonneg_left (rising_nonneg r (by positivity)) (ascPochhammer_pos r a ha)
    (rising_mono r ha.le (by linarith))



noncomputable def triggerBound (a θ v B δ : ℝ) (r n : ℕ) : ℝ :=
  θ ^ 2 / 2 * (δ + 5 * B ^ 2 / √(a + n)) + triggerError a θ v B r n

 
theorem abs_integral_triggerTest_sub_le (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hη : 0 < a * Q₀.real A) (θ φ : ℝ) {v : ℝ} (hv : 0 ≤ v) (r : ℕ) {n : ℕ} {x : Fin n → E}
    (hx : hitCount A x < k) (K : ℕ) :
    |∫ p, stopAt (visited A k) (triggerTest Q₀ ha A f θ φ v
          ((triggerRule Q₀ ha hA k).predictiveMean f n x) r n) (n + K) (joinedHistory x K p)
        ∂(continuation ((triggerRule Q₀ ha hA k).future n) x) -
      (ascPochhammer ℝ r).eval (a * Q₀.real A + hitCount A x) *
        (Real.exp (-(θ ^ 2 / 2 * v)) * Real.sin φ)| ≤
      (ascPochhammer ℝ r).eval (a * Q₀.real A + k) *
        triggerBound a θ v B |Var[f; (triggerRule Q₀ ha hA k).opinion n x] - v| r n := by
  set T := triggerRule Q₀ ha hA k with hT
  set c := T.predictiveMean f n x with hc
  set μ := continuation (T.future n) x with hμ
  set C := (ascPochhammer ℝ r).eval (a * Q₀.real A + k) with hC
  set δ := |Var[f; T.opinion n x] - v| with hδ
  have := T.markov_opinion n
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_integral_le_of_abs_le (q := T.opinion n x) hB)
  have hN : 0 < a + n := by positivity
  have hC0 : 0 ≤ C := rising_nonneg r (by positivity)
  have herr : 0 ≤ triggerError a θ v B r n := triggerError_nonneg ha n.cast_nonneg hB0 θ v r
  have hΔ (j : ℕ) : 0 ≤ clockStep a n ((n + j : ℕ) : ℝ) :=
    clockStep_nonneg ha n.cast_nonneg (by exact_mod_cast Nat.le_add_right n j)
  have hvar (j : ℕ) := T.integrable_abs_variance_sub ha hf hB x j v
  set b : ∀ m, (Fin m → E) → ℝ := fun m z => C * (clockStep a n m *
    (θ ^ 2 / 2 * |Var[f; T.opinion m z] - v| + triggerError a θ v B r n)) with hb
  have hbi (j : ℕ) : Integrable (fun p => b (n + j) (joinedHistory x j p)) μ :=
    ((((hvar j).1.const_mul _).add (integrable_const _)).const_mul _).const_mul _
  have h1 := (polyaRule Q₀ ha).abs_integral_stopAt_sub_le (measurableSet_visited hA k) ha.le
    (Ψ := triggerTest Q₀ ha A f θ φ v c r n) (measurable_triggerTest Q₀ ha hA hf θ φ v c r n)
    (abs_stopAt_triggerTest_le Q₀ ha θ φ hv c r n) x (b := b) hbi
    (fun j p => by
      have := hΔ j
      positivity)
    (fun j z hz => by
      have h2 := notMem_stoppedBy_visited.1 hz
      rw [hb]
      simp only [hT, triggerRule_opinion_of_lt Q₀ ha hA h2]
      exact abs_triggerTest_step_le Q₀ ha hA hf hB hB0 hη θ φ hv c r (Nat.le_add_right n j) h2) K
  have h2 : stopAt (visited A k) (triggerTest Q₀ ha A f θ φ v c r n) n x =
      (ascPochhammer ℝ r).eval (a * Q₀.real A + hitCount A x) *
        (Real.exp (-(θ ^ 2 / 2 * v)) * Real.sin φ) := by
    have h3 : (polyaRule Q₀ ha).predictiveMean f n x = c := by
      rw [hc, hT, predictiveMean, predictiveMean, triggerRule_opinion_of_lt Q₀ ha hA hx]
    rw [stopAt_of_notMem (notMem_stoppedBy_visited.2 hx), triggerTest, clockWeight_self hN,
      div_self hN.ne', mul_one, h3, sub_self, mul_zero, mul_zero, zero_add]
  rw [h2] at h1
  refine h1.trans ?_
  have h3 (j : ℕ) : ∫ p, b (n + j) (joinedHistory x j p) ∂μ ≤
      C * (clockStep a n ((n + j : ℕ) : ℝ) * triggerBound a θ v B δ r n) := by
    rw [hb]
    simp only []
    rw [integral_const_mul, integral_const_mul, integral_add ((hvar j).1.const_mul _)
      (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hΔ j)) hC0
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hvar j).2 (by positivity)) _
  refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ?_ (sum_clockStep_zero_le ha n K)) hC0
  unfold triggerBound
  positivity

end HarmonicRule

end CovarianceLoss.GaussianInterval
