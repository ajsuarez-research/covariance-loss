import CovarianceLoss.GaussianInterval.LocalTilt
import CovarianceLoss.GaussianInterval.RowSumCLT








namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {g : E → ℝ}
  {B : ℝ}

private theorem inv_sqrt_le_one (n : ℕ) : (√(n : ℝ))⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hn))

 
private noncomputable def summand (g : E → ℝ) (h : ℕ → ℝ) (n : ℕ) (x : E) : ℝ :=
  (√n)⁻¹ * (g x - h n * (√n)⁻¹)

omit [IsProbabilityMeasure P] in
private theorem abs_summand_le (hg : IsBoundedScore P g B) {h : ℕ → ℝ} {M : ℝ}
    (hM : ∀ n, |h n| ≤ M) (n : ℕ) (x : E) : |summand g h n x| ≤ (B + M) * (√n)⁻¹ := by
  have hs0 : 0 ≤ (√(n : ℝ))⁻¹ := by positivity
  rw [summand, abs_mul, abs_of_nonneg hs0, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hs0
  refine (abs_sub _ _).trans (add_le_add (hg.bound x) ?_)
  rw [abs_mul, abs_of_nonneg hs0]
  exact (mul_le_of_le_one_right (abs_nonneg _) (inv_sqrt_le_one n)).trans (hM n)

private theorem measurable_summand (hg : Measurable g) (h : ℕ → ℝ) (n : ℕ) :
    Measurable (summand g h n) := (hg.sub_const _).const_mul _

 
private theorem tendsto_summand (hg : IsBoundedScore P g B) {h : ℕ → ℝ} {M : ℝ}
    (hM : ∀ n, |h n| ≤ M) {R : ℕ → Measure E} [∀ n, IsProbabilityMeasure (R n)]
    (hR : ∀ᶠ n in atTop, R n = localTilt P g n (h n)) :
    Tendsto (fun n => ((Measure.pi fun _ : Fin n => R n).map
      fun x => ∑ i, summand g h n (x i)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  have hB := hg.nonneg
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hsm := measurable_summand hg.measurable h
  have hinv : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hc0 : Tendsto (fun n => h n * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => M * (√(n : ℝ))⁻¹) (fun n => ?_)
      (by simpa using hinv.const_mul M)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ (√(n : ℝ))⁻¹ by positivity)]
    exact mul_le_mul_of_nonneg_right (hM n) (by positivity)
  have hLp : ∀ (n : ℕ) (p : ℝ≥0∞), MemLp (summand g h n) p (R n) := fun n p =>
    MemLp.of_bound (hsm n).aestronglyMeasurable ((B + M) * (√n)⁻¹)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_summand_le hg hM n x)
  have hsqi : ∀ n, Integrable (fun x => summand g h n x ^ 2) (R n) := fun n =>
    (hLp n 2).integrable_sq
  have hcube : ∀ n, Integrable (fun x => |summand g h n x| ^ 3) (R n) := fun n => by
    have h1 := MemLp.integrable_norm_pow (p := 3) (hLp n 3) (by norm_num)
    simpa only [Real.norm_eq_abs] using h1
  have hgood : ∀ᶠ n : ℕ in atTop, |h n * (√(n : ℝ))⁻¹| * B ≤ 1 := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (M ^ 2 * B ^ 2)]
      with n hn
    refine local_scale_le (le_trans ?_ hn)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)
    rw [← sq_abs (h n)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM n) 2
  set K : ℝ := (B + M) + (B + M) ^ 2 with hK
  have hBM : 0 ≤ B + M := by linarith
  refine tendsto_rowSum_gaussianReal (ι := fun n => Fin n) (Q := fun n _ => R n)
    (Z := fun n _ => summand g h n) (c := fun n => K * (√(n : ℝ))⁻¹) (v := 1)
    (fun n _ => hsm n) (fun n _ => hLp n 3) (by simpa using hinv.const_mul K) ?_ ?_ ?_ ?_
  · filter_upwards [hR, hgood] with n hRn hn _
    have hp := hg.isProbabilityMeasure_scoreTilt hn
    have hi : Integrable g (scoreTilt P g (h n * (√n)⁻¹)) :=
      Integrable.of_bound hg.measurable.aestronglyMeasurable B
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hg.bound x)
    simp only [hRn, summand, localTilt]
    rw [integral_const_mul, integral_sub hi (integrable_const _), hg.integral_score hn]
    simp
  · refine Eventually.of_forall fun n _ => ?_
    have hle : ∀ x, summand g h n x ^ 2 ≤ K * (√(n : ℝ))⁻¹ := fun x => by
      have h1 := abs_summand_le hg hM n x
      have h2 : (√(n : ℝ))⁻¹ ^ 2 ≤ (√(n : ℝ))⁻¹ := by
        have h0 : 0 ≤ (√(n : ℝ))⁻¹ := by positivity
        nlinarith [inv_sqrt_le_one n]
      calc summand g h n x ^ 2 = |summand g h n x| ^ 2 := (sq_abs _).symm
        _ ≤ ((B + M) * (√n)⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (B + M) ^ 2 * (√(n : ℝ))⁻¹ ^ 2 := by ring
        _ ≤ (B + M) ^ 2 * (√(n : ℝ))⁻¹ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ ≤ K * (√(n : ℝ))⁻¹ := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (by positivity)
    calc ∫ x, summand g h n x ^ 2 ∂(R n) ≤ ∫ _x, K * (√(n : ℝ))⁻¹ ∂(R n) :=
          integral_mono (hsqi n) (integrable_const _) hle
      _ = K * (√(n : ℝ))⁻¹ := by simp
  · refine Eventually.of_forall fun n _ => ?_
    rw [← integral_const_mul]
    refine integral_mono (hcube n) ((hsqi n).const_mul _) fun x => ?_
    change |summand g h n x| ^ 3 ≤ K * (√(n : ℝ))⁻¹ * summand g h n x ^ 2
    calc |summand g h n x| ^ 3 = |summand g h n x| * summand g h n x ^ 2 := by
          rw [← sq_abs (summand g h n x)]
          ring
      _ ≤ (B + M) * (√n)⁻¹ * summand g h n x ^ 2 :=
          mul_le_mul_of_nonneg_right (abs_summand_le hg hM n x) (sq_nonneg _)
      _ ≤ K * (√(n : ℝ))⁻¹ * summand g h n x ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right (by rw [hK]; nlinarith [sq_nonneg (B + M)])
            (by positivity)
  · have hlim : Tendsto (fun n : ℕ => 1 + h n * (√(n : ℝ))⁻¹ * (∫ x, g x ^ 3 ∂P) -
        (h n * (√(n : ℝ))⁻¹) ^ 2) atTop (𝓝 (((1 : NNReal) : ℝ))) := by
      have h1 := ((hc0.mul_const (∫ x, g x ^ 3 ∂P)).const_add 1).sub (hc0.pow 2)
      simpa using h1
    refine hlim.congr' ?_
    filter_upwards [hR, hgood, eventually_gt_atTop 0] with n hRn hn hpos
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
    simp only [hRn, summand, localTilt, mul_pow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const_mul,
      hg.integral_sq_sub hn, inv_pow, Real.sq_sqrt hn0.le, ← mul_assoc, mul_inv_cancel₀ hn0.ne',
      one_mul, mul_pow, inv_pow, Real.sq_sqrt hn0.le]

omit [MeasurableSpace E] in
private theorem sum_summand {n : ℕ} (hpos : 0 < n) (h : ℕ → ℝ) (x : Fin n → E) :
    ∑ i, summand g h n (x i) = scoreSum g n x - h n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
  have hs : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn0.le]
  simp only [summand]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, scoreSum]
  calc (√(n : ℝ))⁻¹ * (∑ i, g (x i) - n * (h n * (√(n : ℝ))⁻¹)) =
        (√(n : ℝ))⁻¹ * ∑ i, g (x i) - h n * (n * ((√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹)) := by ring
    _ = (√(n : ℝ))⁻¹ * ∑ i, g (x i) - h n := by rw [hs, mul_inv_cancel₀ hn0.ne', mul_one]

 
theorem IsBoundedScore.tendsto_scoreSum (hg : IsBoundedScore P g B) :
    Tendsto (fun n => ((Measure.pi fun _ : Fin n => P).map (scoreSum g n)).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  have hR : ∀ᶠ n : ℕ in atTop, P = localTilt P g n ((fun _ : ℕ => (0 : ℝ)) n) :=
    Eventually.of_forall fun n => by simp [localTilt, scoreTilt]
  have hlim := tendsto_summand hg (h := fun _ => 0) (M := 0) (fun _ => by simp)
    (R := fun _ => P) hR
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hpos
  congr 2
  funext x
  rw [sum_summand hpos]
  simp




theorem IsBoundedScore.tendsto_measure_scoreSum (hg : IsBoundedScore P g B) {h : ℕ → ℝ} {M : ℝ}
    (hM : ∀ n, |h n| ≤ M) {S : Set ℝ} (hS : MeasurableSet S)
    (hfr : gaussianReal 0 1 (frontier S) = 0) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt P g n (h n))
      {x | scoreSum g n x - h n ∈ S}) atTop (𝓝 (gaussianReal 0 1 S)) := by
  classical
  have hlarge : ∀ᶠ n : ℕ in atTop, h n ^ 2 * B ^ 2 ≤ n := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (M ^ 2 * B ^ 2)]
      with n hn
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)) hn
    rw [← sq_abs (h n)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM n) 2
  set R : ℕ → Measure E := fun n => if h n ^ 2 * B ^ 2 ≤ n then localTilt P g n (h n) else P
    with hR
  have hRp : ∀ n, IsProbabilityMeasure (R n) := fun n => by
    by_cases hn : h n ^ 2 * B ^ 2 ≤ n
    · simp only [hR, hn, ite_true]
      exact hg.isProbabilityMeasure_localTilt hn
    · simp only [hR, hn, ite_false]
      infer_instance
  have hRe : ∀ᶠ n in atTop, R n = localTilt P g n (h n) := by
    filter_upwards [hlarge] with n hn
    simp only [hR, hn, ite_true]
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (tendsto_summand hg hM hRe) (E := S) hfr
  refine hlim.congr' ?_
  filter_upwards [hRe, eventually_gt_atTop 0] with n hRn hpos
  have hm : Measurable fun x : Fin n → E => ∑ i, summand g h n (x i) :=
    Finset.measurable_fun_sum _ fun i _ =>
      (measurable_summand hg.measurable h n).comp (measurable_pi_apply i)
  rw [Measure.coe_toProbabilityMeasure, Measure.map_apply hm hS, hRn]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [sum_summand hpos]

end CovarianceLoss.GaussianInterval
