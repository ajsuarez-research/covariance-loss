import CovarianceLoss.GaussianInterval.BlockMaximal
import CovarianceLoss.GaussianInterval.MartingaleCLT













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal

 
theorem norm_cexp_sub_exp_half_le (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.exp ((1 * x : ℝ) * Complex.I) - (Real.exp (-(1 ^ 2 / 2 * u)) : ℂ) -
        (((1 * x : ℝ) : ℂ) * Complex.I - ((1 ^ 2 / 2 * (x ^ 2 - u) : ℝ) : ℂ))‖ ≤
      4 * |x| ^ 3 + u ^ 2 / 4 := by
  have he : Complex.exp ((1 * x : ℝ) * Complex.I) - (Real.exp (-(1 ^ 2 / 2 * u)) : ℂ) -
        (((1 * x : ℝ) : ℂ) * Complex.I - ((1 ^ 2 / 2 * (x ^ 2 - u) : ℝ) : ℂ)) =
      (Complex.exp ((1 * x : ℝ) * Complex.I) - 1 - (1 * x : ℝ) * Complex.I +
        ((1 * x : ℝ) : ℂ) ^ 2 / 2) -
        ((Real.exp (-(1 ^ 2 / 2 * u)) - (1 - 1 ^ 2 / 2 * u) : ℝ) : ℂ) := by
    push_cast
    ring
  have h1 : 4 * |1 * x| ^ 3 = 4 * |x| ^ 3 := by rw [one_mul]
  have h2 : |Real.exp (-(1 ^ 2 / 2 * u)) - (1 - 1 ^ 2 / 2 * u)| ≤ u ^ 2 / 4 :=
    (abs_exp_neg_sub_linear_le (by positivity)).trans (le_of_eq (by ring))
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_cexp_sub_quadratic_le _).trans h1.le) ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact h2

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}



structure DifferenceRow (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (L : ℝ) (D v : ℕ → Ω → ℝ) :
    Prop where
  adapted : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k)
  adapted_variance : ∀ k, StronglyMeasurable[ℱ k] (v k)
  bound : ∀ k, ∀ᵐ ω ∂μ, |D k ω| ≤ L
  centred : ∀ k, μ[D k | ℱ k] =ᵐ[μ] 0
  variance : ∀ k, μ[fun ω => D k ω ^ 2 | ℱ k] =ᵐ[μ] v k

namespace DifferenceRow

variable {ℱ : Filtration ℕ m₀} {L : ℝ} {D v : ℕ → Ω → ℝ}

theorem measurable (h : DifferenceRow μ ℱ L D v) (k : ℕ) : Measurable (D k) :=
  ((h.adapted k).mono (ℱ.le _)).measurable

theorem measurable_variance (h : DifferenceRow μ ℱ L D v) (k : ℕ) : Measurable (v k) :=
  ((h.adapted_variance k).mono (ℱ.le _)).measurable

theorem variance_nonneg (h : DifferenceRow μ ℱ L D v) : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ v k ω := by
  refine ae_all_iff.2 fun k => ?_
  have h1 := condExp_nonneg (μ := μ) (m := ℱ k) (f := fun ω => D k ω ^ 2)
    (Eventually.of_forall fun _ => sq_nonneg _)
  filter_upwards [h1, h.variance k] with ω h2 h3
  rwa [← h3]

theorem stronglyMeasurable_sum (h : DifferenceRow μ ℱ L D v) (K : ℕ) :
    StronglyMeasurable[ℱ K] fun ω => ∑ j ∈ range K, D j ω :=
  Finset.stronglyMeasurable_fun_sum _ fun j hj =>
    (h.adapted j).mono (ℱ.mono (Nat.succ_le_of_lt (mem_range.1 hj)))

theorem stronglyMeasurable_sum_variance (h : DifferenceRow μ ℱ L D v) (K : ℕ) :
    StronglyMeasurable[ℱ K] fun ω => ∑ j ∈ range (K + 1), v j ω :=
  Finset.stronglyMeasurable_fun_sum _ fun j hj =>
    (h.adapted_variance j).mono (ℱ.mono (Nat.lt_succ_iff.1 (mem_range.1 hj)))

 
theorem boundedMartingale (h : DifferenceRow μ ℱ L D v) :
    BoundedMartingale μ ℱ (fun k ω => ∑ j ∈ range k, D j ω) fun _ => L where
  start := ae_of_all _ fun ω => by simp
  adapted := h.stronglyMeasurable_sum
  bound k := (h.bound k).mono fun ω hω => by
    rwa [sum_range_succ, add_sub_cancel_left, Real.norm_eq_abs]
  centred k := by
    have h1 : (fun ω => ∑ j ∈ range (k + 1), D j ω - ∑ j ∈ range k, D j ω) = D k :=
      funext fun ω => by rw [sum_range_succ, add_sub_cancel_left]
    rw [h1]
    exact h.centred k

variable [IsProbabilityMeasure μ]

theorem memLp (h : DifferenceRow μ ℱ L D v) (k : ℕ) (p : ℝ≥0∞) : MemLp (D k) p μ :=
  MemLp.of_bound (h.measurable k).aestronglyMeasurable L (h.bound k)

theorem integrable_pow (h : DifferenceRow μ ℱ L D v) (k p : ℕ) :
    Integrable (fun ω => D k ω ^ p) μ := by
  refine Integrable.of_bound ((h.measurable k).pow_const p).aestronglyMeasurable (L ^ p) ?_
  filter_upwards [h.bound k] with ω hω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hω p

theorem integrable_abs_pow (h : DifferenceRow μ ℱ L D v) (k p : ℕ) :
    Integrable (fun ω => |D k ω| ^ p) μ := by
  refine (h.integrable_pow k p).abs.congr (ae_of_all _ fun ω => ?_)
  exact abs_pow _ _

theorem variance_le (h : DifferenceRow μ ℱ L D v) : ∀ᵐ ω ∂μ, ∀ k, v k ω ≤ L ^ 2 := by
  refine ae_all_iff.2 fun k => ?_
  have h1 := condExp_mono (μ := μ) (m := ℱ k) (h.integrable_pow k 2)
    (integrable_const (L ^ 2)) (by
      filter_upwards [h.bound k] with ω hω
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  rw [condExp_const (ℱ.le k)] at h1
  filter_upwards [h1, h.variance k] with ω h2 h3
  rwa [← h3]

omit [IsProbabilityMeasure μ] in
theorem integrable_variance (h : DifferenceRow μ ℱ L D v) (k : ℕ) : Integrable (v k) μ :=
  integrable_condExp.congr (h.variance k)



theorem integral_mul_sq (h : DifferenceRow μ ℱ L D v) (k : ℕ) {G : Ω → ℝ}
    (hG : StronglyMeasurable[ℱ k] G) {C : ℝ} (hC : ∀ᵐ ω ∂μ, |G ω| ≤ C) :
    Integrable (fun ω => G ω * D k ω ^ 2) μ ∧
      ∫ ω, G ω * D k ω ^ 2 ∂μ = ∫ ω, G ω * v k ω ∂μ := by
  have h1 : Integrable (fun ω => G ω * D k ω ^ 2) μ :=
    (h.integrable_pow k 2).bdd_mul (hG.mono (ℱ.le k)).aestronglyMeasurable hC
  refine ⟨h1, ?_⟩
  have h2 : μ[fun ω => G ω * D k ω ^ 2 | ℱ k] =ᵐ[μ] G * μ[fun ω => D k ω ^ 2 | ℱ k] :=
    condExp_mul_of_stronglyMeasurable_left hG h1 (h.integrable_pow k 2)
  rw [← integral_condExp (ℱ.le k)]
  refine integral_congr_ae ?_
  filter_upwards [h2, h.variance k] with ω h3 h4
  rw [h3, Pi.mul_apply, h4]

 
theorem integral_mul_eq_zero (h : DifferenceRow μ ℱ L D v) (k : ℕ) {G : Ω → ℝ}
    (hG : StronglyMeasurable[ℱ k] G) {C : ℝ} (hC : ∀ᵐ ω ∂μ, |G ω| ≤ C) :
    Integrable (fun ω => G ω * D k ω) μ ∧ ∫ ω, G ω * D k ω ∂μ = 0 := by
  have h0 : Integrable (D k) μ := (h.memLp k 1).integrable le_rfl
  have h1 : Integrable (fun ω => G ω * D k ω) μ :=
    h0.bdd_mul (hG.mono (ℱ.le k)).aestronglyMeasurable hC
  refine ⟨h1, ?_⟩
  have h2 : μ[fun ω => G ω * D k ω | ℱ k] =ᵐ[μ] G * μ[D k | ℱ k] :=
    condExp_mul_of_stronglyMeasurable_left hG h1 h0
  rw [← integral_condExp (ℱ.le k)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h2, h.centred k] with ω h3 h4
  rw [h3, Pi.mul_apply, h4, Pi.zero_apply, mul_zero]

 
theorem integral_variance_sq_le (h : DifferenceRow μ ℱ L D v) (k : ℕ) :
    Integrable (fun ω => v k ω ^ 2) μ ∧ ∫ ω, v k ω ^ 2 ∂μ ≤ ∫ ω, D k ω ^ 4 ∂μ := by
  have hb : ∀ᵐ ω ∂μ, |v k ω| ≤ L ^ 2 := by
    filter_upwards [h.variance_nonneg, h.variance_le] with ω h1 h2
    rw [abs_of_nonneg (h1 k)]
    exact h2 k
  have hi : Integrable (fun ω => v k ω ^ 2) μ := by
    refine Integrable.of_bound ((h.measurable_variance k).pow_const 2).aestronglyMeasurable
      ((L ^ 2) ^ 2) ?_
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  obtain ⟨h1, h2⟩ := h.integral_mul_sq k (h.adapted_variance k) hb
  have h3 : ∫ ω, v k ω ^ 2 ∂μ = ∫ ω, v k ω * D k ω ^ 2 ∂μ := by
    rw [h2]
    exact integral_congr_ae (ae_of_all _ fun ω => sq _)
  have h4 : ∫ ω, v k ω * D k ω ^ 2 ∂μ ≤ ∫ ω, (1 / 2 * v k ω ^ 2 + 1 / 2 * D k ω ^ 4) ∂μ :=
    integral_mono_ae h1 ((hi.const_mul _).add ((h.integrable_pow k 4).const_mul _))
      (ae_of_all _ fun ω => by nlinarith [sq_nonneg (v k ω - D k ω ^ 2)])
  rw [integral_add (hi.const_mul _) ((h.integrable_pow k 4).const_mul _), integral_const_mul,
    integral_const_mul] at h4
  exact ⟨hi, by linarith⟩

 
theorem weight (h : DifferenceRow μ ℱ L D v) {w : ℕ → Ω → ℝ}
    (hw : ∀ k, StronglyMeasurable[ℱ k] (w k)) {Λ : ℝ} (hΛ : ∀ k ω, |w k ω| ≤ Λ) :
    DifferenceRow μ ℱ (Λ * L) (fun k ω => w k ω * D k ω) fun k ω => w k ω ^ 2 * v k ω where
  adapted k := ((hw k).mono (ℱ.mono k.le_succ)).mul (h.adapted k)
  adapted_variance k := ((hw k).pow 2).mul (h.adapted_variance k)
  bound k := (h.bound k).mono fun ω hω => by
    rw [abs_mul]
    exact mul_le_mul (hΛ k ω) hω (abs_nonneg _) ((abs_nonneg _).trans (hΛ k ω))
  centred k := by
    have h0 : Integrable (D k) μ := (h.memLp k 1).integrable le_rfl
    have h1 := (h.integral_mul_eq_zero k (hw k) (ae_of_all _ (hΛ k))).1
    have h2 : μ[fun ω => w k ω * D k ω | ℱ k] =ᵐ[μ] w k * μ[D k | ℱ k] :=
      condExp_mul_of_stronglyMeasurable_left (hw k) h1 h0
    filter_upwards [h2, h.centred k] with ω h3 h4
    rw [h3, Pi.mul_apply, h4, Pi.zero_apply, mul_zero]
  variance k := by
    have hC : ∀ᵐ ω ∂μ, |w k ω ^ 2| ≤ Λ ^ 2 := ae_of_all _ fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΛ k ω) 2
    have h1 := (h.integral_mul_sq k ((hw k).pow 2) hC).1
    have h2 : μ[fun ω => w k ω ^ 2 * D k ω ^ 2 | ℱ k] =ᵐ[μ]
        (fun ω => w k ω ^ 2) * μ[fun ω => D k ω ^ 2 | ℱ k] :=
      condExp_mul_of_stronglyMeasurable_left ((hw k).pow 2) h1 (h.integrable_pow k 2)
    simp only [mul_pow]
    filter_upwards [h2, h.variance k] with ω h3 h4
    rw [h3, Pi.mul_apply, h4]

omit [IsProbabilityMeasure μ] in
 
theorem sum_variance_mono (h : DifferenceRow μ ℱ L D v) {K : ℕ} {V : ℝ}
    (hV : ∀ᵐ ω ∂μ, ∑ j ∈ range K, v j ω ≤ V) :
    ∀ᵐ ω ∂μ, ∀ k ≤ K, ∑ j ∈ range k, v j ω ≤ V := by
  filter_upwards [h.variance_nonneg, hV] with ω h1 h2 k hk
  exact (sum_le_sum_of_subset_of_nonneg (range_mono hk) fun j _ _ => h1 j).trans h2

section Exponential

variable {K : ℕ} {V : ℝ}

omit [IsProbabilityMeasure μ] in
theorem ae_norm_compensatedExp_le (h : DifferenceRow μ ℱ L D v)
    (hV : ∀ᵐ ω ∂μ, ∑ j ∈ range K, v j ω ≤ V) (i : ℕ) {k : ℕ} (hk : k ≤ K) :
    ∀ᵐ ω ∂μ, ‖compensatedExp 1 (∑ j ∈ range i, D j ω) (∑ j ∈ range k, v j ω)‖ ≤
      Real.exp (V / 2) := by
  filter_upwards [h.sum_variance_mono hV] with ω h1
  rw [norm_compensatedExp]
  exact Real.exp_le_exp.2 (by linarith [h1 k hk])

theorem integrable_compensatedExp (h : DifferenceRow μ ℱ L D v)
    (hV : ∀ᵐ ω ∂μ, ∑ j ∈ range K, v j ω ≤ V) {k : ℕ} (hk : k ≤ K) :
    Integrable (fun ω => compensatedExp 1 (∑ j ∈ range k, D j ω) (∑ j ∈ range k, v j ω)) μ :=
  Integrable.of_bound (stronglyMeasurable_compensatedExp
    (Finset.stronglyMeasurable_fun_sum _ fun j _ => (h.measurable j).stronglyMeasurable)
    (Finset.stronglyMeasurable_fun_sum _ fun j _ => (h.measurable_variance j).stronglyMeasurable)
      1).aestronglyMeasurable _ (h.ae_norm_compensatedExp_le hV k hk)

 
theorem norm_integral_step_le (h : DifferenceRow μ ℱ L D v)
    (hV : ∀ᵐ ω ∂μ, ∑ j ∈ range K, v j ω ≤ V) {k : ℕ} (hk : k < K) :
    ‖∫ ω, compensatedExp 1 (∑ j ∈ range (k + 1), D j ω) (∑ j ∈ range (k + 1), v j ω) ∂μ -
        ∫ ω, compensatedExp 1 (∑ j ∈ range k, D j ω) (∑ j ∈ range k, v j ω) ∂μ‖ ≤
      Real.exp (V / 2) * (4 * ∫ ω, |D k ω| ^ 3 ∂μ + (∫ ω, v k ω ^ 2 ∂μ) / 4) := by
  set G : Ω → ℂ := fun ω => compensatedExp 1 (∑ j ∈ range k, D j ω) (∑ j ∈ range (k + 1), v j ω)
    with hGdef
  have hG : StronglyMeasurable[ℱ k] G :=
    stronglyMeasurable_compensatedExp (h.stronglyMeasurable_sum k)
      (h.stronglyMeasurable_sum_variance k) 1
  have hC : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ Real.exp (V / 2) := h.ae_norm_compensatedExp_le hV k hk
  have h1 := (h.memLp k 1).integrable le_rfl
  have h2 := h.integrable_pow k 2
  have h3 := h.integrable_variance k
  have h4 : μ[fun ω => D k ω ^ 2 - v k ω | ℱ k] =ᵐ[μ] 0 := by
    have h5 := condExp_of_stronglyMeasurable (ℱ.le k) (h.adapted_variance k) h3
    filter_upwards [condExp_sub h2 h3 (ℱ k), h.variance k] with ω h6 h7
    refine h6.trans ?_
    rw [Pi.sub_apply, h7, h5, sub_self, Pi.zero_apply]
  have hc (c : ℂ) : ∀ᵐ ω ∂μ, ‖c * G ω‖ ≤ ‖c‖ * Real.exp (V / 2) := by
    filter_upwards [hC] with ω hω
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hω (norm_nonneg _)
  obtain ⟨hi1, hz1⟩ := integral_smul_eq_zero_of_condExp (ℱ.le k)
    (hG.const_mul (((1 : ℝ) : ℂ) * Complex.I)) (hc _) h1 (h.centred k)
  obtain ⟨hi2, hz2⟩ := integral_smul_eq_zero_of_condExp (ℱ.le k)
    (hG.const_mul ((1 ^ 2 / 2 : ℝ) : ℂ)) (hc _) (h2.sub h3) h4
  have hY := h.integrable_compensatedExp hV hk
  have hY' := h.integrable_compensatedExp hV hk.le
  have he : ∫ ω, compensatedExp 1 (∑ j ∈ range (k + 1), D j ω) (∑ j ∈ range (k + 1), v j ω) ∂μ -
        ∫ ω, compensatedExp 1 (∑ j ∈ range k, D j ω) (∑ j ∈ range k, v j ω) ∂μ =
      ∫ ω, G ω * (Complex.exp ((1 * D k ω : ℝ) * Complex.I) -
          (Real.exp (-(1 ^ 2 / 2 * v k ω)) : ℂ) -
          (((1 * D k ω : ℝ) : ℂ) * Complex.I -
            ((1 ^ 2 / 2 * (D k ω ^ 2 - v k ω) : ℝ) : ℂ))) ∂μ := by
    have hs := integral_sub (hY.sub hY') (hi1.sub hi2)
    rw [integral_sub' hY hY', integral_sub' hi1 hi2, hz1, hz2, sub_zero, sub_zero] at hs
    rw [← hs]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have h9 : compensatedExp 1 (∑ j ∈ range (k + 1), D j ω) (∑ j ∈ range (k + 1), v j ω) =
        G ω * Complex.exp ((1 * D k ω : ℝ) * Complex.I) := by
      rw [hGdef, ← compensatedExp_add_left, sum_range_succ (fun j => D j ω)]
    have h10 : compensatedExp 1 (∑ j ∈ range k, D j ω) (∑ j ∈ range k, v j ω) =
        G ω * (Real.exp (-(1 ^ 2 / 2 * v k ω)) : ℂ) := by
      rw [compensatedExp_add_right 1 _ _ (v k ω), ← sum_range_succ (fun j => v j ω)]
    simp only [Pi.sub_apply, h9, h10, Complex.real_smul]
    push_cast
    ring
  have hi3 := h.integrable_abs_pow k 3
  have hi4 := (h.integral_variance_sq_le k).1
  have hr : Integrable (fun ω => Real.exp (V / 2) * (4 * |D k ω| ^ 3 + v k ω ^ 2 / 4)) μ :=
    ((hi3.const_mul _).add (hi4.div_const _)).const_mul _
  rw [he]
  refine (norm_integral_le_of_norm_le hr ?_).trans (le_of_eq ?_)
  · filter_upwards [hC, h.variance_nonneg] with ω h4 h6
    rw [norm_mul]
    exact mul_le_mul h4 (norm_cexp_sub_exp_half_le _ (h6 k)) (norm_nonneg _) (Real.exp_pos _).le
  · rw [integral_const_mul, integral_add (hi3.const_mul _) (hi4.div_const _), integral_const_mul,
      integral_div]

 
theorem norm_integral_compensatedExp_sub_one_le (h : DifferenceRow μ ℱ L D v)
    (hV : ∀ᵐ ω ∂μ, ∑ j ∈ range K, v j ω ≤ V) {k : ℕ} (hk : k ≤ K) :
    ‖∫ ω, compensatedExp 1 (∑ j ∈ range k, D j ω) (∑ j ∈ range k, v j ω) ∂μ - 1‖ ≤
      Real.exp (V / 2) *
        ∑ j ∈ range k, (4 * ∫ ω, |D j ω| ^ 3 ∂μ + (∫ ω, v j ω ^ 2 ∂μ) / 4) := by
  induction k with
  | zero => simp [compensatedExp]
  | succ k ih =>
    rw [sum_range_succ, mul_add, ← sub_add_sub_cancel _
      (∫ ω, compensatedExp 1 (∑ j ∈ range k, D j ω) (∑ j ∈ range k, v j ω) ∂μ) 1, add_comm]
    exact (norm_add_le _ _).trans
      (add_le_add (ih (Nat.le_of_succ_le hk)) (h.norm_integral_step_le hV hk))

end Exponential

section FourthMoment

variable {K : ℕ} {V : ℝ}

omit [IsProbabilityMeasure μ] in
theorem ae_abs_sum_le (h : DifferenceRow μ ℱ L D v) :
    ∀ᵐ ω ∂μ, ∀ k, |∑ j ∈ range k, D j ω| ≤ k * L := by
  filter_upwards [ae_all_iff.2 h.bound] with ω hω k
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hω j).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

theorem integrable_sum_pow (h : DifferenceRow μ ℱ L D v) (k p : ℕ) :
    Integrable (fun ω => (∑ j ∈ range k, D j ω) ^ p) μ := by
  refine Integrable.of_bound ((Finset.measurable_fun_sum _ fun j _ =>
    h.measurable j).pow_const p).aestronglyMeasurable ((k * L) ^ p) ?_
  filter_upwards [h.ae_abs_sum_le] with ω hω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hω k) p

omit [IsProbabilityMeasure μ] in
 
theorem integrable_sq_mul_variance (h : DifferenceRow μ ℱ L D v) (k i : ℕ) :
    Integrable (fun ω => (∑ j ∈ range k, D j ω) ^ 2 * v i ω) μ := by
  refine (h.integrable_variance i).bdd_mul (c := (k * L) ^ 2) ((Finset.measurable_fun_sum _
    fun j _ => h.measurable j).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [h.ae_abs_sum_le] with ω hω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hω k) 2

 
theorem integral_sq_succ (h : DifferenceRow μ ℱ L D v) (k : ℕ) {G : Ω → ℝ}
    (hG : StronglyMeasurable[ℱ k] G) {C : ℝ} (hC : ∀ᵐ ω ∂μ, |G ω| ≤ C) :
    ∫ ω, G ω * (∑ j ∈ range (k + 1), D j ω) ^ 2 ∂μ =
      ∫ ω, G ω * (∑ j ∈ range k, D j ω) ^ 2 ∂μ + ∫ ω, G ω * v k ω ∂μ := by
  have h1 := h.integral_mul_sq k hG hC
  have hb : ∀ᵐ ω ∂μ, |2 * (G ω * ∑ j ∈ range k, D j ω)| ≤ 2 * (C * (k * L)) := by
    filter_upwards [h.ae_abs_sum_le, hC] with ω h2 h3
    rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h3 (h2 k) (abs_nonneg _)
      ((abs_nonneg _).trans h3)) two_pos.le
  have h2 : Integrable (fun ω => 2 * (G ω * ∑ j ∈ range k, D j ω) * D k ω) μ ∧
      ∫ ω, 2 * (G ω * ∑ j ∈ range k, D j ω) * D k ω ∂μ = 0 :=
    h.integral_mul_eq_zero k ((hG.mul (h.stronglyMeasurable_sum k)).const_mul 2) hb
  have h3 : Integrable (fun ω => G ω * (∑ j ∈ range k, D j ω) ^ 2) μ :=
    (h.integrable_sum_pow k 2).bdd_mul (hG.mono (ℱ.le k)).aestronglyMeasurable hC
  have h4 : (fun ω => G ω * (∑ j ∈ range (k + 1), D j ω) ^ 2) = fun ω =>
      G ω * (∑ j ∈ range k, D j ω) ^ 2 + 2 * (G ω * ∑ j ∈ range k, D j ω) * D k ω +
        G ω * D k ω ^ 2 := funext fun ω => by
    rw [sum_range_succ]
    ring
  have h5 : Integrable (fun ω => G ω * (∑ j ∈ range k, D j ω) ^ 2 +
      2 * (G ω * ∑ j ∈ range k, D j ω) * D k ω) μ := h3.add h2.1
  rw [h4, integral_add h5 h1.1, integral_add h3 h2.1, h2.2, add_zero, h1.2]

omit [IsProbabilityMeasure μ] in
theorem integrable_sum_variance (h : DifferenceRow μ ℱ L D v) (k : ℕ) :
    Integrable (fun ω => ∑ j ∈ range k, v j ω) μ :=
  integrable_finsetSum _ fun j _ => h.integrable_variance j

 
theorem integral_sq_eq (h : DifferenceRow μ ℱ L D v) (k : ℕ) :
    ∫ ω, (∑ j ∈ range k, D j ω) ^ 2 ∂μ = ∫ ω, ∑ j ∈ range k, v j ω ∂μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 := h.integral_sq_succ k (G := fun _ => 1) stronglyMeasurable_const (C := 1)
      (ae_of_all _ fun _ => by rw [abs_one])
    simp only [one_mul] at h3
    rw [h3, ih, ← integral_add (h.integrable_sum_variance k) (h.integrable_variance k)]
    exact integral_congr_ae (ae_of_all _ fun ω => (sum_range_succ _ _).symm)

 
theorem sum_integral_sq_mul_variance_le (h : DifferenceRow μ ℱ L D v)
    (hV : ∀ᵐ ω ∂μ, ∑ j ∈ range K, v j ω ≤ V) :
    ∑ k ∈ range K, ∫ ω, (∑ j ∈ range k, D j ω) ^ 2 * v k ω ∂μ ≤
      V * ∫ ω, ∑ j ∈ range K, v j ω ∂μ := by
  have hb (k : ℕ) : ∀ᵐ ω ∂μ, |∑ j ∈ range k, v j ω| ≤ k * L ^ 2 := by
    filter_upwards [h.variance_nonneg, h.variance_le] with ω h1 h2
    rw [abs_of_nonneg (sum_nonneg fun j _ => h1 j)]
    refine (sum_le_sum fun j _ => h2 j).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have h1 (k : ℕ) : ∑ i ∈ range k, ∫ ω, (∑ j ∈ range i, D j ω) ^ 2 * v i ω ∂μ ≤
      ∫ ω, (∑ j ∈ range k, v j ω) * (∑ j ∈ range k, D j ω) ^ 2 ∂μ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := h.integral_sq_succ k (h.stronglyMeasurable_sum_variance k) (hb (k + 1))
      have h3 : Integrable (fun ω => (∑ j ∈ range k, v j ω) * (∑ j ∈ range k, D j ω) ^ 2) μ :=
        (h.integrable_sum_pow k 2).bdd_mul (Finset.measurable_fun_sum _ fun j _ =>
          h.measurable_variance j).aestronglyMeasurable (hb k)
      have h4 : ∫ ω, (∑ j ∈ range (k + 1), v j ω) * (∑ j ∈ range k, D j ω) ^ 2 ∂μ =
          ∫ ω, (∑ j ∈ range k, v j ω) * (∑ j ∈ range k, D j ω) ^ 2 ∂μ +
            ∫ ω, (∑ j ∈ range k, D j ω) ^ 2 * v k ω ∂μ := by
        rw [← integral_add h3 (h.integrable_sq_mul_variance k k)]
        exact integral_congr_ae (ae_of_all _ fun ω => by
          simp only [sum_range_succ]
          ring)
      have h5 : 0 ≤ ∫ ω, (∑ j ∈ range (k + 1), v j ω) * v k ω ∂μ :=
        integral_nonneg_of_ae (h.variance_nonneg.mono fun ω h6 =>
          mul_nonneg (sum_nonneg fun j _ => h6 j) (h6 k))
      rw [sum_range_succ, h2, h4]
      linarith
  have h5 : ∫ ω, (∑ j ∈ range K, v j ω) * (∑ j ∈ range K, D j ω) ^ 2 ∂μ ≤
      ∫ ω, V * (∑ j ∈ range K, D j ω) ^ 2 ∂μ :=
    integral_mono_ae ((h.integrable_sum_pow K 2).bdd_mul (Finset.measurable_fun_sum _ fun j _ =>
      h.measurable_variance j).aestronglyMeasurable (hb K)) ((h.integrable_sum_pow K 2).const_mul _)
      (hV.mono fun ω h6 => mul_le_mul_of_nonneg_right h6 (sq_nonneg _))
  rw [integral_const_mul, h.integral_sq_eq K] at h5
  exact (h1 K).trans h5

 
theorem integral_pow_four_succ_le (h : DifferenceRow μ ℱ L D v) (k : ℕ) :
    ∫ ω, (∑ j ∈ range (k + 1), D j ω) ^ 4 ∂μ ≤ ∫ ω, (∑ j ∈ range k, D j ω) ^ 4 ∂μ +
      8 * ∫ ω, (∑ j ∈ range k, D j ω) ^ 2 * v k ω ∂μ + 3 * ∫ ω, D k ω ^ 4 ∂μ := by
  have hS := h.stronglyMeasurable_sum k
  have hp (p : ℕ) : ∀ᵐ ω ∂μ, |(∑ j ∈ range k, D j ω) ^ p| ≤ (k * L) ^ p := by
    filter_upwards [h.ae_abs_sum_le] with ω hω
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hω k) p
  have h1 : Integrable (fun ω => (∑ j ∈ range k, D j ω) ^ 2 * D k ω ^ 2) μ ∧
      ∫ ω, (∑ j ∈ range k, D j ω) ^ 2 * D k ω ^ 2 ∂μ =
        ∫ ω, (∑ j ∈ range k, D j ω) ^ 2 * v k ω ∂μ := h.integral_mul_sq k (hS.pow 2) (hp 2)
  have h2 : Integrable (fun ω => (∑ j ∈ range k, D j ω) ^ 3 * D k ω) μ ∧
      ∫ ω, (∑ j ∈ range k, D j ω) ^ 3 * D k ω ∂μ = 0 :=
    h.integral_mul_eq_zero k (hS.pow 3) (hp 3)
  have h3 := h.integrable_sum_pow k 4
  have h4 := h.integrable_pow k 4
  have h5 : Integrable (fun ω => (∑ j ∈ range k, D j ω) ^ 4 +
      4 * ((∑ j ∈ range k, D j ω) ^ 3 * D k ω)) μ := h3.add (h2.1.const_mul 4)
  have h6 : Integrable (fun ω => (∑ j ∈ range k, D j ω) ^ 4 +
      4 * ((∑ j ∈ range k, D j ω) ^ 3 * D k ω) +
        8 * ((∑ j ∈ range k, D j ω) ^ 2 * D k ω ^ 2)) μ := h5.add (h1.1.const_mul 8)
  have h7 : ∫ ω, (∑ j ∈ range (k + 1), D j ω) ^ 4 ∂μ ≤
      ∫ ω, ((∑ j ∈ range k, D j ω) ^ 4 + 4 * ((∑ j ∈ range k, D j ω) ^ 3 * D k ω) +
        8 * ((∑ j ∈ range k, D j ω) ^ 2 * D k ω ^ 2) + 3 * D k ω ^ 4) ∂μ := by
    refine integral_mono (h.integrable_sum_pow (k + 1) 4) (h6.add (h4.const_mul 3)) fun ω => ?_
    simp only [sum_range_succ]
    nlinarith [sq_nonneg ((∑ j ∈ range k, D j ω) * D k ω - D k ω ^ 2)]
  rw [integral_add h6 (h4.const_mul 3), integral_add h5 (h1.1.const_mul 8),
    integral_add h3 (h2.1.const_mul 4), integral_const_mul, integral_const_mul, integral_const_mul,
    h2.2, h1.2, mul_zero, add_zero] at h7
  exact h7

 
theorem integral_pow_four_le (h : DifferenceRow μ ℱ L D v)
    (hV : ∀ᵐ ω ∂μ, ∑ j ∈ range K, v j ω ≤ V) :
    ∫ ω, (∑ j ∈ range K, D j ω) ^ 4 ∂μ ≤
      8 * (V * ∫ ω, ∑ j ∈ range K, v j ω ∂μ) + 3 * ∑ k ∈ range K, ∫ ω, D k ω ^ 4 ∂μ := by
  have h1 (k : ℕ) : ∫ ω, (∑ j ∈ range k, D j ω) ^ 4 ∂μ ≤
      8 * ∑ i ∈ range k, ∫ ω, (∑ j ∈ range i, D j ω) ^ 2 * v i ω ∂μ +
        3 * ∑ i ∈ range k, ∫ ω, D i ω ^ 4 ∂μ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ]
      linarith [h.integral_pow_four_succ_le k]
  linarith [h1 K, h.sum_integral_sq_mul_variance_le hV]

theorem integral_sum_variance_le (h : DifferenceRow μ ℱ L D v)
    (hV : ∀ᵐ ω ∂μ, ∑ j ∈ range K, v j ω ≤ V) : ∫ ω, ∑ j ∈ range K, v j ω ∂μ ≤ V := by
  have h4 := integral_mono_ae (h.integrable_sum_variance K) (integrable_const V) hV
  rwa [integral_const, probReal_univ, one_smul] at h4

 
theorem measure_exists_le_abs_le (h : DifferenceRow μ ℱ L D v)
    (hV : ∀ᵐ ω ∂μ, ∑ j ∈ range K, v j ω ≤ V) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ∃ i ≤ K, ε ≤ |∑ j ∈ range i, D j ω|} ≤
      ENNReal.ofReal ((8 * (V * ∫ ω, ∑ j ∈ range K, v j ω ∂μ) +
        3 * ∑ k ∈ range K, ∫ ω, D k ω ^ 4 ∂μ) / ε ^ 4) := by
  have hε4 : 0 < ε ^ 4 := by positivity
  have h0 := h.boundedMartingale
  have h1 := maximal_ineq h0.submartingale_pow_four
    (fun k ω => Even.pow_nonneg (by decide) (∑ j ∈ range k, D j ω)) (ε := (ε ^ 4).toNNReal) K
  have h2 : {ω | ((ε ^ 4).toNNReal : ℝ) ≤
      (range (K + 1)).sup' nonempty_range_add_one fun k => (∑ j ∈ range k, D j ω) ^ 4} =
        {ω | ∃ i ≤ K, ε ≤ |∑ j ∈ range i, D j ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, le_sup'_iff, mem_range, Nat.lt_succ_iff,
      Real.coe_toNNReal _ hε4.le]
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [← Even.pow_abs (by decide : Even 4) (∑ j ∈ range i, D j ω)]
    exact pow_le_pow_iff_left₀ hε.le (abs_nonneg _) (by decide)
  rw [h2] at h1
  have h3 : ∫ ω in {ω | ∃ i ≤ K, ε ≤ |∑ j ∈ range i, D j ω|}, (∑ j ∈ range K, D j ω) ^ 4 ∂μ ≤
      8 * (V * ∫ ω, ∑ j ∈ range K, v j ω ∂μ) + 3 * ∑ k ∈ range K, ∫ ω, D k ω ^ 4 ∂μ :=
    (setIntegral_le_integral (h.integrable_sum_pow K 4)
      (ae_of_all _ fun ω => Even.pow_nonneg (by decide) _)).trans (h.integral_pow_four_le hV)
  have h9 := h1.trans (ENNReal.ofReal_le_ofReal h3)
  rw [ENNReal.ofReal_div_of_pos hε4, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.2 hε4).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h9

end FourthMoment

end DifferenceRow

end CovarianceLoss.GaussianInterval
