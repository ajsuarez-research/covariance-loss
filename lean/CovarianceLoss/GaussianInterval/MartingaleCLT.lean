import CovarianceLoss.GaussianInterval.RowSumCLT
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Process.Filtration












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal

section Elementary

 
theorem abs_exp_neg_sub_linear_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - (1 - u)| ≤ u ^ 2 := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : Real.exp (-u) * (u + 1) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : Real.exp (-u) ≤ 1 - u + u ^ 2 := by
    refine le_of_mul_le_mul_right (h2.trans ?_) (by linarith : 0 < u + 1)
    nlinarith [pow_nonneg hu 3]
  rw [abs_of_nonneg (by linarith)]
  linarith

 
theorem abs_exp_sub_exp_le {x y m : ℝ} (hx : x ≤ m) (hy : y ≤ m) :
    |Real.exp x - Real.exp y| ≤ Real.exp m * |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  have h1 := Real.add_one_le_exp (y - x)
  have h2 : Real.exp y = Real.exp x * Real.exp (y - x) := by
    rw [← Real.exp_add, add_sub_cancel]
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hxy)), abs_of_nonneg (sub_nonneg.2 hxy)]
  calc Real.exp x - Real.exp y = Real.exp x * (1 - Real.exp (y - x)) := by rw [h2]; ring
    _ ≤ Real.exp x * (x - y) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp m * (x - y) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hx) (sub_nonneg.2 hxy)



theorem norm_cexp_sub_exp_neg_le {x u b : ℝ} (t : ℝ) (hx : |x| ≤ b) (hu : 0 ≤ u)
    (hub : u ≤ b ^ 2) :
    ‖Complex.exp ((t * x : ℝ) * Complex.I) - (Real.exp (-(t ^ 2 / 2 * u)) : ℂ) -
        (((t * x : ℝ) : ℂ) * Complex.I - ((t ^ 2 / 2 * (x ^ 2 - u) : ℝ) : ℂ))‖ ≤
      4 * |t| ^ 3 * b * x ^ 2 + t ^ 4 * b ^ 2 / 4 * u := by
  have he : Complex.exp ((t * x : ℝ) * Complex.I) - (Real.exp (-(t ^ 2 / 2 * u)) : ℂ) -
        (((t * x : ℝ) : ℂ) * Complex.I - ((t ^ 2 / 2 * (x ^ 2 - u) : ℝ) : ℂ)) =
      (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - (t * x : ℝ) * Complex.I +
        ((t * x : ℝ) : ℂ) ^ 2 / 2) -
        ((Real.exp (-(t ^ 2 / 2 * u)) - (1 - t ^ 2 / 2 * u) : ℝ) : ℂ) := by
    push_cast
    ring
  have h1 : 4 * |t * x| ^ 3 ≤ 4 * |t| ^ 3 * b * x ^ 2 := by
    rw [abs_mul, mul_pow]
    have h2 : |x| ^ 3 ≤ b * x ^ 2 := by
      calc |x| ^ 3 = |x| * |x| ^ 2 := by ring
        _ ≤ b * x ^ 2 := by
          rw [sq_abs]
          exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * |t| ^ 3)]
  have h3 : (t ^ 2 / 2 * u) ^ 2 ≤ t ^ 4 * b ^ 2 / 4 * u := by
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hub hu)
      (by positivity : 0 ≤ t ^ 4 / 4)]
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_cexp_sub_quadratic_le _).trans h1) ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_exp_neg_sub_linear_le (by positivity)).trans h3

end Elementary

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}



structure MartingaleRow (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (S v : ℕ → Ω → ℝ) (b : ℝ)
    (K : ℕ) : Prop where
  start : ∀ᵐ ω ∂μ, S 0 ω = 0
  adapted : ∀ k ≤ K, StronglyMeasurable[ℱ k] (S k)
  adapted_variance : ∀ k < K, StronglyMeasurable[ℱ k] (v k)
  bound : ∀ k < K, ∀ᵐ ω ∂μ, |S (k + 1) ω - S k ω| ≤ b
  centred : ∀ k < K, μ[fun ω => S (k + 1) ω - S k ω | ℱ k] =ᵐ[μ] 0
  variance : ∀ k < K, μ[fun ω => (S (k + 1) ω - S k ω) ^ 2 | ℱ k] =ᵐ[μ] v k

 
@[irreducible] noncomputable def compensatedExp (t s V : ℝ) : ℂ :=
  (Real.exp (t ^ 2 / 2 * V) : ℂ) * Complex.exp ((t * s : ℝ) * Complex.I)

theorem norm_compensatedExp (t s V : ℝ) :
    ‖compensatedExp t s V‖ = Real.exp (t ^ 2 / 2 * V) := by
  rw [compensatedExp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

theorem compensatedExp_add_left (t s x V : ℝ) :
    compensatedExp t (s + x) V = compensatedExp t s V * Complex.exp ((t * x : ℝ) * Complex.I) := by
  rw [compensatedExp, compensatedExp, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem compensatedExp_add_right (t s V u : ℝ) :
    compensatedExp t s V = compensatedExp t s (V + u) * (Real.exp (-(t ^ 2 / 2 * u)) : ℂ) := by
  rw [compensatedExp, compensatedExp, mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

theorem stronglyMeasurable_compensatedExp {m : MeasurableSpace Ω} {S V : Ω → ℝ}
    (hS : StronglyMeasurable[m] S) (hV : StronglyMeasurable[m] V) (t : ℝ) :
    StronglyMeasurable[m] fun ω => compensatedExp t (S ω) (V ω) := by
  have hc : Continuous fun z : ℝ × ℝ => compensatedExp t z.1 z.2 := by
    unfold compensatedExp
    fun_prop
  exact hc.comp_stronglyMeasurable (hS.prodMk hV)



theorem integral_smul_eq_zero_of_condExp [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {G : Ω → ℂ} (hG : StronglyMeasurable[m] G) {C : ℝ} (hC : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ C) {η : Ω → ℝ}
    (hη : Integrable η μ) (h0 : μ[η | m] =ᵐ[μ] 0) :
    Integrable (fun ω => η ω • G ω) μ ∧ ∫ ω, η ω • G ω ∂μ = 0 := by
  have hi : Integrable (fun ω => η ω • G ω) μ :=
    hη.smul_bdd C (hG.mono hm).aestronglyMeasurable hC
  refine ⟨hi, ?_⟩
  have hp : μ[η • G | m] =ᵐ[μ] μ[η | m] • G :=
    condExp_smul_of_aestronglyMeasurable_right hη hi hG.aestronglyMeasurable
  have hq : ∫ ω, η ω • G ω ∂μ = ∫ ω, (μ[η • G | m]) ω ∂μ := (integral_condExp hm).symm
  rw [hq, integral_congr_ae hp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h0] with ω hω
  rw [Pi.smul_apply', hω, Pi.zero_apply, zero_smul, Pi.zero_apply]

namespace MartingaleRow

variable {ℱ : Filtration ℕ m₀} {S v : ℕ → Ω → ℝ} {b : ℝ} {K : ℕ}

theorem variance_nonneg (h : MartingaleRow μ ℱ S v b K) {k : ℕ} (hk : k < K) :
    ∀ᵐ ω ∂μ, 0 ≤ v k ω := by
  have h1 := condExp_nonneg (μ := μ) (m := ℱ k)
    (f := fun ω => (S (k + 1) ω - S k ω) ^ 2) (Eventually.of_forall fun _ => sq_nonneg _)
  filter_upwards [h1, h.variance k hk] with ω h2 h3
  rwa [← h3]

theorem integrable_variance (h : MartingaleRow μ ℱ S v b K) {k : ℕ} (hk : k < K) :
    Integrable (v k) μ :=
  integrable_condExp.congr (h.variance k hk)

 
theorem predictable_mono (h : MartingaleRow μ ℱ S v b K) :
    ∀ᵐ ω ∂μ, ∀ k ≤ K, ∑ j ∈ range k, v j ω ≤ ∑ j ∈ range K, v j ω := by
  have h1 : ∀ᵐ ω ∂μ, ∀ j, j < K → 0 ≤ v j ω := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : j < K
    · filter_upwards [h.variance_nonneg hj] with ω hω _ using hω
    · exact Eventually.of_forall fun _ hj' => absurd hj' hj
  filter_upwards [h1] with ω hω k hk
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) fun j hj _ => hω j (mem_range.1 hj)

 
theorem ae_norm_compensatedExp_le (h : MartingaleRow μ ℱ S v b K) {M : ℝ}
    (hM : ∀ᵐ ω ∂μ, ∑ j ∈ range K, v j ω ≤ M) (t : ℝ) (i : ℕ) {k : ℕ} (hk : k ≤ K) :
    ∀ᵐ ω ∂μ, ‖compensatedExp t (S i ω) (∑ j ∈ range k, v j ω)‖ ≤ Real.exp (t ^ 2 / 2 * M) := by
  filter_upwards [h.predictable_mono, hM] with ω h1 h2
  rw [norm_compensatedExp]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((h1 k hk).trans h2) (by positivity))

theorem stronglyMeasurable_sum_variance (h : MartingaleRow μ ℱ S v b K) {i k : ℕ} (hi : i ≤ k + 1)
    (hk : i ≤ K) : StronglyMeasurable[ℱ k] fun ω => ∑ j ∈ range i, v j ω :=
  Finset.stronglyMeasurable_fun_sum _ fun j hj =>
    (h.adapted_variance j ((mem_range.1 hj).trans_le hk)).mono
      (ℱ.mono (Nat.lt_succ_iff.1 ((mem_range.1 hj).trans_le hi)))

variable [IsProbabilityMeasure μ]

theorem memLp_increment (h : MartingaleRow μ ℱ S v b K) {k : ℕ} (hk : k < K) (p : ℝ≥0∞) :
    MemLp (fun ω => S (k + 1) ω - S k ω) p μ :=
  MemLp.of_bound (((h.adapted _ hk).mono (ℱ.le _)).sub
    ((h.adapted _ hk.le).mono (ℱ.le _))).aestronglyMeasurable b (h.bound k hk)

theorem variance_le (h : MartingaleRow μ ℱ S v b K) {k : ℕ} (hk : k < K) :
    ∀ᵐ ω ∂μ, v k ω ≤ b ^ 2 := by
  have h1 := condExp_mono (μ := μ) (m := ℱ k) (h.memLp_increment hk 2).integrable_sq
    (integrable_const (b ^ 2)) (by
      filter_upwards [h.bound k hk] with ω hω
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  rw [condExp_const (ℱ.le k)] at h1
  filter_upwards [h1, h.variance k hk] with ω h2 h3
  rwa [← h3]

theorem integral_variance (h : MartingaleRow μ ℱ S v b K) {k : ℕ} (hk : k < K) :
    ∫ ω, (S (k + 1) ω - S k ω) ^ 2 ∂μ = ∫ ω, v k ω ∂μ := by
  rw [← integral_condExp (ℱ.le k), integral_congr_ae (h.variance k hk)]

theorem integrable_compensatedExp (h : MartingaleRow μ ℱ S v b K) {M : ℝ}
    (hM : ∀ᵐ ω ∂μ, ∑ j ∈ range K, v j ω ≤ M) (t : ℝ) {k : ℕ} (hk : k ≤ K) :
    Integrable (fun ω => compensatedExp t (S k ω) (∑ j ∈ range k, v j ω)) μ :=
  Integrable.of_bound ((stronglyMeasurable_compensatedExp (h.adapted k hk)
    (h.stronglyMeasurable_sum_variance k.le_succ hk) t).mono (ℱ.le k)).aestronglyMeasurable _
    (h.ae_norm_compensatedExp_le hM t k hk)

 
theorem norm_integral_step_le (h : MartingaleRow μ ℱ S v b K) {M : ℝ}
    (hM : ∀ᵐ ω ∂μ, ∑ j ∈ range K, v j ω ≤ M) (t : ℝ) {k : ℕ} (hk : k < K) :
    ‖∫ ω, compensatedExp t (S (k + 1) ω) (∑ j ∈ range (k + 1), v j ω) ∂μ -
        ∫ ω, compensatedExp t (S k ω) (∑ j ∈ range k, v j ω) ∂μ‖ ≤
      Real.exp (t ^ 2 / 2 * M) * (4 * |t| ^ 3 * b + t ^ 4 * b ^ 2 / 4) * ∫ ω, v k ω ∂μ := by
  set G : Ω → ℂ := fun ω => compensatedExp t (S k ω) (∑ j ∈ range (k + 1), v j ω) with hGdef
  have hG : StronglyMeasurable[ℱ k] G :=
    stronglyMeasurable_compensatedExp (h.adapted k hk.le)
      (h.stronglyMeasurable_sum_variance le_rfl hk) t
  have hC : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ Real.exp (t ^ 2 / 2 * M) := h.ae_norm_compensatedExp_le hM t k hk
  have h1 := (h.memLp_increment hk 1).integrable le_rfl
  have h2 := (h.memLp_increment hk 2).integrable_sq
  have h3 := h.integrable_variance hk
  have h4 : μ[fun ω => (S (k + 1) ω - S k ω) ^ 2 - v k ω | ℱ k] =ᵐ[μ] 0 := by
    have h5 := condExp_of_stronglyMeasurable (ℱ.le k) (h.adapted_variance k hk) h3
    filter_upwards [condExp_sub h2 h3 (ℱ k), h.variance k hk] with ω h6 h7
    refine h6.trans ?_
    rw [Pi.sub_apply, h7, h5, sub_self, Pi.zero_apply]
  have hc (c : ℂ) : ∀ᵐ ω ∂μ, ‖c * G ω‖ ≤ ‖c‖ * Real.exp (t ^ 2 / 2 * M) := by
    filter_upwards [hC] with ω hω
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hω (norm_nonneg _)
  obtain ⟨hi1, hz1⟩ := integral_smul_eq_zero_of_condExp (ℱ.le k)
    (hG.const_mul ((t : ℂ) * Complex.I)) (hc _) h1 (h.centred k hk)
  obtain ⟨hi2, hz2⟩ := integral_smul_eq_zero_of_condExp (ℱ.le k)
    (hG.const_mul ((t ^ 2 / 2 : ℝ) : ℂ)) (hc _) (h2.sub h3) h4
  have hY := h.integrable_compensatedExp hM t hk
  have hY' := h.integrable_compensatedExp hM t hk.le
  have he : ∫ ω, compensatedExp t (S (k + 1) ω) (∑ j ∈ range (k + 1), v j ω) ∂μ -
        ∫ ω, compensatedExp t (S k ω) (∑ j ∈ range k, v j ω) ∂μ =
      ∫ ω, G ω * (Complex.exp ((t * (S (k + 1) ω - S k ω) : ℝ) * Complex.I) -
          (Real.exp (-(t ^ 2 / 2 * v k ω)) : ℂ) -
          (((t * (S (k + 1) ω - S k ω) : ℝ) : ℂ) * Complex.I -
            ((t ^ 2 / 2 * ((S (k + 1) ω - S k ω) ^ 2 - v k ω) : ℝ) : ℂ))) ∂μ := by
    have hs := integral_sub (hY.sub hY') (hi1.sub hi2)
    rw [integral_sub' hY hY', integral_sub' hi1 hi2, hz1, hz2, sub_zero, sub_zero] at hs
    rw [← hs]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have h9 : compensatedExp t (S (k + 1) ω) (∑ j ∈ range (k + 1), v j ω) =
        G ω * Complex.exp ((t * (S (k + 1) ω - S k ω) : ℝ) * Complex.I) := by
      rw [hGdef, ← compensatedExp_add_left, add_sub_cancel]
    have h10 : compensatedExp t (S k ω) (∑ j ∈ range k, v j ω) =
        G ω * (Real.exp (-(t ^ 2 / 2 * v k ω)) : ℂ) := by
      rw [compensatedExp_add_right t _ _ (v k ω), ← sum_range_succ (fun j => v j ω)]
    simp only [Pi.sub_apply, h9, h10, Complex.real_smul]
    push_cast
    ring
  have hr : Integrable (fun ω => Real.exp (t ^ 2 / 2 * M) * (4 * |t| ^ 3 * b *
      (S (k + 1) ω - S k ω) ^ 2 + t ^ 4 * b ^ 2 / 4 * v k ω)) μ :=
    ((h2.const_mul _).add (h3.const_mul _)).const_mul _
  rw [he]
  refine (norm_integral_le_of_norm_le hr ?_).trans (le_of_eq ?_)
  · filter_upwards [hC, h.bound k hk, h.variance_nonneg hk, h.variance_le hk] with ω h4 h5 h6 h7
    rw [norm_mul]
    exact mul_le_mul h4 (norm_cexp_sub_exp_neg_le t h5 h6 h7) (norm_nonneg _) (Real.exp_pos _).le
  · rw [integral_const_mul, integral_add (h2.const_mul _) (h3.const_mul _), integral_const_mul,
      integral_const_mul, h.integral_variance hk]
    ring

 
theorem norm_integral_compensatedExp_sub_one_le (h : MartingaleRow μ ℱ S v b K) {M : ℝ}
    (hM : ∀ᵐ ω ∂μ, ∑ j ∈ range K, v j ω ≤ M) (t : ℝ) {k : ℕ} (hk : k ≤ K) :
    ‖∫ ω, compensatedExp t (S k ω) (∑ j ∈ range k, v j ω) ∂μ - 1‖ ≤
      Real.exp (t ^ 2 / 2 * M) * (4 * |t| ^ 3 * b + t ^ 4 * b ^ 2 / 4) *
        ∫ ω, ∑ j ∈ range k, v j ω ∂μ := by
  induction k with
  | zero =>
    have h0 : ∫ ω, compensatedExp t (S 0 ω) (∑ j ∈ range 0, v j ω) ∂μ = 1 := by
      have h1 : ∀ᵐ ω ∂μ, compensatedExp t (S 0 ω) (∑ j ∈ range 0, v j ω) = 1 := by
        filter_upwards [h.start] with ω hω
        rw [hω, compensatedExp]
        simp
      rw [integral_congr_ae h1]
      simp
    rw [h0]
    simp
  | succ k ih =>
    have hs : ∫ ω, ∑ j ∈ range (k + 1), v j ω ∂μ =
        ∫ ω, ∑ j ∈ range k, v j ω ∂μ + ∫ ω, v k ω ∂μ := by
      simp only [sum_range_succ]
      exact integral_add (integrable_finsetSum _ fun j hj =>
        h.integrable_variance ((mem_range.1 hj).trans hk)) (h.integrable_variance hk)
    rw [hs, mul_add, ← sub_add_sub_cancel _
      (∫ ω, compensatedExp t (S k ω) (∑ j ∈ range k, v j ω) ∂μ) 1, add_comm]
    exact (norm_add_le _ _).trans
      (add_le_add (ih (Nat.le_of_succ_le hk)) (h.norm_integral_step_le hM t hk))



theorem norm_integral_cexp_sub_le (h : MartingaleRow μ ℱ S v b K) (hb : 0 ≤ b) {M w : ℝ}
    (hM : ∀ᵐ ω ∂μ, ∑ j ∈ range K, v j ω ≤ M) (hw : 0 ≤ w) (hwM : w ≤ M) (t : ℝ) :
    ‖∫ ω, Complex.exp ((t * S K ω : ℝ) * Complex.I) ∂μ -
        (Real.exp (-(t ^ 2 / 2 * w)) : ℂ)‖ ≤
      Real.exp (t ^ 2 / 2 * M) * ((4 * |t| ^ 3 * b + t ^ 4 * b ^ 2 / 4) * M +
        t ^ 2 / 2 * ∫ ω, |∑ j ∈ range K, v j ω - w| ∂μ) := by
  have hVi : Integrable (fun ω => ∑ j ∈ range K, v j ω) μ :=
    integrable_finsetSum _ fun j hj => h.integrable_variance (mem_range.1 hj)
  have hY := h.integrable_compensatedExp hM t le_rfl
  have hSm : StronglyMeasurable (S K) := (h.adapted K le_rfl).mono (ℱ.le K)
  have hYw : Integrable (fun ω => compensatedExp t (S K ω) w) μ :=
    Integrable.of_bound (stronglyMeasurable_compensatedExp hSm
      stronglyMeasurable_const t).aestronglyMeasurable (Real.exp (t ^ 2 / 2 * w))
      (Eventually.of_forall fun ω => (norm_compensatedExp _ _ _).le)
  have h1 : ∫ ω, Complex.exp ((t * S K ω : ℝ) * Complex.I) ∂μ =
      (∫ ω, compensatedExp t (S K ω) w ∂μ) * (Real.exp (-(t ^ 2 / 2 * w)) : ℂ) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have h2 := compensatedExp_add_right t (S K ω) 0 w
    rw [zero_add] at h2
    simp only
    rw [← h2, compensatedExp]
    simp
  have h3 : ‖∫ ω, compensatedExp t (S K ω) w ∂μ -
      ∫ ω, compensatedExp t (S K ω) (∑ j ∈ range K, v j ω) ∂μ‖ ≤
      Real.exp (t ^ 2 / 2 * M) * (t ^ 2 / 2 * ∫ ω, |∑ j ∈ range K, v j ω - w| ∂μ) := by
    rw [← integral_sub hYw hY, ← integral_const_mul, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (((hVi.sub (integrable_const w)).abs.const_mul _).const_mul _) ?_
    filter_upwards [hM] with ω hω
    have h4 : compensatedExp t (S K ω) w - compensatedExp t (S K ω) (∑ j ∈ range K, v j ω) =
        ((Real.exp (t ^ 2 / 2 * w) - Real.exp (t ^ 2 / 2 * ∑ j ∈ range K, v j ω) : ℝ) : ℂ) *
          Complex.exp ((t * S K ω : ℝ) * Complex.I) := by
      rw [compensatedExp, compensatedExp]
      push_cast
      ring
    rw [h4, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_exp_sub_exp_le (mul_le_mul_of_nonneg_left hwM (by positivity))
      (mul_le_mul_of_nonneg_left hω (by positivity))).trans (le_of_eq ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2), abs_sub_comm w]
  have h5 : ∫ ω, ∑ j ∈ range K, v j ω ∂μ ≤ M := by
    refine (integral_mono_ae hVi (integrable_const M) hM).trans (by simp)
  have h6 := h.norm_integral_compensatedExp_sub_one_le hM t le_rfl
  have h7 : Real.exp (-(t ^ 2 / 2 * w)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ t ^ 2 / 2 * w := by positivity
    linarith)
  have h10 : ‖(Real.exp (-(t ^ 2 / 2 * w)) : ℂ)‖ = Real.exp (-(t ^ 2 / 2 * w)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖∫ ω, Complex.exp ((t * S K ω : ℝ) * Complex.I) ∂μ - (Real.exp (-(t ^ 2 / 2 * w)) : ℂ)‖
      = ‖(∫ ω, compensatedExp t (S K ω) w ∂μ -
          ∫ ω, compensatedExp t (S K ω) (∑ j ∈ range K, v j ω) ∂μ) +
          (∫ ω, compensatedExp t (S K ω) (∑ j ∈ range K, v j ω) ∂μ - 1)‖ *
          Real.exp (-(t ^ 2 / 2 * w)) := by
        rw [h1, sub_add_sub_cancel]
        conv_rhs => rw [← h10, ← norm_mul, sub_mul, one_mul]
    _ ≤ (Real.exp (t ^ 2 / 2 * M) * (t ^ 2 / 2 * ∫ ω, |∑ j ∈ range K, v j ω - w| ∂μ) +
          Real.exp (t ^ 2 / 2 * M) * (4 * |t| ^ 3 * b + t ^ 4 * b ^ 2 / 4) * M) * 1 := by
        refine mul_le_mul ((norm_add_le _ _).trans (add_le_add h3 (h6.trans ?_))) h7
          (Real.exp_pos _).le ?_
        · exact mul_le_mul_of_nonneg_left h5 (by positivity)
        · have h8 : 0 ≤ ∫ ω, |∑ j ∈ range K, v j ω - w| ∂μ := integral_nonneg fun _ => abs_nonneg _
          have h9 : 0 ≤ M := hw.trans hwM
          positivity
    _ = _ := by ring

end MartingaleRow

section Array

 
theorem tendsto_integral_abs_of_tendsto_measure {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, Ω n → ℝ} {C : ℝ}
    (hX : ∀ n, AEStronglyMeasurable (X n) (μ n)) (hC : ∀ n, ∀ᵐ ω ∂μ n, |X n ω| ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε ≤ |X n ω|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |X n ω| ∂μ n) atTop (𝓝 0) := by
  have h0 (n : ℕ) : 0 ≤ C := by
    obtain ⟨ω, hω⟩ := (hC n).exists
    exact (abs_nonneg _).trans hω
  have hi (n : ℕ) : Integrable (X n) (μ n) := Integrable.of_bound (hX n) C (hC n)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h (ε / 2) (half_pos hε))
  rw [ENNReal.toReal_zero] at h1
  have h2 := h1.const_mul C
  rw [mul_zero] at h2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h2) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  rw [Real.dist_eq, sub_zero] at h3
  replace h3 := (abs_lt.1 h3).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hs : NullMeasurableSet {ω | ε / 2 ≤ |X n ω|} (μ n) :=
    nullMeasurableSet_le aemeasurable_const (hX n).norm.aemeasurable
  have h4 : Integrable (fun ω => ε / 2 + {ω | ε / 2 ≤ |X n ω|}.indicator (fun _ => C) ω) (μ n) :=
    (integrable_const _).add ((integrable_const C).indicator₀ hs)
  have h5 : ∫ ω, |X n ω| ∂μ n ≤
      ∫ ω, (ε / 2 + {ω | ε / 2 ≤ |X n ω|}.indicator (fun _ => C) ω) ∂μ n := by
    refine integral_mono_ae (hi n).abs h4 ?_
    filter_upwards [hC n] with ω hω
    by_cases hm : ε / 2 ≤ |X n ω|
    · rw [Set.indicator_of_mem (by exact hm)]
      linarith
    · rw [Set.indicator_of_notMem (by exact hm)]
      linarith [not_le.1 hm]
  rw [integral_add (integrable_const _) ((integrable_const C).indicator₀ hs),
    integral_indicator₀ hs, integral_const, setIntegral_const] at h5
  simp only [probReal_univ, one_mul, smul_eq_mul] at h5
  rw [measureReal_def] at h5
  simp only [Function.comp_apply] at h3
  linarith [mul_comm C (μ n {ω | ε / 2 ≤ |X n ω|}).toReal]

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {S v : ∀ n, ℕ → Ω n → ℝ}
  {b : ℕ → ℝ} {K : ℕ → ℕ} {M : ℝ} {w : ℝ≥0}





theorem tendsto_martingaleRow_gaussianReal
    (h : ∀ n, MartingaleRow (μ n) (ℱ n) (S n) (v n) (b n) (K n))
    (hb0 : ∀ n, 0 ≤ b n) (hb : Tendsto b atTop (𝓝 0))
    (hM : ∀ n, ∀ᵐ ω ∂μ n, ∑ j ∈ range (K n), v n j ω ≤ M)
    (hv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε ≤ |∑ j ∈ range (K n), v n j ω - w|}) atTop (𝓝 0)) :
    Tendsto (fun n => ((μ n).map (S n (K n))).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 w).toProbabilityMeasure) := by
  have hSm (n : ℕ) : Measurable (S n (K n)) :=
    (((h n).adapted (K n) le_rfl).mono ((ℱ n).le _)).measurable
  set M' := max M w with hM'
  have hV (n : ℕ) : ∀ᵐ ω ∂μ n, 0 ≤ ∑ j ∈ range (K n), v n j ω := by
    filter_upwards [(h n).predictable_mono] with ω hω
    simpa using hω 0 (Nat.zero_le _)
  have hL := tendsto_integral_abs_of_tendsto_measure (μ := μ)
    (X := fun n ω => ∑ j ∈ range (K n), v n j ω - w) (C := M')
    (fun n => ((integrable_finsetSum _ fun j hj =>
      (h n).integrable_variance (mem_range.1 hj)).1.sub aestronglyMeasurable_const))
    (fun n => by
      filter_upwards [hM n, hV n] with ω h1 h2
      rw [abs_le]
      have h3 : M ≤ M' := le_max_left _ _
      have h4 : (w : ℝ) ≤ M' := le_max_right _ _
      have h5 := w.coe_nonneg
      constructor <;> linarith) hv
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  simp only [Measure.coe_toProbabilityMeasure]
  have hg : charFun (gaussianReal 0 w) t = (Real.exp (-(t ^ 2 / 2 * w)) : ℂ) := by
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hg, tendsto_iff_norm_sub_tendsto_zero]
  have hr : Tendsto (fun n => Real.exp (t ^ 2 / 2 * M') *
      ((4 * |t| ^ 3 * b n + t ^ 4 * b n ^ 2 / 4) * M' +
        t ^ 2 / 2 * ∫ ω, |∑ j ∈ range (K n), v n j ω - w| ∂μ n)) atTop (𝓝 0) := by
    have h1 := (((((hb.const_mul (4 * |t| ^ 3)).add
      (((hb.pow 2).const_mul (t ^ 4)).div_const 4)).mul_const M').add
        (hL.const_mul (t ^ 2 / 2))).const_mul (Real.exp (t ^ 2 / 2 * M')))
    simpa using h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hr
  have h1 := (h n).norm_integral_cexp_sub_le (hb0 n) (M := M')
    ((hM n).mono fun ω hω => hω.trans (le_max_left _ _)) w.coe_nonneg (le_max_right _ _) t
  rw [charFun_apply_real, integral_map (hSm n).aemeasurable (by fun_prop)]
  simpa only [Complex.ofReal_mul] using h1

end Array

end CovarianceLoss.GaussianInterval
