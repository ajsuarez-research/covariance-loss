import CovarianceLoss.HarmonicIncrements
import CovarianceLoss.IntegrableContinuation
import CovarianceLoss.ObservedCost



















namespace CovarianceLoss.GaussianInterval

open MeasureTheory Filter Finset
open scoped Topology ENNReal InnerProductSpace

section Martingale

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]



theorem norm_add_pow_four_le_sq (s x : H) {b : ℝ} (hx : ‖x‖ ≤ b) :
    ‖s + x‖ ^ 4 ≤
      ‖s‖ ^ 4 + 4 * ⟪‖s‖ ^ 2 • s, x⟫_ℝ + 8 * b ^ 2 * ‖s‖ ^ 2 + 3 * b ^ 2 * ‖x‖ ^ 2 := by
  have h1 := norm_add_pow_four_le s x (le_refl ‖x‖)
  have h2 : ‖x‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖s‖),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖x‖)]

namespace BoundedMartingale

variable {ℱ : Filtration ℕ m₀} {S : ℕ → Ω → H} {b : ℕ → ℝ} [IsProbabilityMeasure μ]
  [CompleteSpace H]

 
theorem fourth_moment_succ_le_sq (h : BoundedMartingale μ ℱ S b) (k : ℕ) :
    ∫ ω, ‖S (k + 1) ω‖ ^ 4 ∂μ ≤ ∫ ω, ‖S k ω‖ ^ 4 ∂μ + 8 * b k ^ 2 * ∫ ω, ‖S k ω‖ ^ 2 ∂μ +
      3 * b k ^ 2 * ∫ ω, ‖S (k + 1) ω - S k ω‖ ^ 2 ∂μ := by
  have h4 (j : ℕ) : Integrable (fun ω => ‖S j ω‖ ^ 4) μ := by
    simpa using (h.memLp j 4).integrable_norm_pow (p := 4) (by norm_num)
  have h2 := (h.memLp k 2).norm.integrable_sq
  have hd := (h.memLp_increment k 2).norm.integrable_sq
  have hG : StronglyMeasurable[ℱ k] fun ω => ‖S k ω‖ ^ 2 • S k ω :=
    ((h.adapted k).norm.pow 2).smul (h.adapted k)
  have hC : ∀ᵐ ω ∂μ, ‖‖S k ω‖ ^ 2 • S k ω‖ ≤ (∑ j ∈ range k, b j) ^ 2 * ∑ j ∈ range k, b j := by
    filter_upwards [h.norm_le k] with ω hω
    rw [norm_smul, norm_pow, norm_norm]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hω 2) hω (norm_nonneg _) (by positivity)
  have h3 : Integrable (fun ω => 4 * ⟪‖S k ω‖ ^ 2 • S k ω, S (k + 1) ω - S k ω⟫_ℝ) μ :=
    (integrable_inner_of_memLp (MemLp.of_bound (hG.mono (ℱ.le k)).aestronglyMeasurable _ hC)
      (h.memLp_increment k 2)).const_mul 4
  have h5 : Integrable (fun ω => 8 * b k ^ 2 * ‖S k ω‖ ^ 2) μ := h2.const_mul _
  have h6 := hd.const_mul (3 * b k ^ 2)
  have h7 : Integrable (fun ω => ‖S k ω‖ ^ 4 +
      4 * ⟪‖S k ω‖ ^ 2 • S k ω, S (k + 1) ω - S k ω⟫_ℝ) μ := (h4 k).add h3
  have h8 : Integrable (fun ω => ‖S k ω‖ ^ 4 +
      4 * ⟪‖S k ω‖ ^ 2 • S k ω, S (k + 1) ω - S k ω⟫_ℝ + 8 * b k ^ 2 * ‖S k ω‖ ^ 2) μ := h7.add h5
  have hle : ∫ ω, ‖S (k + 1) ω‖ ^ 4 ∂μ ≤ ∫ ω, (‖S k ω‖ ^ 4 +
      4 * ⟪‖S k ω‖ ^ 2 • S k ω, S (k + 1) ω - S k ω⟫_ℝ + 8 * b k ^ 2 * ‖S k ω‖ ^ 2 +
        3 * b k ^ 2 * ‖S (k + 1) ω - S k ω‖ ^ 2) ∂μ := by
    refine integral_mono_ae (h4 _) (h8.add h6) ?_
    filter_upwards [h.bound k] with ω hω
    simpa only [add_sub_cancel] using norm_add_pow_four_le_sq (S k ω) (S (k + 1) ω - S k ω) hω
  refine hle.trans (le_of_eq ?_)
  rw [integral_add h8 h6, integral_add h7 h5, integral_add (h4 k) h3, integral_const_mul,
    integral_const_mul, integral_const_mul, h.integral_inner_increment k hG hC, mul_zero, add_zero]



theorem fourth_moment_le_second (h : BoundedMartingale μ ℱ S b) {A : ℝ}
    (hA : ∀ k, ∑ j ∈ range k, b j ^ 2 ≤ A) (k : ℕ) :
    ∫ ω, ‖S k ω‖ ^ 4 ∂μ ≤ 11 * A * ∫ ω, ‖S k ω‖ ^ 2 ∂μ := by
  have key (k : ℕ) : ∫ ω, ‖S k ω‖ ^ 4 ∂μ ≤
      (8 * ∑ j ∈ range k, b j ^ 2 + 3 * A) * ∫ ω, ‖S k ω‖ ^ 2 ∂μ := by
    induction k with
    | zero =>
      have h0 (p : ℕ) (hp : p ≠ 0) : ∫ ω, ‖S 0 ω‖ ^ p ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [h.start] with ω hω
        simp [hω, hp]
      rw [h0 4 (by norm_num), h0 2 (by norm_num), mul_zero]
    | succ k ih =>
      have h1 := h.fourth_moment_succ_le_sq k
      rw [h.second_moment_succ k, sum_range_succ]
      have h2 : 0 ≤ ∫ ω, ‖S k ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have h3 : 0 ≤ ∫ ω, ‖S (k + 1) ω - S k ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have h4 : 0 ≤ ∑ j ∈ range k, b j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have h5 := hA (k + 1)
      rw [sum_range_succ] at h5
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
        (add_nonneg h4 (sq_nonneg (b k)))) h3, mul_nonneg (sub_nonneg.2 h5) h3, mul_nonneg h4 h3]
  refine (key k).trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _))
  linarith [hA k]

 
theorem limit_fourth_le_second (h : BoundedMartingale μ ℱ S b) {A C : ℝ}
    (hA : ∀ k, ∑ j ∈ range k, b j ^ 2 ≤ A) (hC : ∀ k, ∀ᵐ ω ∂μ, ‖S k ω‖ ≤ C) {T : Ω → H}
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun k => S k ω) atTop (𝓝 (T ω))) :
    ∫ ω, ‖T ω‖ ^ 4 ∂μ ≤ 11 * A * ∫ ω, ‖T ω‖ ^ 2 ∂μ := by
  have hlim (p : ℕ) : Tendsto (fun k => ∫ ω, ‖S k ω‖ ^ p ∂μ) atTop (𝓝 (∫ ω, ‖T ω‖ ^ p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C ^ p)
      (fun k => (h.aestronglyMeasurable k).norm.pow p) (integrable_const _) (fun k => ?_) ?_
    · filter_upwards [hC k] with ω hω
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) hω p
    · filter_upwards [hT] with ω hω
      exact hω.norm.pow p
  exact le_of_tendsto_of_tendsto' (hlim 4) ((hlim 2).const_mul _) (h.fourth_moment_le_second hA)

end BoundedMartingale

omit [InnerProductSpace ℝ H] in


theorem second_moment_le_first [IsFiniteMeasure μ] {Y : Ω → H} (hY : MemLp Y 4 μ) {κ l : ℝ}
    (hl : 0 < l) (hκ : 2 * κ ≤ l ^ 2) (h : ∫ ω, ‖Y ω‖ ^ 4 ∂μ ≤ κ * ∫ ω, ‖Y ω‖ ^ 2 ∂μ) :
    ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ 2 * l * ∫ ω, ‖Y ω‖ ∂μ := by
  have h1 : Integrable (fun ω => ‖Y ω‖) μ := (hY.integrable (by norm_num)).norm
  have h2 : Integrable (fun ω => ‖Y ω‖ ^ 2) μ :=
    (hY.mono_exponent (p := 2) (by norm_num)).norm.integrable_sq
  have h4 : Integrable (fun ω => ‖Y ω‖ ^ 4) μ := by
    simpa using hY.integrable_norm_pow (p := 4) (by norm_num)
  have h5 : ∫ ω, l ^ 2 * ‖Y ω‖ ^ 2 ∂μ ≤ ∫ ω, (l ^ 3 * ‖Y ω‖ + ‖Y ω‖ ^ 4) ∂μ := by
    refine integral_mono (h2.const_mul _) ((h1.const_mul _).add h4) fun ω => ?_
    have h6 := norm_nonneg (Y ω)
    simp only
    rcases le_total ‖Y ω‖ l with h7 | h7
    · nlinarith [mul_nonneg (mul_nonneg (sq_nonneg l) h6) (sub_nonneg.2 h7),
        pow_nonneg h6 4]
    · nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ‖Y ω‖) (sub_nonneg.2 h7))
        (add_nonneg hl.le h6), mul_nonneg (pow_nonneg hl.le 3) h6]
  rw [integral_const_mul, integral_add (h1.const_mul _) h4, integral_const_mul] at h5
  have h8 : 0 ≤ ∫ ω, ‖Y ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h9 : l ^ 2 * ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ l ^ 2 * (2 * l * ∫ ω, ‖Y ω‖ ∂μ) := by
    nlinarith [mul_le_mul_of_nonneg_right hκ h8]
  exact le_of_mul_le_mul_left h9 (by positivity)

end Martingale

namespace HarmonicRule

open ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

include ha in
 
theorem ae_norm_terminalFeature_le (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) (n : ℕ)
    (x : Fin n → E) :
    ∀ᵐ y ∂(continuation (R.future n) x), ‖R.terminalFeature Φ n x y‖ ≤ B := by
  have hi : Integrable Φ (R.opinion n x) :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  filter_upwards [R.tendsto_terminalFeature ha n x hΦ hi] with y hy
  refine le_of_tendsto hy.norm (Eventually.of_forall fun k => ?_)
  simpa using norm_integral_le_of_norm_le_const (μ := R.future n k (withStart x k y))
    (ae_of_all _ hb)

include ha in


theorem terminal_fourth_le_second (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) {n : ℕ}
    (hn : 0 < n) (x : Fin n → E) :
    ∫ y, ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂(R.opinion n x)‖ ^ 4
        ∂(continuation (R.future n) x) ≤
      44 * B ^ 2 / n * ∫ y, ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂(R.opinion n x)‖ ^ 2
        ∂(continuation (R.future n) x) := by
  have hi : MemLp Φ 2 (R.opinion n x) := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hb)
  have hb' (p : Measure E) [IsProbabilityMeasure p] : ‖∫ y, Φ y ∂p‖ ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (ae_of_all p hb)
  obtain ⟨hm, hA, -⟩ := R.jointLaw_bounded_increments ha n x hΦ hb
  obtain ⟨-, ht, -⟩ := R.jointLaw_hilbert ha n x hΦ hi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hC (k : ℕ) : ∀ᵐ ω ∂R.jointLaw ha n x, ‖√(n : ℝ) •
      ((∫ y, Φ y ∂forecasts n (R.future n) (n + k) ω) - ∫ y, Φ y ∂(R.opinion n x))‖ ≤
        √(n : ℝ) * (B + B) := by
    refine ae_of_all _ fun ω => ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hb' _) (hb' _)))
      (Real.sqrt_nonneg _)
  have h1 := hm.limit_fourth_le_second hA hC
    (ht.mono fun ω hω => (hω.sub_const (∫ y, Φ y ∂(R.opinion n x))).const_smul (√(n : ℝ)))
  have hτ := (R.stronglyMeasurable_terminalFeature hΦ n x).sub
    (stronglyMeasurable_const (b := ∫ y, Φ y ∂(R.opinion n x)))
  have h2 (p : ℕ) : ∫ y, ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂(R.opinion n x)‖ ^ p
      ∂(continuation (R.future n) x) = ∫ ω, ‖(R.jointLaw ha n x)[fun ω => ∫ y, Φ y
        ∂initialMeasure (Fin n → E) E ω | ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k] ω -
          ∫ z, Φ z ∂(R.opinion n x)‖ ^ p ∂(R.jointLaw ha n x) := by
    have h5 : AEStronglyMeasurable (fun y => ‖R.terminalFeature Φ n x y -
        ∫ z, Φ z ∂(R.opinion n x)‖ ^ p) ((R.jointLaw ha n x).map observations) :=
      (hτ.norm.pow p).aestronglyMeasurable
    rw [← R.jointLaw_observations ha n x, integral_map measurable_observations.aemeasurable h5]
    refine integral_congr_ae ?_
    filter_upwards [R.terminalFeature_eq_joint ha n x hΦ hi] with ω hω
    simp only [← hω, Function.comp_apply]
  have h3 : √(n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hn'.le]
  simp only [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), h3,
    Real.sq_sqrt hn'.le, integral_const_mul] at h1
  rw [h2 4, h2 2, div_mul_eq_mul_div, le_div_iff₀ hn']
  refine le_of_mul_le_mul_left ?_ hn'
  linarith

include ha in


theorem terminal_second_le_first (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) {n : ℕ}
    (hn : 0 < n) (x : Fin n → E) {l : ℝ} (hl : 0 < l) (h : 88 * B ^ 2 ≤ l ^ 2 * n) :
    ∫ y, ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂(R.opinion n x)‖ ^ 2
        ∂(continuation (R.future n) x) ≤
      2 * l * ∫ y, ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂(R.opinion n x)‖
        ∂(continuation (R.future n) x) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ := (R.stronglyMeasurable_terminalFeature hΦ n x).sub
    (stronglyMeasurable_const (b := ∫ y, Φ y ∂(R.opinion n x)))
  refine second_moment_le_first (κ := 44 * B ^ 2 / n) ?_ hl ?_
    (R.terminal_fourth_le_second ha hΦ hb hn x)
  · refine MemLp.of_bound hτ.aestronglyMeasurable (B + ‖∫ y, Φ y ∂(R.opinion n x)‖) ?_
    filter_upwards [R.ae_norm_terminalFeature_le ha hΦ hb n x] with y hy
    exact (norm_sub_le _ _).trans (add_le_add_left hy _)
  · rw [← mul_div_assoc, div_le_iff₀ hn']
    linarith

end HarmonicRule

end CovarianceLoss.GaussianInterval
