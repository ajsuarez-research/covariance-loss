import CovarianceLoss.SpectralCollapse.CredibleBall
import CovarianceLoss.SpectralCollapse.PersistentRule











namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.GaussianInterval
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped Topology

universe u

section Tail

 
theorem hasSum_inv_mul_inv_succ {b : ℝ} (hb : 0 < b) :
    HasSum (fun i : ℕ => (b + i)⁻¹ * (b + i + 1)⁻¹) b⁻¹ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i => by positivity]
  have h1 (n : ℕ) : ∑ i ∈ range n, (b + i)⁻¹ * (b + i + 1)⁻¹ = b⁻¹ - (b + n)⁻¹ := by
    have h2 (i : ℕ) : (b + i)⁻¹ * (b + i + 1)⁻¹ = (b + i)⁻¹ - (b + (i + 1 : ℕ))⁻¹ := by
      push_cast
      have h3 : b + (i : ℝ) ≠ 0 := by positivity
      have h4 : b + ((i : ℝ) + 1) ≠ 0 := by positivity
      have h5 : b + (i : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [sum_congr rfl fun i _ => h2 i, sum_range_sub' fun i : ℕ => (b + (i : ℝ))⁻¹]
    simp
  simp only [h1]
  have h2 : Tendsto (fun n : ℕ => (b + (n : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  simpa using h2.const_sub b⁻¹

 
theorem tsum_inv_sq_bounds {b : ℝ} (hb : 0 < b) :
    Summable (fun i : ℕ => ((b + i + 1) ^ 2)⁻¹) ∧
      (b + 1)⁻¹ ≤ ∑' i : ℕ, ((b + i + 1) ^ 2)⁻¹ ∧ ∑' i : ℕ, ((b + i + 1) ^ 2)⁻¹ ≤ b⁻¹ := by
  have h1 := hasSum_inv_mul_inv_succ hb
  have h2 := hasSum_inv_mul_inv_succ (b := b + 1) (by linarith)
  have hle (i : ℕ) : ((b + i + 1) ^ 2)⁻¹ ≤ (b + i)⁻¹ * (b + i + 1)⁻¹ := by
    rw [sq, mul_inv]
    have h3 : (0 : ℝ) < b + i := by positivity
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h3 (by linarith)) (by positivity)
  have hge (i : ℕ) : (b + 1 + i)⁻¹ * (b + 1 + i + 1)⁻¹ ≤ ((b + i + 1) ^ 2)⁻¹ := by
    have h3 : (0 : ℝ) < b + i + 1 := by positivity
    have h4 : b + 1 + (i : ℝ) = b + i + 1 := by ring
    rw [sq, mul_inv, h4]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h3 (by linarith)) (by positivity)
  have hs : Summable fun i : ℕ => ((b + i + 1) ^ 2)⁻¹ :=
    Summable.of_nonneg_of_le (fun i => by positivity) hle h1.summable
  refine ⟨hs, ?_, ?_⟩
  · rw [← h2.tsum_eq]
    exact h2.summable.tsum_le_tsum hge hs
  · rw [← h1.tsum_eq]
    exact hs.tsum_le_tsum hle h1.summable

end Tail

section Moment

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

 
theorem mul_integral_norm_sq_terminal_le (ha : 0 < a) (hΦ : StronglyMeasurable Φ) {B : ℝ}
    (hB : ∀ x, ‖Φ x‖ ≤ B) (n : ℕ) (x : Fin n → E) :
    n * ∫ y, ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖ ^ 2
        ∂(continuation (R.future n) x) ≤ n / (a + n + 1) * B ^ 2 := by
  have hi : MemLp Φ 2 (R.opinion n x) := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 := R.integral_norm_sq_terminalFeature ha hΦ n x hi
  simp only [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt n.cast_nonneg, integral_const_mul] at h1
  rw [h1]
  have h2 := R.featureLoss_nonneg ha hΦ n x hi
  have h3 := HarmonicRule.featureVariance_le_sq (q := R.opinion n x) hB
  have h4 : 0 ≤ (n : ℝ) / (a + n + 1) := by positivity
  nlinarith

 
theorem mul_integral_norm_sq_terminal_le_tsum (ha : 0 < a) (hΦ : StronglyMeasurable Φ) {B : ℝ}
    (hB : ∀ x, ‖Φ x‖ ≤ B) (n : ℕ) (x : Fin n → E) :
    n * ∫ y, ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖ ^ 2
        ∂(continuation (R.future n) x) ≤
      4 * B ^ 2 * (n * ∑' i : ℕ, ((a + (n + i : ℕ) + 1) ^ 2)⁻¹) ∧
    4 * B ^ 2 * (n * ∑' i : ℕ, ((a + (n + i : ℕ) + 1) ^ 2)⁻¹) ≤ 4 * B ^ 2 := by
  have hb : (0 : ℝ) < a + n := by positivity
  have hsum : ∑' i : ℕ, ((a + (n + i : ℕ) + 1) ^ 2)⁻¹ = ∑' i : ℕ, ((a + n + i + 1) ^ 2)⁻¹ :=
    tsum_congr fun i => by rw [Nat.cast_add, ← add_assoc]
  obtain ⟨-, h1, h2⟩ := tsum_inv_sq_bounds hb
  rw [hsum]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h3 := mul_le_mul_of_nonneg_left h1 hn
  have h4 := mul_le_mul_of_nonneg_left h2 hn
  have h5 : (n : ℝ) * (a + n)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hb]
    linarith
  constructor
  · refine (mul_integral_norm_sq_terminal_le R ha hΦ hB n x).trans ?_
    rw [div_eq_mul_inv]
    have h6 : 0 ≤ (n : ℝ) * (a + n + 1)⁻¹ := by positivity
    nlinarith [sq_nonneg B, mul_nonneg (sq_nonneg B) (h6.trans h3)]
  · nlinarith [sq_nonneg B]



theorem sqrt_mul_credibleRadius_le_sqrt (ha : 0 < a) (hΦ : StronglyMeasurable Φ) {B : ℝ}
    (hB0 : 0 < B) (hB : ∀ x, ‖Φ x‖ ≤ B) {α : ℝ} (hα : 0 < α) (n : ℕ) (x : Fin n → E) :
    √n * R.credibleRadius Φ α n x ≤ √(4 * B ^ 2 / α) := by
  refine (R.sqrt_mul_credibleRadius_le ha hΦ hB0 hB hα n x).trans ?_
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, Real.sq_sqrt hα.le]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg B]) hα.le

end Moment

end CovarianceLoss.SpectralCollapse
