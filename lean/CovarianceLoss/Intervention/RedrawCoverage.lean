import CovarianceLoss.GaussianInterval.DistinctDraws
import CovarianceLoss.Intervention.Redraw
import CovarianceLoss.Intervention.ShiftedCentering
import CovarianceLoss.Intervention.WeightedSum












namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

 
theorem tendsto_shift_bound {a : ℝ} (ha : 0 < a) {m : ℕ → ℝ} (hm0 : ∀ n, 0 ≤ m n)
    (hmn : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => √n * (K + s * √(m n)) / (a + n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => K * (√(n : ℝ))⁻¹ + s * √(m n / n)) atTop (𝓝 0) := by
    have h2 := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul K).add ((hmn.sqrt).const_mul s)
    simpa using h2
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ h1
  · have := hm0 n
    positivity
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hrr : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
  have h3 : √n * (K + s * √(m n)) / (a + n) ≤ √n * (K + s * √(m n)) / n :=
    div_le_div_of_nonneg_left (by positivity) hn0 (by linarith)
  refine h3.trans_eq ?_
  rw [Real.sqrt_div (hm0 n)]
  calc √n * (K + s * √(m n)) / n = √n * (K + s * √(m n)) / (√n * √n) := by rw [hrr]
    _ = K * (√(n : ℝ))⁻¹ + s * (√(m n) / √n) := by field_simp

section Redraw

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {Q₀ P : Measure E}
  [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P] [NullSingletonClass Q₀]
  [NullSingletonClass P] {f : E → ℝ} {B a : ℝ} {u : ℕ → ℝ}

omit [Nonempty E] in
 
theorem ae_redraw_centering (ha : 0 ≤ a) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ n : ℕ,
      (a + n) * (∫ y, f y ∂((redrawRule Q₀ ha h0 h1).opinion n (samplePrefix n ω)) -
        empMean f n (samplePrefix n ω)) =
      a * (∫ y, f y ∂Q₀ - empMean f n (samplePrefix n ω)) +
        (∫ y, f y ∂Q₀ - ∫ y, f y ∂P) * ∑ i ∈ range n, u i -
          ∑ i ∈ range n, u i * (f (ω i) - ∫ y, f y ∂P) := by
  filter_upwards [ae_injective_samplePrefix P] with ω hω n
  rw [redraw_centering Q₀ ha h0 h1 hf hB (∫ y, f y ∂P) (hω n),
    Finset.sum_range fun i => u i * (f (ω i) - ∫ y, f y ∂P)]
  rfl

omit [Nonempty E] in



theorem integral_abs_shift_le (ha : 0 < a) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (n : ℕ) :
    ∫ ω, |√n * (∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion n (samplePrefix n ω)) -
        empMean f n (samplePrefix n ω)) -
          (∫ y, f y ∂Q₀ - ∫ y, f y ∂P) * (√n * ∑ i ∈ range n, u i) / (a + n)|
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      √n * (2 * a * B + √Var[f; P] * √(∑ i ∈ range n, u i)) / (a + n) := by
  have hn : 0 < a + n := by positivity
  obtain ⟨hWi, hW⟩ := integral_abs_weightedSum_le (P := P) hf hB u n
  have hQ : |∫ y, f y ∂Q₀| ≤ B := abs_integral_le_of_abs_le (q := Q₀) hB
  have hemp (x : Fin n → E) : |empMean f n x| ≤ B :=
    abs_empMean_le ((abs_nonneg _).trans hQ) hB n x
  have hle : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      |√n * (∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion n (samplePrefix n ω)) -
        empMean f n (samplePrefix n ω)) -
          (∫ y, f y ∂Q₀ - ∫ y, f y ∂P) * (√n * ∑ i ∈ range n, u i) / (a + n)| ≤
        √n / (a + n) * (2 * a * B + |∑ i ∈ range n, u i * (f (ω i) - ∫ y, f y ∂P)|) := by
    filter_upwards [ae_redraw_centering (Q₀ := Q₀) (P := P) ha.le h0 h1 hf hB] with ω hω
    have h2 := hω n
    set D := ∫ y, f y ∂((redrawRule Q₀ ha.le h0 h1).opinion n (samplePrefix n ω)) -
      empMean f n (samplePrefix n ω)
    set W := ∑ i ∈ range n, u i * (f (ω i) - ∫ y, f y ∂P)
    set S := ∑ i ∈ range n, u i
    have h3 : √n * D - (∫ y, f y ∂Q₀ - ∫ y, f y ∂P) * (√n * S) / (a + n) =
        √n / (a + n) * (a * (∫ y, f y ∂Q₀ - empMean f n (samplePrefix n ω)) - W) := by
      rw [div_mul_eq_mul_div, eq_div_iff hn.ne', sub_mul, div_mul_cancel₀ _ hn.ne', mul_assoc,
        mul_comm D, h2]
      ring
    rw [h3, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √(n : ℝ) / (a + n))]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) (by positivity)
    rw [abs_mul, abs_of_pos ha]
    have h4 := (abs_sub (∫ y, f y ∂Q₀) (empMean f n (samplePrefix n ω))).trans
      (add_le_add hQ (hemp _))
    nlinarith
  have hg : Integrable (fun ω : ℕ → E => √n / (a + n) * (2 * a * B +
      |∑ i ∈ range n, u i * (f (ω i) - ∫ y, f y ∂P)|)) (Measure.infinitePi fun _ : ℕ => P) :=
    ((integrable_const _).add hWi.abs).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hg hle).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) hWi.abs, integral_const,
    probReal_univ, one_smul, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (hW.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))))
      (Real.sqrt_nonneg _)) hn.le
  exact sum_le_sum fun i _ => by nlinarith [h0 i, h1 i]

end Redraw

end CovarianceLoss.Intervention
