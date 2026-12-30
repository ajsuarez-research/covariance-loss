import CovarianceLoss.ChungLimit.UnitSlope
import CovarianceLoss.FabianLimit.Applications

























namespace CovarianceLoss.ChungLimit

open MeasureTheory ProbabilityTheory Filter CovarianceLoss.SpectralCollapse
open CovarianceLoss.GaussianInterval CovarianceLoss.FabianLimit
open scoped Topology ENNReal NNReal

universe u

section Scale

 
theorem sqrt_succ_sub_sqrt_le (n : ℕ) : √((n : ℝ) + 1) - √(n : ℝ) ≤ (√((n : ℝ) + 1))⁻¹ := by
  have h1 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h2 : √(n : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have h3 : √((n : ℝ) + 1) * √((n : ℝ) + 1) = n + 1 := Real.mul_self_sqrt (by positivity)
  have h4 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  rw [← one_div, le_div_iff₀ h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (n : ℝ))]

 
theorem tendsto_inv_sqrt_succ : Tendsto (fun n : ℕ => (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))

 
theorem sqrt_succ_le_two_mul_sqrt {n : ℕ} (hn : 1 ≤ n) : √((n : ℝ) + 1) ≤ 2 * √(n : ℝ) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

end Scale

section Coupling

variable {a g B x₀ : ℝ}





theorem exists_abs_sqrt_mul_sub_le (ha : 0 ≤ a) (hg : 1 / 2 < g) (hga : g ≤ a + 1)
    (hx : |x₀| ≤ B) (z₀ : ℝ) {c : ℝ} (hc : |c| ≤ B) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ y : ℕ → ℝ, (∀ i, |y i| ≤ B) → ∀ n : ℕ, 1 ≤ n →
      |√(n : ℝ) * (recursion (fun i => g / (a + i + 1)) x₀ y n - c) -
        √((n : ℝ) + 1) * (recursion (fun i => g / (i + 1)) z₀ y n - c)| ≤ ε n := by
  have hg0 : 0 < g := by linarith
  obtain ⟨ε, hε, h⟩ := exists_sqrt_gain_coupling (z₀ := z₀) ha hg hga hx
  have hlim := (hε.const_mul 2).add (tendsto_inv_sqrt_succ.const_mul (2 * B))
  rw [mul_zero, mul_zero, add_zero] at hlim
  refine ⟨_, hlim, fun y hy n hn => ?_⟩
  have hsteps (i : ℕ) : 0 ≤ g / (a + i + 1) ∧ g / (a + i + 1) ≤ 1 :=
    ⟨div_nonneg hg0.le (by positivity),
      (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) i])⟩
  have h1 := h y hy n
  have h2 : |recursion (fun i => g / (a + i + 1)) x₀ y n| ≤ B := abs_recursion_le hsteps hx hy n
  set S := recursion (fun i => g / (a + i + 1)) x₀ y n with hS
  set U := recursion (fun i => g / (i + 1)) z₀ y n with hU
  have h3 : |S - c| ≤ 2 * B := by
    have h4 : |S - c| ≤ |S| + |c| := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    linarith
  have h5 : 0 ≤ √((n : ℝ) + 1) - √(n : ℝ) := sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith))
  have h6 : √(n : ℝ) * (S - c) - √((n : ℝ) + 1) * (U - c) =
      √((n : ℝ) + 1) * (S - U) + -((√((n : ℝ) + 1) - √(n : ℝ)) * (S - c)) := by ring
  rw [h6]
  calc |√((n : ℝ) + 1) * (S - U) + -((√((n : ℝ) + 1) - √(n : ℝ)) * (S - c))|
      ≤ |√((n : ℝ) + 1) * (S - U)| + |-((√((n : ℝ) + 1) - √(n : ℝ)) * (S - c))| :=
        abs_add_le _ _
    _ = √((n : ℝ) + 1) * |S - U| + (√((n : ℝ) + 1) - √(n : ℝ)) * |S - c| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h5]
    _ ≤ 2 * √(n : ℝ) * |S - U| + (√((n : ℝ) + 1))⁻¹ * (2 * B) :=
        add_le_add (mul_le_mul_of_nonneg_right (sqrt_succ_le_two_mul_sqrt hn) (abs_nonneg _))
          (mul_le_mul (sqrt_succ_sub_sqrt_le n) h3 (abs_nonneg _) (by positivity))
    _ ≤ 2 * ε n + 2 * B * (√((n : ℝ) + 1))⁻¹ := by linarith

end Coupling

section Squares

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
  {C ε : ℝ}

 
theorem abs_integral_sq_sub_integral_sq_le (hX : Measurable X) (hY : Measurable Y)
    (hC : ∀ ω, |X ω| ≤ C) (hε : ∀ ω, |X ω - Y ω| ≤ ε) (hε0 : 0 ≤ ε) :
    |∫ ω, X ω ^ 2 ∂μ - ∫ ω, Y ω ^ 2 ∂μ| ≤ ε ^ 2 + ε * (1 + ∫ ω, Y ω ^ 2 ∂μ) := by
  have hYb (ω : Ω) : |Y ω| ≤ C + ε := by
    have h1 : Y ω = X ω + -(X ω - Y ω) := by ring
    rw [h1]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (hC ω) (hε ω))
  have hXi : Integrable (fun ω => X ω ^ 2) μ :=
    (integrable_const (C ^ 2)).mono' (hX.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2)
  have hYi : Integrable (fun ω => Y ω ^ 2) μ :=
    (integrable_const ((C + ε) ^ 2)).mono' (hY.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hYb ω) 2)
  have hpt (ω : Ω) : |X ω ^ 2 - Y ω ^ 2| ≤ ε ^ 2 + ε * (1 + Y ω ^ 2) := by
    have h1 : X ω ^ 2 - Y ω ^ 2 = (X ω - Y ω) ^ 2 + 2 * (X ω - Y ω) * Y ω := by ring
    have h2 : |(X ω - Y ω) ^ 2 + 2 * (X ω - Y ω) * Y ω| ≤
        |X ω - Y ω| ^ 2 + 2 * |X ω - Y ω| * |Y ω| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_pow, abs_mul, abs_mul, abs_two]
    have h3 : 2 * |Y ω| ≤ 1 + Y ω ^ 2 := by nlinarith [sq_nonneg (|Y ω| - 1), sq_abs (Y ω)]
    have h4 : |X ω - Y ω| ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hε ω) 2
    have h5 := mul_le_mul_of_nonneg_right (hε ω) (abs_nonneg (Y ω))
    have h6 := mul_le_mul_of_nonneg_left h3 hε0
    rw [h1]
    linarith
  have hsum : ∫ ω, (1 + Y ω ^ 2) ∂μ = 1 + ∫ ω, Y ω ^ 2 ∂μ := by
    rw [integral_add (integrable_const _) hYi]
    simp
  have hmul : Integrable (fun ω => ε * (1 + Y ω ^ 2)) μ :=
    ((integrable_const (1 : ℝ)).add hYi).const_mul ε
  calc |∫ ω, X ω ^ 2 ∂μ - ∫ ω, Y ω ^ 2 ∂μ| = |∫ ω, (X ω ^ 2 - Y ω ^ 2) ∂μ| := by
        rw [integral_sub hXi hYi]
    _ ≤ ∫ ω, |X ω ^ 2 - Y ω ^ 2| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (ε ^ 2 + ε * (1 + Y ω ^ 2)) ∂μ :=
        integral_mono (hXi.sub hYi).abs ((integrable_const _).add hmul) hpt
    _ = ε ^ 2 + ε * (1 + ∫ ω, Y ω ^ 2 ∂μ) := by
        rw [integral_add (integrable_const _) hmul, integral_const_mul, hsum]
        simp

end Squares

section Limits

variable {E : Type u} [MeasurableSpace E] {f : E → ℝ} {a g B x₀ : ℝ}

variable (P : Measure E) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in


theorem integral_sq_mul_eq_variance (hf : Measurable f) (g : ℝ) :
    (∫ z, (f z - ∫ z', f z' ∂P) ^ 2 ∂P) * g ^ 2 / (2 * g - 1) =
      g ^ 2 * Var[f; P] / (2 * g - 1) := by
  rw [variance_eq_integral hf.aemeasurable]
  ring






theorem tendstoInDistribution_recursion_of_chung (ha : 0 ≤ a) (hg : 1 / 2 < g) (hga : g ≤ a + 1)
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hx : |x₀| ≤ B) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √n *
        (recursion (fun i => g / (a + i + 1)) x₀ (fun i => f (ω i)) n - ∫ y, f y ∂P)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => P)
        (gaussianReal 0 (g ^ 2 * Var[f; P] / (2 * g - 1)).toNNReal) := by
  have hm : ∀ p : ℕ, MemLp f p P := fun p => MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB z)
  have h1 := tendstoInDistribution_unshifted P hg hf hm 0 (Z := id)
    (P' := gaussianReal 0 (g ^ 2 * Var[f; P] / (2 * g - 1)).toNNReal)
    (by rw [integral_sq_mul_eq_variance P hf g]; exact HasLaw.id)
  obtain ⟨ε, hε, h⟩ := exists_abs_sqrt_mul_sub_le ha hg hga hx 0
    (StepWeights.abs_integral_le_of_bound (q := P) hB)
  have hmeas (n : ℕ) : Measurable fun ω : ℕ → E => √(n : ℝ) *
      (recursion (fun i => g / (a + i + 1)) x₀ (fun i => f (ω i)) n - ∫ y, f y ∂P) :=
    ((measurable_recursion _ x₀ hf n).sub_const _).const_mul _
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ fun n => (hmeas n).aemeasurable
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) (Eventually.of_forall fun ω => ?_)
  · exact ((hmeas n).sub
      (((measurable_unshifted g 0 hf n).sub_const _).const_mul _)).aestronglyMeasurable
  · refine squeeze_zero_norm' ?_ hε
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact h (fun i => f (ω i)) (fun i => hB _) n hn



theorem tendsto_second_moment_recursion_of_chung (ha : 0 ≤ a) (hg : 1 / 2 < g)
    (hga : g ≤ a + 1) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hx : |x₀| ≤ B) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (recursion (fun i => g / (a + i + 1)) x₀
        (fun i => f (ω i)) n - ∫ y, f y ∂P) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
      (𝓝 (g ^ 2 * Var[f; P] / (2 * g - 1))) := by
  have hg0 : 0 < g := by linarith
  have hm : ∀ p : ℕ, MemLp f p P := fun p => MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB z)
  have hU := tendsto_second_moment_unshifted P hg hf hm 0
  rw [integral_sq_mul_eq_variance P hf g] at hU
  obtain ⟨ε, hε, h⟩ := exists_sqrt_gain_coupling (z₀ := (0 : ℝ)) ha hg hga hx
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hx
  have hε0 (n : ℕ) : 0 ≤ ε n :=
    (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)).trans
      (h (fun _ => 0) (fun _ => by rw [abs_zero]; exact hB0) n)
  have hc : |∫ y, f y ∂P| ≤ B := StepWeights.abs_integral_le_of_bound hB
  have hsteps (i : ℕ) : 0 ≤ g / (a + i + 1) ∧ g / (a + i + 1) ≤ 1 :=
    ⟨div_nonneg hg0.le (by positivity),
      (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) i])⟩
  have key (n : ℕ) : |(n : ℝ) * ∫ ω, (recursion (fun i => g / (a + i + 1)) x₀
        (fun i => f (ω i)) n - ∫ y, f y ∂P) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) -
      (n : ℝ) * ∫ ω, (unshifted g 0 f n ω - ∫ y, f y ∂P) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P)| ≤
      ε n ^ 2 + ε n * (1 + (n : ℝ) * ∫ ω, (unshifted g 0 f n ω - ∫ y, f y ∂P) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P)) := by
    have hXb (ω : ℕ → E) : |√(n : ℝ) * (recursion (fun i => g / (a + i + 1)) x₀
        (fun i => f (ω i)) n - ∫ y, f y ∂P)| ≤ √(n : ℝ) * (2 * B) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have h2 : |recursion (fun i => g / (a + i + 1)) x₀ (fun i => f (ω i)) n| ≤ B :=
        abs_recursion_le hsteps hx (fun i => hB _) n
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      linarith
    have hd (ω : ℕ → E) : |√(n : ℝ) * (recursion (fun i => g / (a + i + 1)) x₀
        (fun i => f (ω i)) n - ∫ y, f y ∂P) -
          √(n : ℝ) * (unshifted g 0 f n ω - ∫ y, f y ∂P)| ≤ ε n := by
      rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact h (fun i => f (ω i)) (fun i => hB _) n
    have h1 := abs_integral_sq_sub_integral_sq_le (μ := Measure.infinitePi fun _ : ℕ => P)
      (((measurable_recursion _ x₀ hf n).sub_const _).const_mul _)
      (((measurable_unshifted g 0 hf n).sub_const _).const_mul _) hXb hd (hε0 n)
    have h2 (t : ℝ) : (√(n : ℝ) * t) ^ 2 = (n : ℝ) * t ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp only [h2, integral_const_mul] at h1
    exact h1
  have hbound : Tendsto (fun n : ℕ => ε n ^ 2 + ε n * (1 + (n : ℝ) *
      ∫ ω, (unshifted g 0 f n ω - ∫ y, f y ∂P) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)))
      atTop (𝓝 0) := by
    have h1 := (hε.pow 2).add (hε.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.add hU))
    simpa using h1
  have hdiff : Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (recursion (fun i => g / (a + i + 1)) x₀
        (fun i => f (ω i)) n - ∫ y, f y ∂P) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) -
      (n : ℝ) * ∫ ω, (unshifted g 0 f n ω - ∫ y, f y ∂P) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact key n) hbound
  have hsum := hU.add hdiff
  rw [add_zero] at hsum
  refine hsum.congr fun n => ?_
  ring

variable {P}



theorem sampleMean_eq_gain_recursion (w : StepWeights) (Q₀ : Measure E) [IsProbabilityMeasure Q₀]
    (hw : ∀ i, w i = g / (a + i + 1)) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (n : ℕ)
    (ω : ℕ → E) : w.sampleMean Q₀ f n ω =
      recursion (fun i => g / (a + i + 1)) (∫ z, f z ∂Q₀) (fun i => f (ω i)) n := by
  have hi : Integrable f Q₀ := (StepWeights.memLp_of_bound hf hB).integrable one_le_two
  have h2 : (w : ℕ → ℝ) = fun i : ℕ => g / (a + i + 1) := funext hw
  rw [StepWeights.sampleMean_eq_recursion w Q₀ hf hi, h2]



theorem tendstoInDistribution_sampleMean_of_chung (w : StepWeights) (Q₀ : Measure E)
    [IsProbabilityMeasure Q₀] (ha : 0 ≤ a) (hg : 1 / 2 < g) (hga : g ≤ a + 1)
    (hw : ∀ i, w i = g / (a + i + 1)) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
        √n * (w.sampleMean Q₀ f n ω - ∫ y, f y ∂P)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => P)
        (gaussianReal 0 (g ^ 2 * Var[f; P] / (2 * g - 1)).toNNReal) := by
  have h1 := tendstoInDistribution_recursion_of_chung P ha hg hga hf hB
    (StepWeights.abs_integral_le_of_bound (q := Q₀) hB)
  simp only [sampleMean_eq_gain_recursion w Q₀ hw hf hB]
  exact h1



theorem tendsto_second_moment_sampleMean_of_chung (w : StepWeights) (Q₀ : Measure E)
    [IsProbabilityMeasure Q₀] (ha : 0 ≤ a) (hg : 1 / 2 < g) (hga : g ≤ a + 1)
    (hw : ∀ i, w i = g / (a + i + 1)) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (w.sampleMean Q₀ f n ω - ∫ y, f y ∂P) ^ 2
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
      (𝓝 (g ^ 2 * Var[f; P] / (2 * g - 1))) := by
  have h1 := tendsto_second_moment_recursion_of_chung P ha hg hga hf hB
    (StepWeights.abs_integral_le_of_bound (q := Q₀) hB)
  simp only [sampleMean_eq_gain_recursion w Q₀ hw hf hB]
  exact h1

end Limits

end CovarianceLoss.ChungLimit
