import CovarianceLoss.GaussianInterval.CeilingConditions









namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

 
theorem integral_abs_le_sqrt {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∫ ω, |X ω| ∂μ ≤ √(∫ ω, X ω ^ 2 ∂μ) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := variance_nonneg |X| μ
  rw [variance_eq_sub hX.abs] at h
  simpa [sq_abs] using h

 
theorem tendsto_measure_abs_ge {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ n, Integrable (X n) μ)
    (h : Tendsto (fun n => ∫ ω, |X n ω| ∂μ) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => μ {ω | η ≤ |X n ω|}) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ENNReal.ofReal (η⁻¹ * ∫ ω, |X n ω| ∂μ)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (h.const_mul η⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => abs_nonneg (X n ω))
    (hX n).abs η
  beta_reduce
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hη).2 h2)

variable {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}
  {B : ℝ}

 
theorem integral_sq_weightedSum (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (c : ℕ → ℝ) (n : ℕ) :
    ∫ ω, (∑ i ∈ range n, c i * (f (ω i) - ∫ y, f y ∂P)) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P) = Var[f; P] * ∑ i ∈ range n, c i ^ 2 := by
  set r := ∫ y, f y ∂P with hr
  have hL := memLp_two_of_abs_le (q := P) hf hB
  have hi : Integrable f P := hL.integrable one_le_two
  have hm (i : Fin n) : Measurable fun y => c i * (f y - r) := (hf.sub_const r).const_mul _
  have hg (i : Fin n) : MemLp (fun y => c i * (f y - r)) 2 P :=
    (hL.sub (memLp_const r)).const_mul (c i)
  have hsum : Measurable fun x : Fin n → E => ∑ i : Fin n, c i * (f (x i) - r) :=
    Finset.measurable_fun_sum _ fun i _ => (hm i).comp (measurable_pi_apply i)
  have h1 : ∫ ω, (∑ i ∈ range n, c i * (f (ω i) - r)) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) =
      ∫ x, (∑ i : Fin n, c i * (f (x i) - r)) ^ 2 ∂(Measure.pi fun _ : Fin n => P) := by
    rw [← map_samplePrefix P n, integral_map (measurable_samplePrefix n).aemeasurable
      (hsum.pow_const 2).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [Finset.sum_range]
    rfl
  have h2 := variance_sum_pi (μ := fun _ : Fin n => P) (X := fun i y => c i * (f y - r)) hg
  have h3 : (∑ i : Fin n, fun x : Fin n → E => c i * (f (x i) - r)) =
      fun x => ∑ i : Fin n, c i * (f (x i) - r) := by
    funext x
    rw [Finset.sum_apply]
  have h4 : ∫ x : Fin n → E, ∑ i : Fin n, c i * (f (x i) - r) ∂(Measure.pi fun _ => P) = 0 := by
    have h5 (i : Fin n) : Integrable (fun x : Fin n → E => c i * (f (x i) - r))
        (Measure.pi fun _ => P) :=
      ((hg i).comp_measurePreserving (measurePreserving_eval _ i)).integrable one_le_two
    rw [integral_finsetSum _ fun i _ => h5 i]
    refine sum_eq_zero fun i _ => ?_
    rw [integral_comp_eval (μ := fun _ : Fin n => P) (f := fun y => c i * (f y - r))
      (hm i).aestronglyMeasurable, integral_const_mul, integral_sub hi (integrable_const r),
      integral_const, probReal_univ, one_smul, ← hr, sub_self, mul_zero]
  rw [h3, variance_of_integral_eq_zero hsum.aemeasurable h4] at h2
  rw [h1, h2, Finset.sum_range, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [variance_const_mul, variance_sub_const hf.aestronglyMeasurable, mul_comm]

 
theorem integral_abs_weightedSum_le (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (c : ℕ → ℝ)
    (n : ℕ) :
    Integrable (fun ω : ℕ → E => ∑ i ∈ range n, c i * (f (ω i) - ∫ y, f y ∂P))
      (Measure.infinitePi fun _ : ℕ => P) ∧
    ∫ ω, |∑ i ∈ range n, c i * (f (ω i) - ∫ y, f y ∂P)| ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      √Var[f; P] * √(∑ i ∈ range n, c i ^ 2) := by
  have hL : MemLp (fun ω : ℕ → E => ∑ i ∈ range n, c i * (f (ω i) - ∫ y, f y ∂P)) 2
      (Measure.infinitePi fun _ : ℕ => P) := by
    refine memLp_finsetSum _ fun i _ => ?_
    exact ((((memLp_two_of_abs_le (q := P) hf hB).sub (memLp_const _)).const_mul
      (c i)).comp_measurePreserving (measurePreserving_eval_infinitePi _ i))
  refine ⟨hL.integrable one_le_two, (integral_abs_le_sqrt hL).trans_eq ?_⟩
  rw [integral_sq_weightedSum hf hB, Real.sqrt_mul (variance_nonneg _ _)]

 
theorem integral_abs_empMean_sub_le (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (n : ℕ) :
    Integrable (fun ω : ℕ → E => √n * (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P))
      (Measure.infinitePi fun _ : ℕ => P) ∧
    ∫ ω, |√n * (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P)|
      ∂(Measure.infinitePi fun _ : ℕ => P) ≤ √Var[f; P] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h5 : (√(n : ℝ))⁻¹ * n = √n := by rw [inv_mul_eq_div, Real.div_sqrt]
  have h6 : √(n : ℝ) * (n : ℝ)⁻¹ = (√n)⁻¹ := by rw [mul_inv_eq_iff_eq_mul₀ hn0.ne', h5]
  have h1 (ω : ℕ → E) : √n * (empMean f n (samplePrefix n ω) - ∫ y, f y ∂P) =
      ∑ i ∈ range n, (√(n : ℝ))⁻¹ * (f (ω i) - ∫ y, f y ∂P) := by
    have h2 : empMean f n (samplePrefix n ω) = (n : ℝ)⁻¹ * ∑ i ∈ range n, f (ω i) := by
      rw [empMean, Finset.sum_range]
      rfl
    rw [h2, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub, mul_sub,
      ← mul_assoc, ← mul_assoc, h5, h6]
  simp only [h1]
  have h3 := integral_abs_weightedSum_le (P := P) hf hB (fun _ => (√(n : ℝ))⁻¹) n
  have h4 : ∑ i ∈ range n, (√(n : ℝ))⁻¹ ^ 2 = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, inv_pow, Real.sq_sqrt hn0.le,
      mul_inv_cancel₀ hn0.ne']
  rwa [h4, Real.sqrt_one, mul_one] at h3

end CovarianceLoss.Intervention
