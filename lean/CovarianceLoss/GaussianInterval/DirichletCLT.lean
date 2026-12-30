import CovarianceLoss.GaussianInterval.GammaCLT











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet
open scoped ENNReal NNReal Topology

theorem integral_gammaMeasure0 {a : ℝ} (ha : 0 ≤ a) : ∫ x, x ∂(gammaMeasure0 a 1) = a := by
  have h := integral_pow_gammaMeasure0 ha 1
  simpa using h

theorem integral_sq_gammaMeasure0 {a : ℝ} (ha : 0 ≤ a) :
    ∫ x, x ^ 2 ∂(gammaMeasure0 a 1) = a * (a + 1) := by
  rw [integral_pow_gammaMeasure0 ha 2, ascPochhammer_succ_eval, ascPochhammer_one,
    Polynomial.eval_X, Nat.cast_one]

theorem memLp_two_gammaMeasure0 {a : ℝ} (ha : 0 ≤ a) :
    MemLp (fun x : ℝ => x) 2 (gammaMeasure0 a 1) := by
  refine (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 ?_
  rcases ha.eq_or_lt with h | h
  · subst h
    rw [gammaMeasure0, ite_eq_left rfl]
    exact integrable_dirac (by simp)
  · by_contra h1
    have h2 : ∫ x, x ^ 2 ∂(gammaMeasure0 a 1) = 0 := integral_undef h1
    rw [integral_sq_gammaMeasure0 ha] at h2
    have h3 : 0 < a * (a + 1) := by positivity
    exact h3.ne' h2

theorem variance_gammaMeasure0 {a : ℝ} (ha : 0 ≤ a) :
    Var[fun x : ℝ => x; gammaMeasure0 a 1] = a := by
  have := isProbabilityMeasure_gammaMeasure0 ha one_pos
  rw [variance_eq_sub (memLp_two_gammaMeasure0 ha), integral_gammaMeasure0 ha]
  simp only [Pi.pow_apply]
  rw [integral_sq_gammaMeasure0 ha]
  ring

variable {J : Type*} [Fintype J]

 
theorem lintegral_sq_gammaSum {α : J → ℝ} (hα : ∀ j, 0 ≤ α j) (β : J → ℝ) :
    ∫⁻ y, ENNReal.ofReal (gammaSum β α y ^ 2) ∂(gammaVectorMeasure α) =
      ENNReal.ofReal (∑ j, β j ^ 2 * α j) := by
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  have := isProbabilityMeasure_gammaVectorMeasure hα
  have h1 (j : J) : MemLp (fun x : ℝ => β j * (x - α j)) 2 (gammaMeasure0 (α j) 1) :=
    ((memLp_two_gammaMeasure0 (hα j)).sub (memLp_const _)).const_mul _
  have h2 (j : J) : Var[fun x : ℝ => β j * (x - α j); gammaMeasure0 (α j) 1] = β j ^ 2 * α j := by
    rw [variance_const_mul, variance_sub_const (by fun_prop), variance_gammaMeasure0 (hα j)]
  have h3 : gammaSum β α = ∑ j, fun y : J → ℝ => β j * (y j - α j) := by
    funext y
    rw [Finset.sum_apply, gammaSum]
  have hL (j : J) : MemLp (fun y : J → ℝ => β j * (y j - α j)) 2 (gammaVectorMeasure α) :=
    (h1 j).comp_measurePreserving (measurePreserving_eval (fun j => gammaMeasure0 (α j) 1) j)
  have h4 : MemLp (gammaSum β α) 2 (gammaVectorMeasure α) := by
    rw [h3]
    exact memLp_finsetSum' _ fun j _ => hL j
  have h5 : Var[gammaSum β α; gammaVectorMeasure α] = ∑ j, β j ^ 2 * α j := by
    rw [h3, gammaVectorMeasure]
    refine (variance_sum_pi (X := fun j (x : ℝ) => β j * (x - α j)) h1).trans ?_
    exact Finset.sum_congr rfl fun j _ => h2 j
  have h6 : ∫ y, gammaSum β α y ∂(gammaVectorMeasure α) = 0 := by
    simp only [gammaSum]
    rw [integral_finsetSum (f := fun j (y : J → ℝ) => β j * (y j - α j)) _
      fun j _ => (hL j).integrable one_le_two]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h7 : ∫ y, β j * (y j - α j) ∂(gammaVectorMeasure α) =
        ∫ x, β j * (x - α j) ∂(gammaMeasure0 (α j) 1) :=
      integral_comp_eval (μ := fun j => gammaMeasure0 (α j) 1) (i := j)
        (f := fun x : ℝ => β j * (x - α j)) (by fun_prop)
    rw [h7, integral_const_mul,
      integral_sub ((memLp_two_gammaMeasure0 (hα j)).integrable one_le_two) (integrable_const _),
      integral_gammaMeasure0 (hα j), integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  rw [variance_of_integral_eq_zero h4.aemeasurable h6] at h5
  rw [← h5, ofReal_integral_eq_lintegral_ofReal h4.integrable_sq
    (ae_of_all _ fun y => sq_nonneg _)]

 
theorem lintegral_sq_dirichletSum {α : J → ℝ} (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j)
    {b : J → ℝ} (h0 : ∑ j, b j * α j = 0) :
    ∫⁻ w, ENNReal.ofReal ((∑ j, b j * w j) ^ 2) ∂(gammaNormalizedLaw α) =
      ENNReal.ofReal ((∑ j, b j ^ 2 * α j) / ((∑ j, α j) * (∑ j, α j + 1))) := by
  have := isProbabilityMeasure_gammaVectorMeasure hα
  have := isProbabilityMeasure_gammaNormalizedLaw hα
  have := isProbabilityMeasure_gammaMeasure0 (a := gammaTotal α) hs.le one_pos
  set s : ℝ := ∑ j, α j with hsdef
  have hss : 0 < s * (s + 1) := by positivity
  have hmeas : Measurable fun p : ℝ × (J → ℝ) =>
      ENNReal.ofReal (p.1 ^ 2) * ENNReal.ofReal ((∑ j, b j * p.2 j) ^ 2) := by fun_prop
  have h1 : ∫⁻ p, ENNReal.ofReal (p.1 ^ 2) * ENNReal.ofReal ((∑ j, b j * p.2 j) ^ 2)
      ∂((gammaVectorMeasure α).map gammaJoint) = ENNReal.ofReal (∑ j, b j ^ 2 * α j) := by
    rw [lintegral_map hmeas measurable_gammaJoint, ← lintegral_sq_gammaSum hα b]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_gammaTotal_pos hα hs] with x hx
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    congr 2
    simp only [gammaJoint, gammaNormalized, gammaSum]
    rw [Finset.mul_sum]
    have h2 : ∑ j, b j * (x j - α j) = ∑ j, b j * x j - ∑ j, b j * α j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, h0, sub_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have h3 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(gammaMeasure0 (gammaTotal α) 1) =
      ENNReal.ofReal (s * (s + 1)) := by
    rw [← integral_sq_gammaMeasure0 (a := s) hs.le,
      ofReal_integral_eq_lintegral_ofReal (memLp_two_gammaMeasure0 (a := s) hs.le).integrable_sq
        (ae_of_all _ fun y => sq_nonneg _)]
    rfl
  have hg : Measurable fun w : J → ℝ => ENNReal.ofReal ((∑ j, b j * w j) ^ 2) := by fun_prop
  rw [gammaAggregation hα, lintegral_prod_mul (f := fun x : ℝ => ENNReal.ofReal (x ^ 2))
    (by fun_prop) hg.aemeasurable, h3] at h1
  rw [ENNReal.ofReal_div_of_pos hss, ← h1, mul_comm,
    ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hss).ne' ENNReal.ofReal_ne_top]

 
noncomputable def dirichletSumLaw (ρ : ℝ) (b α : J → ℝ) : Measure ℝ :=
  (gammaNormalizedLaw α).map fun w => ρ * ∑ j, b j * w j

theorem dirichletSumLaw_eq (ρ : ℝ) (b α : J → ℝ) : dirichletSumLaw ρ b α =
    (gammaVectorMeasure α).map fun y => ρ * ∑ j, b j * gammaNormalized y j := by
  have h1 : Measurable fun w : J → ℝ => ρ * ∑ j, b j * w j := by fun_prop
  rw [dirichletSumLaw, gammaNormalizedLaw, Measure.map_map h1 measurable_gammaNormalized]
  rfl



theorem lintegral_abs_ratio_sub_le {α : J → ℝ} (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j)
    {b : J → ℝ} (h0 : ∑ j, b j * α j = 0) (ρ : ℝ) :
    ∫⁻ y, ENNReal.ofReal |ρ * ∑ j, b j * gammaNormalized y j -
        gammaSum (fun j => ρ / (∑ j, α j) * b j) α y| ∂(gammaVectorMeasure α) ≤
      ENNReal.ofReal (ρ ^ 2 * ((∑ j, b j ^ 2 * α j) / ((∑ j, α j) * (∑ j, α j + 1)))) ^
          (1 / 2 : ℝ) * ENNReal.ofReal (∑ j, α j)⁻¹ ^ (1 / 2 : ℝ) := by
  set s : ℝ := ∑ j, α j with hsdef
  have hm : Measurable fun y : J → ℝ => ρ * ∑ j, b j * gammaNormalized y j := by
    have h1 : Measurable fun w : J → ℝ => ρ * ∑ j, b j * w j := by fun_prop
    exact h1.comp measurable_gammaNormalized
  have h1 : ∫⁻ y, ENNReal.ofReal |ρ * ∑ j, b j * gammaNormalized y j -
      gammaSum (fun j => ρ / s * b j) α y| ∂(gammaVectorMeasure α) =
      ∫⁻ y, ENNReal.ofReal |(ρ * ∑ j, b j * gammaNormalized y j) *
        gammaSum (fun _ => -s⁻¹) α y| ∂(gammaVectorMeasure α) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_gammaTotal_pos hα hs] with y hy
    congr 2
    have h2 : gammaSum (fun j => ρ / s * b j) α y =
        gammaTotal y / s * (ρ * ∑ j, b j * gammaNormalized y j) := by
      have h3 : gammaSum (fun j => ρ / s * b j) α y =
          ρ / s * (∑ j, b j * y j - ∑ j, b j * α j) := by
        rw [gammaSum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h4 : ∑ j, b j * y j = gammaTotal y * ∑ j, b j * gammaNormalized y j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [gammaNormalized]
        field_simp
      rw [h3, h0, sub_zero, h4]
      ring
    have h5 : gammaSum (fun _ => -s⁻¹) α y = 1 - gammaTotal y / s := by
      rw [gammaSum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← hsdef]
      change -s⁻¹ * (gammaTotal y - s) = _
      field_simp
      ring
    rw [h2, h5]
    ring
  rw [h1]
  refine (lintegral_abs_mul_le hm (measurable_gammaSum _ _)).trans (le_of_eq ?_)
  congr 2
  · have h2 : Measurable fun w : J → ℝ => ENNReal.ofReal ((∑ j, b j * w j) ^ 2) := by fun_prop
    simp only [mul_pow, ENNReal.ofReal_mul (sq_nonneg ρ)]
    refine (lintegral_const_mul (ENNReal.ofReal (ρ ^ 2))
      (h2.comp measurable_gammaNormalized)).trans ?_
    rw [← lintegral_sq_dirichletSum hα hs h0, gammaNormalizedLaw,
      lintegral_map h2 measurable_gammaNormalized]
    rfl
  · rw [lintegral_sq_gammaSum hα]
    congr 1
    rw [← Finset.mul_sum, ← hsdef]
    field_simp



theorem tendsto_wassersteinTwo_dirichletSumLaw {α b : ℕ → J → ℝ} {ρ s : ℕ → ℝ} {C : ℝ} {v : ℝ≥0}
    (hα : ∀ n j, 0 ≤ α n j) (hsum : ∀ n, ∑ j, α n j = s n) (hs : ∀ n, 0 < s n)
    (hs1 : Tendsto s atTop atTop) (hρ : Tendsto (fun n => ρ n ^ 2 / s n) atTop (𝓝 1))
    (hC : ∀ n j, |b n j| ≤ C) (h0 : ∀ n, ∑ j, b n j * α n j = 0)
    (hv : Tendsto (fun n => ∑ j, b n j ^ 2 * (α n j / s n)) atTop (𝓝 (v : ℝ))) :
    Tendsto (fun n => wassersteinTwo (dirichletSumLaw (ρ n) (b n) (α n)) (gaussianReal 0 v)) atTop
      (𝓝 0) := by
  have hP (n : ℕ) := isProbabilityMeasure_gammaVectorMeasure (hα n)
  have hinv : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs1
  have hm (n : ℕ) : Measurable fun y : J → ℝ => ρ n * ∑ j, b n j * gammaNormalized y j := by
    have h1 : Measurable fun w : J → ℝ => ρ n * ∑ j, b n j * w j := by fun_prop
    exact h1.comp measurable_gammaNormalized
  have hβ (j : J) : Tendsto (fun n => ρ n / s n * b n j) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (ρ n / s n) ^ 2) atTop (𝓝 0) := by
      have h2 := hρ.mul hinv
      rw [one_mul] at h2
      refine h2.congr fun n => ?_
      have := (hs n).ne'
      field_simp
    have h3 : Tendsto (fun n => |ρ n / s n|) atTop (𝓝 0) := by
      have h4 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h4
      exact h4.congr fun n => Real.sqrt_sq_eq_abs _
    have h5 := h3.mul_const C
    rw [zero_mul] at h5
    refine squeeze_zero_norm (fun n => ?_) h5
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC n j) (abs_nonneg _)
  have hvar : Tendsto (fun n => ∑ j, (ρ n / s n * b n j) ^ 2 * α n j) atTop (𝓝 (v : ℝ)) := by
    have h1 := hρ.mul hv
    rw [one_mul] at h1
    refine h1.congr fun n => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hs n).ne'
    field_simp
  have hfac : Tendsto (fun n => s n / (s n + 1)) atTop (𝓝 1) := by
    have h1 := (hinv.const_add 1).inv₀ (by norm_num)
    rw [add_zero, inv_one] at h1
    refine h1.congr fun n => ?_
    have := (hs n).ne'
    field_simp
  have hsecond (n : ℕ) : ρ n ^ 2 * ((∑ j, b n j ^ 2 * α n j) /
      ((∑ j, α n j) * (∑ j, α n j + 1))) =
        ρ n ^ 2 / s n * (s n / (s n + 1)) * ∑ j, b n j ^ 2 * (α n j / s n) := by
    have h1 : ∑ j, b n j ^ 2 * (α n j / s n) = (∑ j, b n j ^ 2 * α n j) / s n := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 := (hs n).ne'
    have h3 : s n + 1 ≠ 0 := by linarith [hs n]
    rw [h1, hsum]
    field_simp
  have hlim2 : Tendsto (fun n => ENNReal.ofReal (ρ n ^ 2 * ((∑ j, b n j ^ 2 * α n j) /
      ((∑ j, α n j) * (∑ j, α n j + 1))))) atTop (𝓝 (v : ℝ≥0∞)) := by
    have h1 := ENNReal.tendsto_ofReal ((hρ.mul hfac).mul hv)
    rw [one_mul, one_mul, ENNReal.ofReal_coe_nnreal] at h1
    exact h1.congr fun n => by rw [hsecond]
  have hweak := tendsto_map_of_lintegral_abs_sub hm
    (fun n => measurable_gammaSum (fun j => ρ n / s n * b n j) (α n)) (tendsto_gammaSum hα hβ hvar)
    (by
      have h1 : Tendsto (fun n => ENNReal.ofReal (s n)⁻¹ ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
        have h2 := ENNReal.tendsto_ofReal hinv
        rw [ENNReal.ofReal_zero] at h2
        have h3 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h2
        rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
      have h2 := ENNReal.Tendsto.mul
        (((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto _).comp hlim2)
        (Or.inr ENNReal.zero_ne_top) h1
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top))
      rw [mul_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
        (fun _ => zero_le) fun n => ?_
      have h3 := lintegral_abs_ratio_sub_le (hα n) (by rw [hsum]; exact hs n) (h0 n) (ρ n)
      simp only [hsum n, Function.comp_apply] at h3 ⊢
      exact h3)
  have hmom : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(((gammaVectorMeasure (α n)).map
      fun y => ρ n * ∑ j, b n j * gammaNormalized y j).toProbabilityMeasure : Measure ℝ)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (x ^ 2)
        ∂((gaussianReal 0 v).toProbabilityMeasure : Measure ℝ))) := by
    simp only [Measure.coe_toProbabilityMeasure]
    rw [lintegral_sq_gaussianReal]
    refine hlim2.congr fun n => ?_
    have h2 : Measurable fun w : J → ℝ => ENNReal.ofReal ((∑ j, b n j * w j) ^ 2) := by fun_prop
    rw [lintegral_map (by fun_prop) (hm n)]
    simp only [mul_pow, ENNReal.ofReal_mul (sq_nonneg (ρ n))]
    refine Eq.symm ((lintegral_const_mul (ENNReal.ofReal (ρ n ^ 2))
      (h2.comp measurable_gammaNormalized)).trans ?_)
    rw [← lintegral_sq_dirichletSum (hα n) (by rw [hsum]; exact hs n) (h0 n), gammaNormalizedLaw,
      lintegral_map h2 measurable_gammaNormalized]
    rfl
  have hfin : ∫⁻ x, ENNReal.ofReal (x ^ 2)
      ∂((gaussianReal 0 v).toProbabilityMeasure : Measure ℝ) ≠ ∞ := by
    rw [Measure.coe_toProbabilityMeasure, lintegral_sq_gaussianReal]
    exact ENNReal.coe_ne_top
  have h := tendsto_wassersteinTwo_of_second_moment hweak hmom hfin
  simp only [Measure.coe_toProbabilityMeasure] at h
  simpa only [dirichletSumLaw_eq] using h

end CovarianceLoss.GaussianInterval
