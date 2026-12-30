import CovarianceLoss.SpectralCollapse.ScheduleCoverage













namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

 
def recursion (ω : ℕ → ℝ) (x₀ : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => (1 - ω n) * recursion ω x₀ y n + ω n * y n

theorem recursion_succ (ω : ℕ → ℝ) (x₀ : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    recursion ω x₀ y (n + 1) = (1 - ω n) * recursion ω x₀ y n + ω n * y n := rfl

 
theorem abs_recursion_le {ω : ℕ → ℝ} (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ 1) {x₀ B : ℝ} (hx : |x₀| ≤ B)
    {y : ℕ → ℝ} (hy : ∀ i, |y i| ≤ B) (n : ℕ) : |recursion ω x₀ y n| ≤ B := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [recursion_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (h n).1, abs_of_nonneg (sub_nonneg.2 (h n).2)]
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (h n).2),
      mul_le_mul_of_nonneg_left (hy n) (h n).1]

 
theorem recursion_sub (ω η : ℕ → ℝ) (x₀ z₀ : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    recursion ω x₀ y (n + 1) - recursion η z₀ y (n + 1) =
      (1 - η n) * (recursion ω x₀ y n - recursion η z₀ y n) +
        (ω n - η n) * (y n - recursion ω x₀ y n) := by
  rw [recursion_succ, recursion_succ]
  ring

 
theorem one_sub_div_mul_rpow_le {g ρ x : ℝ} (hx : 0 < x) (hρ0 : 0 ≤ ρ) (hρg : ρ ≤ g) :
    (1 - g / x) * (x + 1) ^ ρ ≤ x ^ ρ := by
  have h1 : (x + 1) ^ ρ ≤ x ^ ρ * Real.exp (ρ / x) := by
    have h3 : x + 1 = x * (1 + 1 / x) := by field_simp
    rw [h3, Real.mul_rpow hx.le (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : 1 + 1 / x ≤ Real.exp (1 / x) := by linarith [Real.add_one_le_exp (1 / x)]
    refine (Real.rpow_le_rpow (by positivity) h4 hρ0).trans (le_of_eq ?_)
    rw [← Real.exp_mul]
    congr 1
    ring
  have h2 : 1 - g / x ≤ Real.exp (-(ρ / x)) :=
    (Real.one_sub_le_exp_neg _).trans
      (Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right hρg hx.le)))
  calc (1 - g / x) * (x + 1) ^ ρ ≤ Real.exp (-(ρ / x)) * (x ^ ρ * Real.exp (ρ / x)) :=
        mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le
    _ = x ^ ρ * (Real.exp (-(ρ / x)) * Real.exp (ρ / x)) := by ring
    _ = x ^ ρ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

section Coupling

variable {a g B x₀ z₀ : ℝ}

theorem gain_diff_bound (ha : 0 ≤ a) (hg : 0 ≤ g) (hga : g ≤ a + 1) (hx : |x₀| ≤ B)
    {y : ℕ → ℝ} (hy : ∀ i, |y i| ≤ B) (n : ℕ) :
    |(g / (a + n + 1) - g / (n + 1)) * (y n - recursion (fun i => g / (a + i + 1)) x₀ y n)| ≤
      2 * B * g * a / (n + 1) ^ 2 := by
  have h1 : (0 : ℝ) < n + 1 := by positivity
  have h2 : (0 : ℝ) < a + n + 1 := by positivity
  have hB : 0 ≤ B := (abs_nonneg _).trans hx
  have hω (i : ℕ) : 0 ≤ g / (a + i + 1) ∧ g / (a + i + 1) ≤ 1 := by
    have h3 : (0 : ℝ) < a + i + 1 := by positivity
    exact ⟨div_nonneg hg h3.le, (div_le_one h3).2 (by linarith [i.cast_nonneg (α := ℝ)])⟩
  have h4 : |y n - recursion (fun i => g / (a + i + 1)) x₀ y n| ≤ 2 * B := by
    refine (abs_sub _ _).trans ?_
    linarith [hy n, abs_recursion_le hω hx hy n]
  have h5 : |g / (a + n + 1) - g / (n + 1)| ≤ g * a / (n + 1) ^ 2 := by
    have h6 : g / (a + n + 1) - g / (n + 1) = -(g * a / ((a + n + 1) * (n + 1))) := by
      field_simp
      ring
    rw [h6, abs_neg, abs_of_nonneg (by positivity)]
    refine div_le_div_of_nonneg_left (mul_nonneg hg ha) (by positivity) ?_
    nlinarith
  rw [abs_mul]
  calc |g / (a + n + 1) - g / (n + 1)| * |y n - recursion (fun i => g / (a + i + 1)) x₀ y n|
      ≤ g * a / (n + 1) ^ 2 * (2 * B) := mul_le_mul h5 h4 (abs_nonneg _) (by positivity)
    _ = 2 * B * g * a / (n + 1) ^ 2 := by ring




theorem exists_gain_coupling (ha : 0 ≤ a) (hg : 0 ≤ g) (hga : g ≤ a + 1) (hx : |x₀| ≤ B)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρg : ρ ≤ g) :
    ∃ C, 0 ≤ C ∧ ∀ y : ℕ → ℝ, (∀ i, |y i| ≤ B) → ∀ n : ℕ,
      |recursion (fun i => g / (a + i + 1)) x₀ y n - recursion (fun i => g / (i + 1)) z₀ y n| ≤
        C * (n + 1 : ℝ) ^ (-ρ) * (1 + Real.log n) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hx
  set D := 2 * B * g * a with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge g
  set A := (1 + g) ^ N * (|x₀ - z₀| + N * D) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(N + 1) * A + 2 * D, by positivity, fun y hy n => ?_⟩
  set δ : ℕ → ℝ := fun n => |recursion (fun i => g / (a + i + 1)) x₀ y n -
    recursion (fun i => g / (i + 1)) z₀ y n| with hδ
  have hδ0 (n : ℕ) : 0 ≤ δ n := abs_nonneg _
  have hstep (n : ℕ) : δ (n + 1) ≤ |1 - g / (n + 1)| * δ n + D / (n + 1) ^ 2 := by
    simp only [hδ]
    rw [recursion_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (1 - g / (n + 1))]
    exact add_le_add le_rfl (gain_diff_bound ha hg hga hx hy n)
  have hearly (n : ℕ) : δ n ≤ (1 + g) ^ n * (|x₀ - z₀| + n * D) := by
    induction n with
    | zero => simp [hδ, recursion]
    | succ n ih =>
      have h1 : (0 : ℝ) < n + 1 := by positivity
      have h2 : g / (n + 1) ≤ g := div_le_self hg (by linarith [n.cast_nonneg (α := ℝ)])
      have h3 : 0 ≤ g / (n + 1) := by positivity
      have h4 : |1 - g / (n + 1)| ≤ 1 + g := abs_le.2 ⟨by linarith, by linarith⟩
      have h5 : D / (n + 1) ^ 2 ≤ D :=
        div_le_self hD0 (one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)]))
      have h6 : (1 : ℝ) ≤ (1 + g) ^ (n + 1) := one_le_pow₀ (by linarith)
      calc δ (n + 1) ≤ |1 - g / (n + 1)| * δ n + D / (n + 1) ^ 2 := hstep n
        _ ≤ (1 + g) * ((1 + g) ^ n * (|x₀ - z₀| + n * D)) + (1 + g) ^ (n + 1) * D := by
            refine add_le_add (mul_le_mul h4 ih (hδ0 n) (by positivity)) (h5.trans ?_)
            exact le_mul_of_one_le_left hD0 h6
        _ = (1 + g) ^ (n + 1) * (|x₀ - z₀| + (n + 1 : ℕ) * D) := by push_cast; ring
  have hpow (x : ℝ) (hx : 1 ≤ x) : (x + 1) ^ ρ ≤ 2 * x := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hρ1).trans ?_
    rw [Real.rpow_one]
    linarith
  have hlog (n : ℕ) : 1 ≤ 1 + Real.log n := by linarith [Real.log_natCast_nonneg n]
  have hearly' (n : ℕ) (hn : n ≤ N) : (n + 1 : ℝ) ^ ρ * δ n ≤ (N + 1) * A := by
    have h1 : (n + 1 : ℝ) ^ ρ ≤ N + 1 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith [n.cast_nonneg (α := ℝ)]) hρ1).trans ?_
      rw [Real.rpow_one]
      exact add_le_add (by exact_mod_cast hn) le_rfl
    have h2 : δ n ≤ A := (hearly n).trans <| by
      refine mul_le_mul (pow_le_pow_right₀ (by linarith) hn) ?_ (by positivity) (by positivity)
      gcongr
    exact mul_le_mul h1 h2 (hδ0 n) (by positivity)
  have hlate (k : ℕ) : ((N + k : ℕ) + 1 : ℝ) ^ ρ * δ (N + k) ≤
      (N + 1) * A + 2 * D * ∑ i ∈ range k, ((N : ℝ) + i + 1)⁻¹ := by
    induction k with
    | zero => simpa using hearly' N le_rfl
    | succ k ih =>
      have h1 : (0 : ℝ) < (N + k : ℕ) + 1 := by positivity
      have h2 : g / ((N + k : ℕ) + 1) ≤ 1 := by
        rw [div_le_one h1]
        push_cast
        linarith [k.cast_nonneg (α := ℝ)]
      have h3 := hstep (N + k)
      rw [abs_of_nonneg (sub_nonneg.2 h2)] at h3
      have h4 : (0 : ℝ) < ((N + k : ℕ) + 1 + 1 : ℝ) ^ ρ := by positivity
      have h5 := one_sub_div_mul_rpow_le (g := g) h1 hρ0 hρg
      have h6 := hpow ((N + k : ℕ) + 1) (by linarith [(N + k).cast_nonneg (α := ℝ)])
      have h7 : ((N + k : ℕ) + 1 + 1 : ℝ) ^ ρ * (D / ((N + k : ℕ) + 1) ^ 2) ≤
          2 * D * ((N + k : ℕ) + 1 : ℝ)⁻¹ := by
        calc ((N + k : ℕ) + 1 + 1 : ℝ) ^ ρ * (D / ((N + k : ℕ) + 1) ^ 2)
            ≤ 2 * ((N + k : ℕ) + 1) * (D / ((N + k : ℕ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_right h6 (by positivity)
          _ = 2 * D * ((N + k : ℕ) + 1 : ℝ)⁻¹ := by field_simp
      have h8 : ((N + k + 1 : ℕ) + 1 : ℝ) = (N + k : ℕ) + 1 + 1 := by push_cast; ring
      rw [sum_range_succ, mul_add, ← add_assoc N k 1, h8]
      calc ((N + k : ℕ) + 1 + 1 : ℝ) ^ ρ * δ (N + k + 1)
          ≤ ((N + k : ℕ) + 1 + 1 : ℝ) ^ ρ *
              ((1 - g / ((N + k : ℕ) + 1)) * δ (N + k) + D / ((N + k : ℕ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left h3 h4.le
        _ = ((1 - g / ((N + k : ℕ) + 1)) * ((N + k : ℕ) + 1 + 1 : ℝ) ^ ρ) * δ (N + k) +
              ((N + k : ℕ) + 1 + 1 : ℝ) ^ ρ * (D / ((N + k : ℕ) + 1) ^ 2) := by ring
        _ ≤ ((N + k : ℕ) + 1 : ℝ) ^ ρ * δ (N + k) + 2 * D * ((N + k : ℕ) + 1 : ℝ)⁻¹ :=
            add_le_add (mul_le_mul_of_nonneg_right h5 (hδ0 _)) h7
        _ ≤ (N + 1) * A + 2 * D * ∑ i ∈ range k, ((N : ℝ) + i + 1)⁻¹ +
              2 * D * ((N : ℝ) + k + 1)⁻¹ := by
            refine add_le_add ih (le_of_eq ?_)
            push_cast
            ring
        _ = _ := by ring
  have hscaled : (n + 1 : ℝ) ^ ρ * δ n ≤ ((N + 1) * A + 2 * D) * (1 + Real.log n) := by
    rcases le_total n N with hn | hn
    · refine (hearly' n hn).trans ?_
      calc (N + 1) * A ≤ (N + 1) * A + 2 * D := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (hlog n)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      refine (hlate k).trans ?_
      have h1 : ∑ i ∈ range k, ((N : ℝ) + i + 1)⁻¹ ≤ 1 + Real.log (N + k : ℕ) := by
        refine (sum_le_one_add_log N.cast_nonneg k).trans ?_
        rcases k.eq_zero_or_pos with rfl | hk
        · simpa using Real.log_natCast_nonneg N
        · have h2 : (0 : ℝ) < k := by exact_mod_cast hk
          have h3 : Real.log k ≤ Real.log (N + k : ℕ) :=
            Real.log_le_log h2 (by push_cast; linarith [N.cast_nonneg (α := ℝ)])
          linarith
      calc (N + 1) * A + 2 * D * ∑ i ∈ range k, ((N : ℝ) + i + 1)⁻¹
          ≤ (N + 1) * A * (1 + Real.log (N + k : ℕ)) +
              2 * D * (1 + Real.log (N + k : ℕ)) :=
            add_le_add (le_mul_of_one_le_right (by positivity) (hlog _))
              (mul_le_mul_of_nonneg_left h1 (by positivity))
        _ = _ := by ring
  have h9 : (0 : ℝ) < (n + 1 : ℝ) ^ ρ := by positivity
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ h9, mul_comm]
  exact hscaled

 
theorem tendsto_one_add_log_div_rpow {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun x : ℝ => (1 + Real.log x) / x ^ κ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (x ^ κ)⁻¹ + Real.log x / x ^ κ) atTop (𝓝 (0 + 0)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hκ)).add
      (isLittleO_log_rpow_atTop hκ).tendsto_div_nhds_zero
  rw [add_zero] at h1
  exact h1.congr fun x => by rw [add_div, one_div]



theorem exists_sqrt_gain_coupling (ha : 0 ≤ a) (hg : 1 / 2 < g) (hga : g ≤ a + 1) (hx : |x₀| ≤ B) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ y : ℕ → ℝ, (∀ i, |y i| ≤ B) → ∀ n : ℕ,
      √n * |recursion (fun i => g / (a + i + 1)) x₀ y n - recursion (fun i => g / (i + 1)) z₀ y n| ≤
        ε n := by
  have hρ : 1 / 2 < min g 1 := lt_min hg (by norm_num)
  set ρ := min g 1 with hρdef
  obtain ⟨C, hC, h⟩ := exists_gain_coupling (z₀ := z₀) ha (by linarith) hga hx (ρ := ρ)
    (by linarith) (min_le_right _ _) (min_le_left _ _)
  have hlim := (tendsto_one_add_log_div_rpow (sub_pos.2 hρ)).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hlim' := hlim.const_mul C
  rw [mul_zero] at hlim'
  refine ⟨_, hlim', fun y hy n => ?_⟩
  have h1 : (0 : ℝ) < n + 1 := by positivity
  have h2 : √(n : ℝ) ≤ (n + 1 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith)
  have h3 : 1 + Real.log n ≤ 1 + Real.log (n + 1) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have h4 : (0 : ℝ) < n := by exact_mod_cast hn
      linarith [Real.log_le_log h4 (by linarith : (n : ℝ) ≤ n + 1)]
  have h5 : 0 ≤ 1 + Real.log n := by linarith [Real.log_natCast_nonneg n]
  have h6 : (n + 1 : ℝ) ^ (1 / 2 : ℝ) * (n + 1) ^ (-ρ) = ((n + 1 : ℝ) ^ (ρ - 1 / 2))⁻¹ := by
    rw [← Real.rpow_add h1, ← Real.rpow_neg h1.le]
    congr 1
    ring
  calc √n * |recursion (fun i => g / (a + i + 1)) x₀ y n - recursion (fun i => g / (i + 1)) z₀ y n|
      ≤ (n + 1 : ℝ) ^ (1 / 2 : ℝ) * (C * (n + 1 : ℝ) ^ (-ρ) * (1 + Real.log n)) :=
        mul_le_mul h2 (h y hy n) (abs_nonneg _) (by positivity)
    _ = C * ((n + 1 : ℝ) ^ (1 / 2 : ℝ) * (n + 1) ^ (-ρ)) * (1 + Real.log n) := by ring
    _ ≤ C * ((n + 1 : ℝ) ^ (1 / 2 : ℝ) * (n + 1) ^ (-ρ)) * (1 + Real.log (n + 1)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C * ((1 + Real.log (n + 1)) / (n + 1 : ℝ) ^ (ρ - 1 / 2)) := by
        rw [h6]
        ring

end Coupling

section Chung

universe u

variable {E : Type u} [MeasurableSpace E] {f : E → ℝ} {B g : ℝ}

 
theorem StepWeights.sampleMean_eq_recursion (w : StepWeights) (Q₀ : Measure E)
    (hf : Measurable f) (h0 : Integrable f Q₀) (n : ℕ) (ω : ℕ → E) :
    w.sampleMean Q₀ f n ω = recursion w (∫ z, f z ∂Q₀) (fun i => f (ω i)) n := by
  induction n with
  | zero => rw [w.sampleMean_zero Q₀, recursion]
  | succ n ih =>
    rw [w.sampleMean_succ Q₀ hf.stronglyMeasurable h0, ih, recursion_succ, smul_eq_mul, smul_eq_mul]

 
noncomputable def unshifted (g z₀ : ℝ) (f : E → ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  recursion (fun i => g / (i + 1)) z₀ (fun i => f (ω i)) n

theorem measurable_unshifted (g z₀ : ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable (unshifted g z₀ f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih.const_mul _).add ((hf.comp (measurable_pi_apply n)).const_mul _)

variable (P : Measure E) [IsProbabilityMeasure P]

 
noncomputable def shiftedWeights (g : ℝ) (hg : 0 ≤ g) : StepWeights where
  toFun i := g / (g + i + 1)
  nonneg i := by positivity
  le_one i := (div_le_one (by positivity)).2 (by linarith [i.cast_nonneg (α := ℝ)])

theorem shiftedWeights_apply (hg : 0 ≤ g) (i : ℕ) : shiftedWeights g hg i = g / (g + i + 1) := rfl

theorem exists_unshifted_coupling (hg : 1 / 2 < g) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    (z₀ : ℝ) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ (n : ℕ) (ω : ℕ → E),
      |√n * (unshifted g z₀ f n ω - ∫ y, f y ∂P) -
        √n * ((shiftedWeights g (by linarith)).sampleMean P f n ω - ∫ y, f y ∂P)| ≤ ε n := by
  have hi : Integrable f P := (StepWeights.memLp_of_bound hf hB).integrable one_le_two
  have hx : |∫ y, f y ∂P| ≤ B := StepWeights.abs_integral_le_of_bound hB
  obtain ⟨ε, hε, h⟩ := exists_sqrt_gain_coupling (a := g) (z₀ := z₀) (by linarith) hg (by linarith)
    hx
  refine ⟨ε, hε, fun n ω => ?_⟩
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm,
    StepWeights.sampleMean_eq_recursion _ _ hf hi]
  exact h _ (fun i => hB _) n




theorem tendsto_unshifted (hg : 1 / 2 < g) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (z₀ : ℝ)
    {τ v : ℝ≥0} (hτ : (τ : ℝ) = g ^ 2 / (2 * g - 1)) (hv : (v : ℝ) = featureVariance P f) :
    TendstoInDistribution (fun (n : ℕ) ω => √n * (unshifted g z₀ f n ω - ∫ y, f y ∂P)) atTop
      (fun x : ℝ => x) (fun _ => Measure.infinitePi fun _ : ℕ => P) (gaussianReal 0 (τ * v)) := by
  have h0 : 0 < g := by linarith
  set w := shiftedWeights g h0.le with hw
  have hmeas (n : ℕ) : Measurable fun ω => √n * (w.sampleMean P f n ω - ∫ y, f y ∂P) :=
    ((w.measurable_sampleMean P hf n).sub_const _).const_mul _
  have hprob (n : ℕ) : IsProbabilityMeasure (w.rescaledLaw P P √n f n) :=
    w.isProbabilityMeasure_rescaledLaw P P _ hf n
  have h1 : TendstoInDistribution (fun (n : ℕ) ω => √n * (w.sampleMean P f n ω - ∫ y, f y ∂P)) atTop
      (fun x : ℝ => x) (fun _ => Measure.infinitePi fun _ : ℕ => P) (gaussianReal 0 (τ * v)) := by
    refine ⟨fun n => (hmeas n).aemeasurable, by fun_prop, ?_⟩
    simpa [StepWeights.rescaledLaw] using
      StepWeights.gain_sampling_limit (w := w) P P h0 hg (shiftedWeights_apply h0.le) hf hB hτ hv
  obtain ⟨ε, hε, h⟩ := exists_unshifted_coupling P hg hf hB z₀
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_
    fun n => (((measurable_unshifted g z₀ hf n).sub_const _).const_mul _).aemeasurable
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) (Eventually.of_forall fun ω => ?_)
  · exact ((((measurable_unshifted g z₀ hf n).sub_const _).const_mul _).sub
      (hmeas n)).aestronglyMeasurable
  · exact squeeze_zero_norm (fun n => h n ω) hε

 
theorem tendsto_unshifted_second_moment (hg : 1 / 2 < g) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (z₀ : ℝ) :
    Tendsto (fun n : ℕ => n * ∫ ω, (unshifted g z₀ f n ω - ∫ y, f y ∂P) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
        (𝓝 (g ^ 2 / (2 * g - 1) * featureVariance P f)) := by
  have h0 : 0 < g := by linarith
  set w := shiftedWeights g h0.le with hw
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  set X : ℕ → (ℕ → E) → ℝ := fun n ω => √n * (w.sampleMean P f n ω - ∫ y, f y ∂P) with hX
  set Z : ℕ → (ℕ → E) → ℝ := fun n ω => √n * (unshifted g z₀ f n ω - ∫ y, f y ∂P) with hZ
  obtain ⟨ε, hε, h⟩ := exists_unshifted_coupling P hg hf hB z₀
  have hXm (n : ℕ) : MemLp (X n) 2 μ :=
    ((w.memLp_sampleMean P P hf.stronglyMeasurable ((StepWeights.memLp_of_bound hf hB).integrable one_le_two)
      (StepWeights.memLp_of_bound hf hB) n).sub (memLp_const _)).const_mul _
  have hZX (n : ℕ) : MemLp (fun ω => Z n ω - X n ω) 2 μ := by
    refine MemLp.of_bound ?_ (ε n) (Eventually.of_forall fun ω => h n ω)
    exact ((((measurable_unshifted g z₀ hf n).sub_const _).const_mul _).sub
      (((w.measurable_sampleMean P hf n).sub_const _).const_mul _)).aestronglyMeasurable
  have hZm (n : ℕ) : MemLp (Z n) 2 μ := by
    have h1 := (hZX n).add (hXm n)
    refine h1.ae_eq (Eventually.of_forall fun ω => ?_)
    simp
  have hlim : Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂μ) atTop
      (𝓝 (g ^ 2 / (2 * g - 1) * featureVariance P f)) := by
    refine (StepWeights.gain_second_moment (w := w) P P h0 hg (shiftedWeights_apply h0.le) hf
      hB).congr fun n => ?_
    simp only [hX, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [integral_const_mul]
  have hdiff (n : ℕ) : |∫ ω, Z n ω ^ 2 ∂μ - ∫ ω, X n ω ^ 2 ∂μ| ≤
      ε n * (ε n + 1 + ∫ ω, X n ω ^ 2 ∂μ) := by
    have hε0 : 0 ≤ ε n := (abs_nonneg _).trans (h n fun _ => Classical.choice P.nonempty_of_neZero)
    rw [← integral_sub (hZm n).integrable_sq (hXm n).integrable_sq]
    have h1 : ∫ ω, ε n * (ε n + 1 + X n ω ^ 2) ∂μ = ε n * (ε n + 1 + ∫ ω, X n ω ^ 2 ∂μ) := by
      rw [integral_const_mul, integral_add (integrable_const _) (hXm n).integrable_sq]
      simp
    rw [← h1, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      (((integrable_const _).add (hXm n).integrable_sq).const_mul _)
        (Eventually.of_forall fun ω => ?_)
    have h2 : |Z n ω - X n ω| ≤ ε n := h n ω
    have h3 : Z n ω ^ 2 - X n ω ^ 2 = (Z n ω - X n ω) * ((Z n ω - X n ω) + 2 * X n ω) := by ring
    rw [Real.norm_eq_abs, h3, abs_mul]
    refine mul_le_mul h2 ((abs_add_le _ _).trans ?_) (abs_nonneg _) hε0
    have h4 : |2 * X n ω| ≤ 1 + X n ω ^ 2 := by
      rw [abs_mul, abs_two, ← sq_abs (X n ω)]
      nlinarith [sq_nonneg (|X n ω| - 1)]
    linarith
  have hz : Tendsto (fun n => ∫ ω, Z n ω ^ 2 ∂μ - ∫ ω, X n ω ^ 2 ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm hdiff ?_
    have h1 := hε.mul ((hε.add_const 1).add hlim)
    rwa [zero_mul] at h1
  have h1 := hz.add hlim
  rw [zero_add] at h1
  refine h1.congr fun n => ?_
  rw [sub_add_cancel]
  simp only [hZ, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [integral_const_mul]

end Chung

end CovarianceLoss.SpectralCollapse
