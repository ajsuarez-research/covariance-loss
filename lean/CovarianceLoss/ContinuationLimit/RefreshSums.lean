import CovarianceLoss.SpectralCollapse.RefreshLimit
















namespace CovarianceLoss.ContinuationLimit

open Filter Finset CovarianceLoss.SpectralCollapse
open scoped Topology

 
theorem tendsto_rpow_mul_sub_rpow (κ : ℝ) :
    Tendsto (fun i : ℕ => ((i : ℝ) + 1) ^ (1 - κ) * (((i : ℝ) + 1) ^ κ - (i : ℝ) ^ κ)) atTop
      (𝓝 κ) := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ κ) κ 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := κ) (Or.inl one_ne_zero)
  have h2 : Tendsto (fun i : ℕ => -((i : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun i => ?_⟩
    · simpa using ((tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)).neg)
    · exact neg_ne_zero.2 (inv_ne_zero (by positivity))
  refine (h1.tendsto_slope_zero.comp h2).congr fun i => ?_
  have h3 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h4 : (1 : ℝ) + -((i : ℝ) + 1)⁻¹ = (i : ℝ) / ((i : ℝ) + 1) := by
    field_simp
    ring
  have h5 : (0 : ℝ) < ((i : ℝ) + 1) ^ κ := Real.rpow_pos_of_pos h3 _
  simp only [Function.comp_apply, smul_eq_mul]
  rw [h4, Real.one_rpow, Real.div_rpow i.cast_nonneg h3.le, Real.rpow_sub h3, Real.rpow_one]
  field_simp
  ring



theorem tendsto_rpow_neg_mul_sum {t : ℕ → ℝ} {κ L : ℝ} (hκ : 0 < κ)
    (h : Tendsto (fun i : ℕ => ((i : ℝ) + 1) ^ (1 - κ) * t i) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-κ) * ∑ i ∈ range n, t i) atTop (𝓝 (L / κ)) := by
  set g : ℕ → ℝ := fun i => ((i : ℝ) + 1) ^ κ - (i : ℝ) ^ κ with hg
  have hg0 (i : ℕ) : 0 < g i :=
    sub_pos.2 (Real.rpow_lt_rpow i.cast_nonneg (lt_add_one _) hκ)
  have hsum (n : ℕ) : ∑ i ∈ range n, g i = (n : ℝ) ^ κ := by
    have h1 := sum_range_sub (fun i : ℕ => (i : ℝ) ^ κ) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.zero_rpow hκ.ne', sub_zero] at h1
    exact h1
  have htop : Tendsto (fun n : ℕ => ∑ i ∈ range n, g i) atTop atTop := by
    simp only [hsum]
    exact (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun i => t i / g i) atTop (𝓝 (L / κ)) := by
    refine (h.div (tendsto_rpow_mul_sub_rpow κ) hκ.ne').congr fun i => ?_
    have h3 : (0 : ℝ) < ((i : ℝ) + 1) ^ (1 - κ) := Real.rpow_pos_of_pos (by positivity) _
    simp only [Pi.div_apply]
    exact mul_div_mul_left _ _ h3.ne'
  have ho : (fun i => t i - L / κ * g i) =o[atTop] g := by
    refine (Asymptotics.isLittleO_iff_tendsto fun i hi => absurd hi (hg0 i).ne').2 ?_
    have h1 := hratio.sub_const (L / κ)
    rw [sub_self] at h1
    refine h1.congr fun i => ?_
    rw [sub_div, mul_div_cancel_right₀ _ (hg0 i).ne']
  have h1 := ((ho.sum_range (fun i => (hg0 i).le) htop).tendsto_div_nhds_zero).add_const (L / κ)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h2 : (0 : ℝ) < (n : ℝ) ^ κ := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  rw [sum_sub_distrib, ← mul_sum, hsum, Real.rpow_neg n.cast_nonneg]
  field_simp
  ring

variable {a c : ℝ}

 
theorem decay_one (ha : 0 < a) (n : ℕ) : decay a 1 n = a * (a + n)⁻¹ := by
  induction n with
  | zero => rw [decay_zero, Nat.cast_zero, add_zero, mul_inv_cancel₀ ha.ne']
  | succ n ih =>
    have h1 : a + n ≠ 0 := by positivity
    have h2 : a + n + 1 ≠ 0 := by positivity
    rw [decay_succ, ih, Nat.cast_add, Nat.cast_one, ← add_assoc]
    field_simp
    ring

 
theorem refreshWeight_one (ha : 0 < a) (i : ℕ) : refreshWeight a 1 i = a⁻¹ := by
  have h1 : a + i + 1 ≠ 0 := by positivity
  rw [refreshWeight, decay_one ha, Nat.cast_add, Nat.cast_one, ← add_assoc]
  field_simp

theorem refreshWeight_nonneg (ha : 0 < a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (i : ℕ) :
    0 ≤ refreshWeight a c i :=
  div_nonneg hc0 (mul_nonneg (by positivity) (decay_pos ha hc1 _).le)

 
theorem tendsto_sqrt_mul_decay (ha : 0 < a) (hc : 1 / 2 < c) (hc1 : c ≤ 1) :
    Tendsto (fun n : ℕ => √(n : ℝ) * decay a c n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(c - 1 / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have h2 := h1.mul (tendsto_rpow_mul_decay ha hc1)
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_assoc, ← Real.rpow_add (by exact_mod_cast hn), Real.sqrt_eq_rpow]
  congr 2
  ring

 
theorem tendsto_mul_decay_sq_mul_sum (ha : 0 < a) (hc : 1 / 2 < c) (hc1 : c ≤ 1) {ε : ℕ → ℝ}
    {L : ℝ} (hε : Tendsto ε atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => n * decay a c n ^ 2 * ∑ i ∈ range n, refreshWeight a c i ^ 2 * ε i) atTop
      (𝓝 (c ^ 2 / (2 * c - 1) * L)) := by
  have hD := decayConst_pos ha hc1
  have hκ : 0 < 2 * c - 1 := by linarith
  have h1 : Tendsto (fun i : ℕ => ((i : ℝ) + 1) ^ (1 - (2 * c - 1)) *
      (refreshWeight a c i ^ 2 * ε i)) atTop (𝓝 ((c / decayConst a c) ^ 2 * L)) := by
    refine (((tendsto_rpow_mul_refreshWeight ha hc1).pow 2).mul hε).congr fun i => ?_
    have h2 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    rw [show (1 - (2 * c - 1) : ℝ) = (1 - c) + (1 - c) by ring, Real.rpow_add h2]
    push_cast
    ring
  have h2 := ((tendsto_rpow_mul_decay ha hc1).pow 2).mul (tendsto_rpow_neg_mul_sum hκ h1)
  have h3 : decayConst a c ^ 2 * ((c / decayConst a c) ^ 2 * L / (2 * c - 1)) =
      c ^ 2 / (2 * c - 1) * L := by
    field_simp
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h4 : (0 : ℝ) < n := by exact_mod_cast hn
  have h5 : ((n : ℝ) ^ c) ^ 2 * (n : ℝ) ^ (-(2 * c - 1)) = n := by
    have h6 : c * ((2 : ℕ) : ℝ) + -(2 * c - 1) = 1 := by
      push_cast
      ring
    rw [← Real.rpow_natCast, ← Real.rpow_mul h4.le, ← Real.rpow_add h4, h6, Real.rpow_one]
  calc ((n : ℝ) ^ c * decay a c n) ^ 2 * ((n : ℝ) ^ (-(2 * c - 1)) *
        ∑ i ∈ range n, refreshWeight a c i ^ 2 * ε i)
      = (((n : ℝ) ^ c) ^ 2 * (n : ℝ) ^ (-(2 * c - 1))) * decay a c n ^ 2 *
        ∑ i ∈ range n, refreshWeight a c i ^ 2 * ε i := by ring
    _ = _ := by rw [h5]



theorem tendsto_sqrt_mul_decay_mul_sum (ha : 0 < a) (hc : 1 / 2 < c) (hc1 : c ≤ 1) {ε : ℕ → ℝ}
    {L : ℝ} (hε : Tendsto ε atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => √(n : ℝ) * decay a c n *
      ∑ i ∈ range n, refreshWeight a c i * ((√((i : ℝ) + 1))⁻¹ * ε i)) atTop
        (𝓝 (c / (c - 1 / 2) * L)) := by
  have hD := decayConst_pos ha hc1
  have hκ : 0 < c - 1 / 2 := by linarith
  have h1 : Tendsto (fun i : ℕ => ((i : ℝ) + 1) ^ (1 - (c - 1 / 2)) *
      (refreshWeight a c i * ((√((i : ℝ) + 1))⁻¹ * ε i))) atTop
        (𝓝 (c / decayConst a c * L)) := by
    refine ((tendsto_rpow_mul_refreshWeight ha hc1).mul hε).congr fun i => ?_
    have h2 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have h3 : (0 : ℝ) < √((i : ℝ) + 1) := Real.sqrt_pos.2 h2
    rw [show (1 - (c - 1 / 2) : ℝ) = (1 - c) + 1 / 2 by ring, Real.rpow_add h2,
      ← Real.sqrt_eq_rpow]
    push_cast
    field_simp
  have h2 := (tendsto_rpow_mul_decay ha hc1).mul (tendsto_rpow_neg_mul_sum hκ h1)
  have h3 : decayConst a c * (c / decayConst a c * L / (c - 1 / 2)) = c / (c - 1 / 2) * L := by
    field_simp
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h4 : (0 : ℝ) < n := by exact_mod_cast hn
  have h5 : (n : ℝ) ^ c * (n : ℝ) ^ (-(c - 1 / 2)) = √(n : ℝ) := by
    rw [← Real.rpow_add h4, Real.sqrt_eq_rpow]
    congr 1
    ring
  rw [← h5]
  ring



theorem eq_decay_smul_of_recursion {F : Type*} [AddCommGroup F] [Module ℝ F] (ha : 0 < a)
    (hc1 : c ≤ 1) {y z : ℕ → F}
    (h : ∀ n : ℕ, y (n + 1) = (1 - c / (a + n + 1)) • y n + (c / (a + n + 1)) • z n) (n : ℕ) :
    y n = decay a c n • (y 0 + ∑ i ∈ range n, refreshWeight a c i • z i) := by
  induction n with
  | zero => rw [decay_zero, one_smul, sum_range_zero, add_zero]
  | succ n ih =>
    have h1 : (0 : ℝ) < a + n + 1 := by positivity
    have h2 := decay_pos ha hc1 (n + 1)
    have h3 : decay a c (n + 1) * refreshWeight a c n = c / (a + n + 1) := by
      rw [refreshWeight]
      field_simp
    rw [h, sum_range_succ, ← add_assoc, smul_add (decay a c (n + 1)), smul_smul, h3, decay_succ,
      mul_smul, ← ih]

end CovarianceLoss.ContinuationLimit
