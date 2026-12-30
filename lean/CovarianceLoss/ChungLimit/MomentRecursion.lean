import CovarianceLoss.ExternalLimit.ScalarRecursion

















namespace CovarianceLoss.ChungLimit

open Filter Finset CovarianceLoss.ExternalLimit
open scoped Topology

 
noncomputable def normRatio (r n : ℕ) : ℝ :=
  (√(((n + 1 : ℕ) : ℝ) + 1) / √((n : ℝ) + 1)) ^ r

theorem normRatio_nonneg (r n : ℕ) : 0 ≤ normRatio r n := by
  unfold normRatio
  positivity

theorem normRatio_eq_pow (r n : ℕ) : normRatio r n = normRatio 1 n ^ r := by
  simp [normRatio]

theorem normRatio_one_sq (n : ℕ) : normRatio 1 n ^ 2 = 1 + ((n : ℝ) + 1)⁻¹ := by
  rw [normRatio, pow_one, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  push_cast
  field_simp

theorem tendsto_normRatio_one : Tendsto (normRatio 1) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => √(1 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 1) := by
    simpa using (tendsto_inv_succ.const_add 1).sqrt
  refine h1.congr fun n => ?_
  rw [← normRatio_one_sq, Real.sqrt_sq (normRatio_nonneg 1 n)]

theorem tendsto_normRatio (r : ℕ) : Tendsto (normRatio r) atTop (𝓝 1) := by
  have h1 := tendsto_normRatio_one.pow r
  rw [one_pow] at h1
  exact h1.congr fun n => (normRatio_eq_pow r n).symm

theorem mul_normRatio_one_sub_one (n : ℕ) :
    ((n : ℝ) + 1) * (normRatio 1 n - 1) = (normRatio 1 n + 1)⁻¹ := by
  have h1 := normRatio_one_sq n
  have h2 : 0 < normRatio 1 n + 1 := by linarith [normRatio_nonneg 1 n]
  have h3 : (normRatio 1 n - 1) * (normRatio 1 n + 1) = ((n : ℝ) + 1)⁻¹ := by linarith
  refine eq_inv_of_mul_eq_one_left ?_
  rw [mul_assoc, h3]
  exact mul_inv_cancel₀ (by positivity)

 
theorem tendsto_mul_normRatio_sub_one (r : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (normRatio r n - 1)) atTop (𝓝 ((r : ℝ) / 2)) := by
  have h1 : Tendsto (fun n => (∑ i ∈ range r, normRatio 1 n ^ i) * (normRatio 1 n + 1)⁻¹) atTop
      (𝓝 ((∑ _i ∈ range r, (1 : ℝ)) * (1 + 1 : ℝ)⁻¹)) := by
    refine Tendsto.mul (tendsto_finsetSum _ fun i _ => ?_)
      ((tendsto_normRatio_one.add_const 1).inv₀ (by norm_num))
    simpa using tendsto_normRatio_one.pow i
  have h2 : (∑ _i ∈ range r, (1 : ℝ)) * (1 + 1 : ℝ)⁻¹ = (r : ℝ) / 2 := by
    rw [sum_const, card_range, nsmul_eq_mul]
    ring
  rw [h2] at h1
  refine h1.congr fun n => ?_
  rw [← mul_normRatio_one_sub_one, normRatio_eq_pow r, ← geom_sum_mul]
  ring




theorem tendsto_of_harmonic_recursion {u E F : ℕ → ℝ} {e f : ℝ} (he : 0 < e)
    (hE : Tendsto E atTop (𝓝 e)) (hF : Tendsto F atTop (𝓝 f))
    (h : ∀ n : ℕ, u (n + 1) = (1 - E n * ((n : ℝ) + 1)⁻¹) * u n + F n * ((n : ℝ) + 1)⁻¹) :
    Tendsto u atTop (𝓝 (f / e)) := by
  have h1 : Tendsto (fun n => |F n - E n * (f / e)|) atTop (𝓝 0) := by
    have := (hF.sub (hE.mul_const (f / e))).abs
    rwa [mul_div_cancel₀ _ he.ne', sub_self, abs_zero] at this
  have h2 : ∀ᶠ n : ℕ in atTop, e / 2 ≤ E n ∧ E n * ((n : ℝ) + 1)⁻¹ ≤ 1 := by
    have h3 : ∀ᶠ n in atTop, e / 2 < E n := hE.eventually_const_lt (by linarith)
    have h4 : Tendsto (fun n : ℕ => E n * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using hE.mul tendsto_inv_succ
    filter_upwards [h3, h4.eventually_lt_const one_pos] with n h5 h6 using ⟨h5.le, h6.le⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h2
  have h3 : Tendsto (fun n => |u n - f / e|) atTop (𝓝 0) := by
    refine tendsto_zero_of_recursion (c := e / 2) (n₀ := n₀) (by linarith)
      (fun n => abs_nonneg _) h1 fun n hn => ?_
    obtain ⟨h4, h5⟩ := hn₀ n hn
    have hN : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    have h6 : u (n + 1) - f / e = (1 - E n * ((n : ℝ) + 1)⁻¹) * (u n - f / e) +
        ((n : ℝ) + 1)⁻¹ * (F n - E n * (f / e)) := by
      rw [h n]
      ring
    rw [h6]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - E n * ((n : ℝ) + 1)⁻¹)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg hN]
  exact tendsto_sub_nhds_zero_iff.1 (tendsto_zero_iff_abs_tendsto_zero _ |>.2 h3)




theorem tendsto_of_moment_recursion {Z D : ℕ → ℝ} {C d : ℝ} {r : ℕ} (hC : (r : ℝ) / 2 < C)
    (hD : Tendsto D atTop (𝓝 d))
    (h : ∀ n : ℕ, Z (n + 1) = normRatio r n *
      ((1 - C * ((n : ℝ) + 1)⁻¹) * Z n + D n * ((n : ℝ) + 1)⁻¹)) :
    Tendsto Z atTop (𝓝 (d / (C - r / 2))) := by
  refine tendsto_of_harmonic_recursion
    (E := fun n => C * normRatio r n - ((n : ℝ) + 1) * (normRatio r n - 1))
    (F := fun n => normRatio r n * D n) (by linarith) ?_ ?_ fun n => ?_
  · simpa using ((tendsto_normRatio r).const_mul C).sub (tendsto_mul_normRatio_sub_one r)
  · simpa using (tendsto_normRatio r).mul hD
  · have hN : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [h n]
    field_simp
    ring




theorem exists_le_of_moment_recursion {Z : ℕ → ℝ} {C A : ℝ} {r : ℕ} (hC : (r : ℝ) / 2 < C)
    (hZ : ∀ n, 0 ≤ Z n)
    (h : ∀ n : ℕ, Z (n + 1) ≤ normRatio r n *
      ((1 - C * ((n : ℝ) + 1)⁻¹ + A * (((n : ℝ) + 1)⁻¹) ^ 2) * Z n + A * ((n : ℝ) + 1)⁻¹)) :
    ∃ B, ∀ n, Z n ≤ B := by
  set e : ℝ := (C - r / 2) / 2 with he
  have he0 : 0 < e := by
    rw [he]
    linarith
  have h1 : Tendsto (fun n : ℕ => C * normRatio r n - ((n : ℝ) + 1) * (normRatio r n - 1) -
      normRatio r n * A * ((n : ℝ) + 1)⁻¹) atTop (𝓝 (C - r / 2)) := by
    have h2 := (((tendsto_normRatio r).const_mul C).sub (tendsto_mul_normRatio_sub_one r)).sub
      (((tendsto_normRatio r).mul_const A).mul tendsto_inv_succ)
    simpa using h2
  have h2 : Tendsto (fun n : ℕ => normRatio r n * A) atTop (𝓝 A) := by
    simpa using (tendsto_normRatio r).mul_const A
  have h3 := (h1.eventually_const_lt (show e < C - r / 2 by linarith)).and
    ((h2.eventually_lt_const (show A < |A| + 1 by linarith [le_abs_self A])).and
      (eventually_mul_inv_succ_le_one e))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h3
  have h4 := le_max_of_recursion (x := Z) (c := e) (e := |A| + 1) (n₀ := n₀) he0
    (fun n hn => (hn₀ n hn).2.2) fun n hn => by
      obtain ⟨h5, h6, -⟩ := hn₀ n hn
      have hN : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hN' : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h7 : normRatio r n *
          ((1 - C * ((n : ℝ) + 1)⁻¹ + A * (((n : ℝ) + 1)⁻¹) ^ 2) * Z n + A * ((n : ℝ) + 1)⁻¹) =
          (1 - (C * normRatio r n - ((n : ℝ) + 1) * (normRatio r n - 1) -
            normRatio r n * A * ((n : ℝ) + 1)⁻¹) * ((n : ℝ) + 1)⁻¹) * Z n +
            ((n : ℝ) + 1)⁻¹ * (normRatio r n * A) := by
        field_simp
        ring
      refine (h n).trans (h7.le.trans (add_le_add ?_ ?_))
      · exact mul_le_mul_of_nonneg_right
          (sub_le_sub_left (mul_le_mul_of_nonneg_right h5.le hN.le) 1) (hZ n)
      · exact mul_le_mul_of_nonneg_left h6.le hN.le
  refine ⟨max (max (Z n₀) ((|A| + 1) / e)) (∑ i ∈ range n₀, Z i), fun n => ?_⟩
  rcases le_or_gt n₀ n with hn | hn
  · exact (h4 n hn).trans (le_max_left _ _)
  · exact (single_le_sum (fun i _ => hZ i) (mem_range.2 hn)).trans (le_max_right _ _)

end CovarianceLoss.ChungLimit
