import CovarianceLoss.PersistentCoverage.TangentTheorem


















namespace CovarianceLoss.PersistentCoverage

open Filter Matrix
open CovarianceLoss.CovarianceOrder CovarianceLoss.SpectralCollapse
open scoped Topology

variable {E : Type*} [Fintype E] [DecidableEq E]



theorem fisher_score {q v : E → ℝ} (hq : ∀ i, 0 < q i) (hv : ∑ i, v i = 0) (x : E) :
    ∑ j, ((if j = x then 1 else 0) - q j) * v j / q j = v x / q x := by
  have h1 (j : E) : ((if j = x then 1 else 0) - q j) * v j / q j =
      (if j = x then v j / q j else 0) - v j := by
    have h2 := (hq j).ne'
    split_ifs
    · field_simp
    · field_simp
      ring
  simp only [h1, Finset.sum_sub_distrib, hv, sub_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

 
theorem score_mean {p : E → ℝ} (hp : ∑ i, p i = 1) (q : E → ℝ) (j : E) :
    ∑ x, p x * ((if j = x then 1 else 0) - q j) = p j - q j := by
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.sum_mul, hp, one_mul]

 
theorem score_covariance {p : E → ℝ} (hp : ∑ i, p i = 1) (q : E → ℝ) (i j : E) :
    ∑ x, p x * ((((if i = x then 1 else 0) - q i) - (p i - q i)) *
      (((if j = x then 1 else 0) - q j) - (p j - q j))) = probabilityCovariance p i j := by
  have h1 (x : E) : p x * ((((if i = x then 1 else 0) - q i) - (p i - q i)) *
      (((if j = x then 1 else 0) - q j) - (p j - q j))) =
        (if i = x then (if j = x then p x else 0) else 0) - (if i = x then p x else 0) * p j -
          p i * (if j = x then p x else 0) + p x * (p i * p j) := by
    split_ifs <;> ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.sum_mul, ← Finset.mul_sum, hp, one_mul]
  rw [probabilityCovariance, Matrix.sub_apply, diagonal_apply, vecMulVec_apply]
  by_cases h2 : i = j
  · simp [h2]
  · rw [ite_eq_right h2, ite_eq_right (Ne.symm h2)]
    ring




theorem variance_sub_variance_mulVec {p : E → ℝ} (hp0 : ∀ i, 0 ≤ p i) {K : Matrix E E ℝ}
    (hK : K ∈ rowStochastic ℝ E) (hstat : Kᵀ *ᵥ p = p) (f : E → ℝ) :
    ∑ i, p i * (f i - ∑ j, p j * f j) ^ 2 -
        ∑ i, p i * ((K *ᵥ f) i - ∑ j, p j * (K *ᵥ f) j) ^ 2 =
      ∑ i, p i * ∑ j, K i j * (f j - (K *ᵥ f) i) ^ 2 ∧
    0 ≤ ∑ i, p i * ∑ j, K i j * (f j - (K *ᵥ f) i) ^ 2 := by
  have hrow := sum_row_of_mem_rowStochastic hK
  have hnn (i j : E) : 0 ≤ K i j := nonneg_of_mem_rowStochastic hK
  have hbal (g : E → ℝ) : ∑ i, p i * ∑ j, K i j * g j = ∑ j, p j * g j := by
    have h1 (j : E) : ∑ i, p i * K i j = p j := by
      have h2 := congrFun hstat j
      simpa only [mulVec, dotProduct, transpose_apply, mul_comm] using h2
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h1 j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmean : ∑ j, p j * (K *ᵥ f) j = ∑ j, p j * f j := hbal f
  refine ⟨?_, Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (sq_nonneg _))⟩
  rw [hmean]
  set μ := ∑ j, p j * f j with hμ
  rw [← hbal fun j => (f j - μ) ^ 2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub]
  congr 1
  have h3 : ∑ j, K i j * f j = (K *ᵥ f) i := rfl
  have h4 (j : E) : K i j * (f j - μ) ^ 2 = K i j * (f j - (K *ᵥ f) i) ^ 2 +
      2 * ((K *ᵥ f) i - μ) * (K i j * f j) - 2 * ((K *ᵥ f) i - μ) * (K *ᵥ f) i * K i j +
        ((K *ᵥ f) i - μ) ^ 2 * K i j := by ring
  simp only [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i, h3]
  ring



theorem tendsto_gain_ratio {a : ℝ} (ha : 0 < a) : Tendsto (fun n : ℕ =>
    (1 / (a + n + 1) - 1 / (a + (n + 1 : ℕ) + 1)) / (1 / (a + n + 1)) ^ 2) atTop (𝓝 1) := by
  have h1 (n : ℕ) : (1 / (a + n + 1) - 1 / (a + (n + 1 : ℕ) + 1)) / (1 / (a + n + 1)) ^ 2 =
      1 - 1 / (a + 1 + 1 + n) := by
    have h2 : (0 : ℝ) < a + n + 1 := by positivity
    have h3 : (0 : ℝ) < a + 1 + 1 + n := by positivity
    push_cast
    field_simp
    ring
  simp only [h1]
  have h4 : Tendsto (fun n : ℕ => 1 / (a + 1 + 1 + n)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  simpa using h4.const_sub 1



theorem tendsto_gain_ratio_rpow {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) : Tendsto (fun n : ℕ =>
    (((n : ℝ) + 1) ^ (-ζ) - ((n : ℝ) + 1 + 1) ^ (-ζ)) / (((n : ℝ) + 1) ^ (-ζ)) ^ 2) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ => ζ * ((n : ℝ) + 1) ^ (-(1 - ζ))) atTop (𝓝 0) := by
    have h3 := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ζ)).comp
      (tendsto_atTop_add_const_right _ (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using h3.const_mul ζ
  refine squeeze_zero (fun n => ?_) (fun n => ?_) h2
  · have hx : (0 : ℝ) < n + 1 := by positivity
    refine div_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)
    exact Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith)
  · have hx : (0 : ℝ) < n + 1 := by positivity
    set x : ℝ := n + 1 with hxdef
    have hu : 0 < x ^ ζ := Real.rpow_pos_of_pos hx _
    have hw : 0 < (x + 1) ^ ζ := Real.rpow_pos_of_pos (by linarith) _
    have h3 : (x + 1) ^ ζ ≤ x ^ ζ + ζ * x ^ (-(1 - ζ)) := by
      have h4 : x + 1 = x * (1 + 1 / x) := by field_simp
      have h5 := rpow_one_add_le_one_add_mul_self (s := 1 / x) (p := ζ)
        (by linarith [one_div_pos.2 hx]) h0 h1.le
      have h6 : x ^ (-(1 - ζ)) = x ^ ζ * (1 / x) := by
        rw [neg_sub, Real.rpow_sub hx, Real.rpow_one]
        ring
      rw [h4, Real.mul_rpow hx.le (by positivity), h6]
      calc x ^ ζ * (1 + 1 / x) ^ ζ ≤ x ^ ζ * (1 + ζ * (1 / x)) :=
            mul_le_mul_of_nonneg_left h5 hu.le
        _ = x ^ ζ + ζ * (x ^ ζ * (1 / x)) := by ring
    have h7 : (x ^ (-ζ) - (x + 1) ^ (-ζ)) / (x ^ (-ζ)) ^ 2 =
        x ^ ζ * ((x + 1) ^ ζ - x ^ ζ) / (x + 1) ^ ζ := by
      rw [Real.rpow_neg hx.le, Real.rpow_neg (by linarith)]
      field_simp
    have h8 : x ^ ζ ≤ (x + 1) ^ ζ := Real.rpow_le_rpow hx.le (by linarith) h0
    rw [h7, div_le_iff₀ hw]
    have h9 : x ^ ζ * ((x + 1) ^ ζ - x ^ ζ) ≤ (x + 1) ^ ζ * (ζ * x ^ (-(1 - ζ))) :=
      mul_le_mul h8 (by linarith) (sub_nonneg.2 h8) hw.le
    linarith [mul_comm ((x + 1) ^ ζ) (ζ * x ^ (-(1 - ζ)))]

end CovarianceLoss.PersistentCoverage
