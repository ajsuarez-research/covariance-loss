import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.Logarithm
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

















namespace CovarianceLoss.ExternalLimit

open Filter Finset
open scoped Topology

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

 
theorem log_one_sub_eq_tsum (y : 𝔸) :
    NormedSpace.log (1 - y) = -∑' n : ℕ, ((n : ℝ)⁻¹) • y ^ n := by
  rw [show NormedSpace.log (1 - y) = ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) / n) • (1 - y - 1) ^ n from
    congrFun (NormedSpace.log_eq_tsum (𝔸 := 𝔸) ℝ) (1 - y), ← tsum_neg]
  refine tsum_congr fun n => ?_
  have h1 : (1 - y - 1 : 𝔸) = -y := by abel
  rw [h1]
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_pow, pow_succ, hn.neg_one_pow]
    simp [div_eq_mul_inv]
  · rw [hn.neg_pow, pow_succ, hn.neg_one_pow]
    simp [div_eq_mul_inv]

 
theorem summable_inv_smul_pow [CompleteSpace 𝔸] {y : 𝔸} (hy : ‖y‖ < 1) :
    Summable fun n : ℕ => ((n : ℝ)⁻¹) • y ^ n := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg y) hy) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [norm_smul, norm_inv, Real.norm_natCast]
    have h1 : ((n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    calc (n : ℝ)⁻¹ * ‖y ^ n‖ ≤ 1 * ‖y‖ ^ n :=
          mul_le_mul h1 (norm_pow_le' y hn) (norm_nonneg _) zero_le_one
      _ = ‖y‖ ^ n := one_mul _



theorem norm_log_one_sub_add_le [CompleteSpace 𝔸] {y : 𝔸} (hy : ‖y‖ ≤ 1 / 2) :
    ‖NormedSpace.log (1 - y) + y‖ ≤ ‖y‖ ^ 2 := by
  have hy1 : ‖y‖ < 1 := by linarith
  have h2 := (hasSum_nat_add_iff' 2).2 (summable_inv_smul_pow hy1).hasSum
  have e1 : ∑ i ∈ range 2, ((i : ℝ)⁻¹) • y ^ i = y := by simp [sum_range_succ]
  have h3 : ∑' n : ℕ, ((n : ℝ)⁻¹) • y ^ n - ∑ i ∈ range 2, ((i : ℝ)⁻¹) • y ^ i =
      -(NormedSpace.log (1 - y) + y) := by
    rw [e1, log_one_sub_eq_tsum]
    abel
  rw [h3] at h2
  rw [← norm_neg]
  have hg : HasSum (fun n : ℕ => ‖y‖ ^ 2 / 2 * ‖y‖ ^ n) (‖y‖ ^ 2 / 2 * (1 - ‖y‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg y) hy1).mul_left _
  refine (h2.norm_le_of_bounded hg fun n => ?_).trans ?_
  · rw [norm_smul, norm_inv, Real.norm_natCast]
    have h4 : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      refine inv_anti₀ (by norm_num) ?_
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc ((n + 2 : ℕ) : ℝ)⁻¹ * ‖y ^ (n + 2)‖ ≤ 1 / 2 * ‖y‖ ^ (n + 2) :=
          mul_le_mul h4 (norm_pow_le' y (by omega)) (norm_nonneg _) (by norm_num)
      _ = ‖y‖ ^ 2 / 2 * ‖y‖ ^ n := by ring
  · have h5 : (1 - ‖y‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc ‖y‖ ^ 2 / 2 * (1 - ‖y‖)⁻¹ ≤ ‖y‖ ^ 2 / 2 * 2 :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = ‖y‖ ^ 2 := by ring

 
theorem hasDerivAt_tsum_inv_smul_pow [CompleteSpace 𝔸] {y : 𝔸} {t : ℝ} (ht : |t| * ‖y‖ < 1) :
    HasDerivAt (fun s : ℝ => ∑' n : ℕ, ((n : ℝ)⁻¹) • (s • y) ^ n)
      (y * ∑' k : ℕ, (t • y) ^ k) t := by
  obtain ⟨r, htr, hr⟩ : ∃ r : ℝ, |t| < r ∧ r * ‖y‖ < 1 := by
    rcases eq_or_ne ‖y‖ 0 with h0 | h0
    · exact ⟨|t| + 1, by linarith, by rw [h0, mul_zero]; exact zero_lt_one⟩
    · have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm h0)
      obtain ⟨r, h1, h2⟩ := exists_between ((lt_div_iff₀ hpos).2 ht)
      exact ⟨r, h1, (lt_div_iff₀ hpos).1 h2⟩
  have hr0 : 0 < r := (abs_nonneg t).trans_lt htr
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun n => ‖y‖ * (r * ‖y‖) ^ (n - 1) := ⟨_, rfl⟩
  have hu_sum : Summable u := by
    refine (summable_nat_add_iff 1).1 ?_
    have h := (summable_geometric_of_lt_one (by positivity) hr).mul_left ‖y‖
    rw [hu]
    simpa using h
  have hg (n : ℕ) (s : ℝ) : HasDerivAt (fun s : ℝ => ((n : ℝ)⁻¹) • (s • y) ^ n)
      (((n : ℝ)⁻¹ * (n * s ^ (n - 1))) • y ^ n) s := by
    have h1 := ((hasDerivAt_pow n s).const_mul (n : ℝ)⁻¹).smul_const (y ^ n)
    have e : (fun s : ℝ => ((n : ℝ)⁻¹) • (s • y) ^ n) =
        fun x : ℝ => ((n : ℝ)⁻¹ * x ^ n) • y ^ n :=
      funext fun σ => by rw [smul_pow, smul_smul]
    rw [e]
    exact h1
  have hg' (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo (-r) r) :
      ‖((n : ℝ)⁻¹ * (n * s ^ (n - 1))) • y ^ n‖ ≤ u n := by
    rw [hu]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have h1 : (n : ℝ)⁻¹ * (n * s ^ (n - 1)) = s ^ (n - 1) := by field_simp
      have hs' : |s| ≤ r := (abs_lt.2 hs).le
      rw [h1, norm_smul, norm_pow, Real.norm_eq_abs]
      calc |s| ^ (n - 1) * ‖y ^ n‖ ≤ r ^ (n - 1) * ‖y‖ ^ n :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg s) hs' _) (norm_pow_le' y hn)
              (norm_nonneg _) (by positivity)
        _ = ‖y‖ * (r * ‖y‖) ^ (n - 1) := by
            obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
            rw [Nat.add_sub_cancel]
            ring
  have h0 : Summable fun n : ℕ => ((n : ℝ)⁻¹) • ((0 : ℝ) • y) ^ n :=
    summable_inv_smul_pow (by rw [zero_smul, norm_zero]; exact zero_lt_one)
  have hmem : t ∈ Set.Ioo (-r) r := abs_lt.1 htr
  have hmem0 : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr0⟩
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) (s : ℝ) =>
      ((n : ℝ)⁻¹) • (s • y) ^ n) (g' := fun (n : ℕ) (s : ℝ) =>
      ((n : ℝ)⁻¹ * (n * s ^ (n - 1))) • y ^ n) hu_sum isOpen_Ioo isPreconnected_Ioo
    (fun n s _ => hg n s) hg' hmem0 h0 hmem
  have hty : ‖t • y‖ < 1 := by rwa [norm_smul, Real.norm_eq_abs]
  have hsm : Summable fun n : ℕ => ((n : ℝ)⁻¹ * (n * t ^ (n - 1))) • y ^ n :=
    Summable.of_norm_bounded hu_sum fun n => hg' n t hmem
  have hsum : ∑' n : ℕ, ((n : ℝ)⁻¹ * (n * t ^ (n - 1))) • y ^ n =
      y * ∑' k : ℕ, (t • y) ^ k := by
    rw [hsm.tsum_eq_zero_add, ← (summable_geometric_of_norm_lt_one hty).tsum_mul_left]
    simp only [Nat.cast_zero, inv_zero, zero_mul, zero_smul, zero_add]
    refine tsum_congr fun k => ?_
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : ((k + 1 : ℕ) : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) * t ^ (k + 1 - 1)) = t ^ k := by
      rw [Nat.add_sub_cancel]
      field_simp
    rw [h1, smul_pow, pow_succ', mul_smul_comm]
  rw [hsum] at key
  exact key



theorem hasDerivAt_log_one_sub_smul [CompleteSpace 𝔸] {y : 𝔸} {t : ℝ} (ht : |t| * ‖y‖ < 1) :
    HasDerivAt (fun s : ℝ => NormedSpace.log (1 - s • y)) (-(y * ∑' k : ℕ, (t • y) ^ k)) t := by
  have h := (hasDerivAt_tsum_inv_smul_pow ht).neg
  have e : (fun s : ℝ => NormedSpace.log (1 - s • y)) =
      fun s : ℝ => -∑' n : ℕ, ((n : ℝ)⁻¹) • (s • y) ^ n :=
    funext fun s => log_one_sub_eq_tsum (s • y)
  rw [e]
  exact h

theorem commute_one_sub_smul (y : 𝔸) (s t : ℝ) : Commute (1 - s • y) (1 - t • y) :=
  (Commute.one_left _).sub_left
    ((Commute.one_right _).sub_right (((Commute.refl y).smul_left s).smul_right t))



theorem exp_neg_log_one_sub_mul [CompleteSpace 𝔸] {y : 𝔸} (hy : ‖y‖ < 1) :
    NormedSpace.exp (-NormedSpace.log (1 - y)) * (1 - y) = 1 := by
  have : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  obtain ⟨L, hL⟩ : ∃ L : ℝ → 𝔸, L = fun s => NormedSpace.log (1 - s • y) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ → 𝔸, K = fun s => NormedSpace.exp (-L s) * (1 - s • y) := ⟨_, rfl⟩
  have hcomm (s t : ℝ) : Commute (L s) (L t) := by
    rw [hL]
    exact (commute_one_sub_smul y s t).log
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt K 0 t := by
    have ht' : |t| * ‖y‖ < 1 := by
      have h1 : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
      calc |t| * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ < 1 := by rwa [one_mul]
    have hty : ‖t • y‖ < 1 := by rwa [norm_smul, Real.norm_eq_abs]
    obtain ⟨G, hG⟩ : ∃ G : 𝔸, G = ∑' k : ℕ, (t • y) ^ k := ⟨_, rfl⟩
    have hLd : HasDerivAt L (-(y * G)) t := by
      rw [hL, hG]
      exact hasDerivAt_log_one_sub_smul ht'
    have hφ : HasDerivAt (fun s => L t - L s) (y * G) t := by
      have h := hLd.const_sub (L t)
      rwa [neg_neg] at h
    have hexp : HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (L t - L t) := by
      rw [sub_self]
      exact hasFDerivAt_exp_zero
    have hcomp : HasDerivAt (fun s => NormedSpace.exp (L t - L s)) (y * G) t := by
      have h := HasFDerivAt.comp_hasDerivAt (l := NormedSpace.exp) (l' := (1 : 𝔸 →L[ℝ] 𝔸))
        (f := fun s => L t - L s) t hexp hφ
      exact h
    have hP : HasDerivAt (fun s => NormedSpace.exp (-L s))
        (NormedSpace.exp (-L t) * (y * G)) t := by
      have h1 := hcomp.const_mul (NormedSpace.exp (-L t))
      have e : (fun s => NormedSpace.exp (-L s)) =
          fun s => NormedSpace.exp (-L t) * NormedSpace.exp (L t - L s) := by
        funext s
        rw [← NormedSpace.exp_add_of_commute
          (((hcomm t t).neg_left).sub_right ((hcomm t s).neg_left))]
        congr 1
        abel
      rw [e]
      exact h1
    have hu : HasDerivAt (fun s : ℝ => 1 - s • y) (-y) t := by
      have h := ((hasDerivAt_id t).smul_const y).const_sub 1
      rwa [one_smul] at h
    have hK' := hP.mul hu
    have hz : NormedSpace.exp (-L t) * (y * G) * (1 - t • y) + NormedSpace.exp (-L t) * -y =
        0 := by
      have hG1 : G * (1 - t • y) = 1 := by
        rw [hG]
        exact geom_series_mul_neg (t • y) hty
      rw [mul_assoc, mul_assoc, hG1, mul_one, mul_neg, add_neg_cancel]
    rw [hz] at hK'
    rw [hK]
    exact hK'
  have hconst := constant_of_has_deriv_right_zero (f := K) (a := 0) (b := 1)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have hK1 : K 1 = NormedSpace.exp (-NormedSpace.log (1 - y)) * (1 - y) := by
    rw [hK, hL]
    simp
  have hK0 : K 0 = 1 := by
    rw [hK, hL]
    simp
  rw [← hK1, hconst, hK0]



theorem exp_log_one_sub [CompleteSpace 𝔸] {y : 𝔸} (hy : ‖y‖ < 1) :
    NormedSpace.exp (NormedSpace.log (1 - y)) = 1 - y := by
  have : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have h1 := exp_neg_log_one_sub_mul hy
  have h2 : NormedSpace.exp (NormedSpace.log (1 - y)) *
      NormedSpace.exp (-NormedSpace.log (1 - y)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
      NormedSpace.exp_zero]
  calc NormedSpace.exp (NormedSpace.log (1 - y))
      = NormedSpace.exp (NormedSpace.log (1 - y)) *
          (NormedSpace.exp (-NormedSpace.log (1 - y)) * (1 - y)) := by rw [h1, mul_one]
    _ = 1 - y := by rw [← mul_assoc, h2, one_mul]

 
theorem exp_log_of_norm_sub_one_lt [CompleteSpace 𝔸] {x : 𝔸} (hx : ‖x - 1‖ < 1) :
    NormedSpace.exp (NormedSpace.log x) = x := by
  have h := exp_log_one_sub (y := 1 - x) (by rwa [← norm_neg, neg_sub])
  rwa [sub_sub_cancel] at h

end CovarianceLoss.ExternalLimit
