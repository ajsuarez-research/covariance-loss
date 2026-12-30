import CovarianceLoss.ChungLimit.ChungLemma
import CovarianceLoss.LocalizedSampling.BergerLimit
import CovarianceLoss.LocalizedSampling.WeightedAverage















namespace CovarianceLoss.BergerCorollary

open Finset Set LocalizedSampling SpectralCollapse
open scoped Topology

section Powers

 
theorem algPow_sub_smul_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) (c : ℝ) {s : ℝ} (hs : 0 < s) : algPow (A - c • 1) s = s ^ (-c) • algPow A s := by
  have : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have h1 : Real.log s • (A - c • 1) = Real.log s • A + algebraMap ℝ 𝔸 (Real.log s * -c) := by
    rw [smul_sub, sub_eq_add_neg, Algebra.algebraMap_eq_smul_one, smul_smul, mul_neg, neg_smul]
  have h2 : NormedSpace.exp (algebraMap ℝ 𝔸 (Real.log s * -c)) = algebraMap ℝ 𝔸 (s ^ (-c)) := by
    rw [← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Real.rpow_def_of_pos hs]
  rw [algPow, h1, NormedSpace.exp_add_of_commute (Algebra.commutes _ _).symm, h2, algPow,
    ← Algebra.commutes]
  exact (Algebra.smul_def _ _).symm

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {Γ Λ : H →L[ℝ] H} {γ α κ s t : ℝ}

omit [CompleteSpace H] in
 
theorem norm_algPow_le_rpow
    (hΓ : ∀ u : ℝ, 0 < u → ‖NormedSpace.exp (u • (-Γ))‖ < Real.exp (-(γ * u)))
    (hs : s ∈ Ioc (0 : ℝ) 1) : ‖algPow Γ s‖ ≤ s ^ γ := by
  rcases hs.2.eq_or_lt with rfl | h1
  · rw [algPow_one, Real.one_rpow]
    exact ContinuousLinearMap.norm_id_le
  · have h2 := (hΓ (-Real.log s) (neg_pos.2 (Real.log_neg hs.1 h1))).le
    rw [neg_smul_neg] at h2
    refine h2.trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hs.1]
    congr 1
    ring

 
theorem norm_algPow_shift_le (hΓ : ∀ s ∈ Ioc (0 : ℝ) 1, ‖algPow Γ s‖ ≤ s ^ γ) (c : ℝ)
    (hs : s ∈ Ioc (0 : ℝ) 1) : ‖algPow (Γ - c • 1) s‖ ≤ s ^ (γ - c) := by
  rw [algPow_sub_smul_one Γ c hs.1, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _),
    sub_eq_neg_add, Real.rpow_add hs.1]
  exact mul_le_mul_of_nonneg_left (hΓ s hs) (Real.rpow_nonneg hs.1.le _)

 
theorem hasDerivAt_algPow (D : H →L[ℝ] H) (hs : 0 < s) :
    HasDerivAt (algPow D) (D * algPow (D - 1) s) s := by
  have h := (hasDerivAt_exp_smul_const' D (Real.log s)).scomp s (Real.hasDerivAt_log hs.ne')
  rw [algPow_sub_one D hs, mul_smul_comm]
  exact h

theorem norm_deriv_algPow_le (hΛ : ∀ s ∈ Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ α)
    (hs : s ∈ Ioc (0 : ℝ) 1) : ‖Λ * algPow (Λ - 1) s‖ ≤ ‖Λ‖ * s ^ (α - 1) := by
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [algPow_sub_one Λ hs.1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.1.le),
    Real.rpow_sub_one hs.1.ne', div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hΛ s hs) (inv_nonneg.2 hs.1.le)

theorem norm_algPow_sub_le (hα : α ≤ 0) (hΛ : ∀ s ∈ Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ α)
    (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1) :
    ‖algPow Λ t - algPow Λ s‖ ≤ ‖Λ‖ * s ^ (α - 1) * (t - s) := by
  have hd (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivWithinAt (algPow Λ) (Λ * algPow (Λ - 1) u) (Icc s t) u :=
    (hasDerivAt_algPow Λ (hs.trans_le hu.1)).hasDerivWithinAt
  have hb (u : ℝ) (hu : u ∈ Icc s t) : ‖Λ * algPow (Λ - 1) u‖ ≤ ‖Λ‖ * s ^ (α - 1) := by
    refine (norm_deriv_algPow_le hΛ ⟨hs.trans_le hu.1, hu.2.trans ht⟩).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs hu.1 (by linarith))
      (norm_nonneg _)
  have h := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
  rwa [Real.norm_of_nonneg (sub_nonneg.2 hst)] at h



theorem norm_algPow_sub_le_rpow (hα : α ≤ 0)
    (hΛ : ∀ s ∈ Ioc (0 : ℝ) 1, ‖algPow Λ s‖ ≤ s ^ α) (hκ : κ ∈ Icc (0 : ℝ) 1) (hs : 0 < s)
    (hst : s ≤ t) (ht : t ≤ 1) :
    ‖algPow Λ t - algPow Λ s‖ ≤ (2 + ‖Λ‖) * (s ^ (α - κ) * (t - s) ^ κ) := by
  have hts := sub_nonneg.2 hst
  set u := (t - s) / s with hu
  have hu0 : 0 ≤ u := div_nonneg hts hs.le
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have e : s ^ (α - κ) * (t - s) ^ κ = s ^ α * u ^ κ := by
    rw [hu, Real.div_rpow hts hs.le, Real.rpow_sub hs]
    ring
  rw [e]
  rcases le_total u 1 with h1 | h1
  · have h2 : u ≤ u ^ κ := by
      rcases hu0.eq_or_lt with h0 | h0
      · rw [← h0]
        exact Real.rpow_nonneg le_rfl _
      · calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
          _ ≤ u ^ κ := Real.rpow_le_rpow_of_exponent_ge h0 h1 hκ.2
    refine (norm_algPow_sub_le hα hΛ hs hst ht).trans ?_
    have e2 : ‖Λ‖ * s ^ (α - 1) * (t - s) = ‖Λ‖ * (s ^ α * u) := by
      rw [hu, Real.rpow_sub_one hs.ne']
      ring
    rw [e2]
    refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h2 hsα.le)
      (mul_nonneg hsα.le hu0) (by positivity)
  · have h2 : 1 ≤ u ^ κ := Real.one_le_rpow h1 hκ.1
    have h3 : ‖algPow Λ t‖ ≤ s ^ α :=
      (hΛ t ⟨hs.trans_le hst, ht⟩).trans (Real.rpow_le_rpow_of_nonpos hs hst hα)
    have h4 := hΛ s ⟨hs, hst.trans ht⟩
    calc ‖algPow Λ t - algPow Λ s‖ ≤ s ^ α + s ^ α := (norm_sub_le _ _).trans (add_le_add h3 h4)
      _ = 2 * (s ^ α * 1) := by ring
      _ ≤ (2 + ‖Λ‖) * (s ^ α * u ^ κ) :=
          mul_le_mul (by linarith [norm_nonneg Λ]) (mul_le_mul_of_nonneg_left h2 hsα.le)
            (by positivity) (by positivity)

end Powers

section Sums

 
theorem sum_antitone_mul_le {w a : ℕ → ℝ} {c : ℝ} (hw : Antitone w)
    (ha : ∀ n, ∑ k ∈ range n, a k ≤ c * n) (h0 : ∀ n, 0 ≤ w n) (n : ℕ) :
    ∑ k ∈ range n, w k * a k ≤ c * ∑ k ∈ range n, w k := by
  have h (n : ℕ) : w n * (c * n - ∑ k ∈ range n, a k) ≤
      c * ∑ k ∈ range n, w k - ∑ k ∈ range n, w k * a k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := mul_le_mul_of_nonneg_right (hw n.le_succ) (sub_nonneg.2 (ha (n + 1)))
      refine h1.trans ?_
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      push_cast
      nlinarith [ih]
  have h1 := h n
  have h2 := mul_nonneg (h0 n) (sub_nonneg.2 (ha n))
  linarith

 
theorem sum_rpow_sub_one_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1) ^ (a - 1) ≤ (n : ℝ) ^ a / a := by
  rw [le_div_iff₀ ha, sum_mul]
  have h1 : ∑ k ∈ range n, ((k : ℝ) + 1) ^ (a - 1) * a ≤
      ∑ k ∈ range n, (((k + 1 : ℕ) : ℝ) ^ a - (k : ℝ) ^ a) := by
    refine sum_le_sum fun k _ => ?_
    have h2 := mul_rpow_sub_one_le ha.le ha1 k
    push_cast
    linarith
  refine h1.trans (le_of_eq ?_)
  rw [sum_range_sub (fun k : ℕ => (k : ℝ) ^ a), Nat.cast_zero, Real.zero_rpow ha.ne', sub_zero]



theorem sum_rpow_neg_mul_le {a : ℕ → ℝ} {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hp1 : p < 1)
    (ha : ∀ n, ∑ k ∈ range n, a k ≤ c * n) (n : ℕ) :
    ∑ k ∈ range n, (((k : ℝ) + 1) / n) ^ (-p) * a k ≤ c / (1 - p) * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : Antitone fun k : ℕ => ((k : ℝ) + 1) ^ (-p) := fun i j hij =>
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
  have h1 := sum_antitone_mul_le hw ha (fun k => Real.rpow_nonneg (by positivity) _) n
  have h2 := sum_rpow_sub_one_le (a := 1 - p) (by linarith) (by linarith) n
  rw [show 1 - p - 1 = -p by ring] at h2
  have e : ∑ k ∈ range n, (((k : ℝ) + 1) / n) ^ (-p) * a k =
      (n : ℝ) ^ p * ∑ k ∈ range n, ((k : ℝ) + 1) ^ (-p) * a k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Real.div_rpow (by positivity) hn'.le, Real.rpow_neg hn'.le, div_inv_eq_mul]
    ring
  have h3 : (n : ℝ) ^ p * (n : ℝ) ^ (1 - p) = n := by
    rw [← Real.rpow_add hn', add_sub_cancel, Real.rpow_one]
  rw [e]
  have h4 : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn' p
  calc (n : ℝ) ^ p * ∑ k ∈ range n, ((k : ℝ) + 1) ^ (-p) * a k
      ≤ (n : ℝ) ^ p * (c * ((n : ℝ) ^ (1 - p) / (1 - p))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hc)) h4.le
    _ = c / (1 - p) * ((n : ℝ) ^ p * (n : ℝ) ^ (1 - p)) := by ring
    _ = _ := by rw [h3]

end Sums

end CovarianceLoss.BergerCorollary
