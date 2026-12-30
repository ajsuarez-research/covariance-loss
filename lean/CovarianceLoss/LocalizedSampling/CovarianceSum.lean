import CovarianceLoss.ExternalLimit.MartingaleSum
import CovarianceLoss.LocalizedSampling.ProductExpansion
import CovarianceLoss.LocalizedSampling.WeightedAverage
import CovarianceLoss.SpectralCollapse.LimitCovariance
import Mathlib.MeasureTheory.Function.JacobianOneDim

















namespace CovarianceLoss.LocalizedSampling

open Finset Filter MeasureTheory SpectralCollapse
open scoped Topology RealInnerProductSpace

section Form

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

 
noncomputable def sandwichForm (Γ : H →L[ℝ] H) (u : H) (T : H →L[ℝ] H) : ℝ :=
  ⟪star T u, Γ (star T u)⟫

theorem abs_sandwichForm_le (Γ : H →L[ℝ] H) (u : H) (T : H →L[ℝ] H) :
    |sandwichForm Γ u T| ≤ ‖Γ‖ * ‖u‖ ^ 2 * ‖T‖ ^ 2 := by
  have h1 : ‖star T u‖ ≤ ‖T‖ * ‖u‖ := by
    have h := (star T).le_opNorm u
    rwa [ExternalLimit.norm_star_eq] at h
  have h2 : ‖Γ (star T u)‖ ≤ ‖Γ‖ * (‖T‖ * ‖u‖) :=
    (Γ.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  calc |sandwichForm Γ u T| ≤ ‖star T u‖ * ‖Γ (star T u)‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖u‖) * (‖Γ‖ * (‖T‖ * ‖u‖)) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem sandwichForm_smul (Γ : H →L[ℝ] H) (u : H) (c : ℝ) (T : H →L[ℝ] H) :
    sandwichForm Γ u (c • T) = c ^ 2 * sandwichForm Γ u T := by
  have h : star (c • T) u = c • star T u := by
    rw [star_smul, star_trivial]
    rfl
  rw [sandwichForm, h, map_smul, real_inner_smul_left, real_inner_smul_right, sandwichForm]
  ring

theorem sandwichForm_sub (Γ Γ' : H →L[ℝ] H) (u : H) (T : H →L[ℝ] H) :
    sandwichForm Γ u T - sandwichForm Γ' u T = sandwichForm (Γ - Γ') u T := by
  have h : (Γ - Γ') (star T u) = Γ (star T u) - Γ' (star T u) := rfl
  rw [sandwichForm, sandwichForm, sandwichForm, h, inner_sub_right]

theorem abs_sandwichForm_sub_le (Γ : H →L[ℝ] H) (u : H) (T T' : H →L[ℝ] H) :
    |sandwichForm Γ u T - sandwichForm Γ u T'| ≤ ‖Γ‖ * ‖u‖ ^ 2 * (‖T‖ + ‖T'‖) * ‖T - T'‖ := by
  have hn (S : H →L[ℝ] H) : ‖star S u‖ ≤ ‖S‖ * ‖u‖ := by
    have h := (star S).le_opNorm u
    rwa [ExternalLimit.norm_star_eq] at h
  have hd : star T u - star T' u = star (T - T') u := by
    rw [star_sub]
    rfl
  have e : sandwichForm Γ u T - sandwichForm Γ u T' =
      ⟪star T u, Γ (star (T - T') u)⟫ + ⟪star (T - T') u, Γ (star T' u)⟫ := by
    rw [sandwichForm, sandwichForm, ← hd, map_sub, inner_sub_right, inner_sub_left]
    ring
  rw [e]
  have h1 : |⟪star T u, Γ (star (T - T') u)⟫| ≤ (‖T‖ * ‖u‖) * (‖Γ‖ * (‖T - T'‖ * ‖u‖)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hn T) ((Γ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hn _) (norm_nonneg _))) (norm_nonneg _) (by positivity))
  have h2 : |⟪star (T - T') u, Γ (star T' u)⟫| ≤ (‖T - T'‖ * ‖u‖) * (‖Γ‖ * (‖T'‖ * ‖u‖)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hn _) ((Γ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hn _) (norm_nonneg _))) (norm_nonneg _) (by positivity))
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

theorem continuous_sandwichForm (Γ : H →L[ℝ] H) (u : H) : Continuous (sandwichForm Γ u) := by
  have h1 : Continuous fun T : H →L[ℝ] H => star T u :=
    (ContinuousLinearMap.apply ℝ H u).continuous.comp continuous_star
  exact h1.inner (Γ.continuous.comp h1)

end Form

section Power

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {A : 𝔸} {a ρ : ℝ} {N : ℕ}



theorem norm_algPow_le_rpow (h1 : ‖(1 : 𝔸)‖ ≤ 1) (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1) : ‖algPow A x‖ ≤ 2 * (a + 2) ^ ρ * x ^ ρ := by
  have hj : Tendsto (fun n : ℕ => ⌈x * (n : ℝ)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hx0)
  have hr : Tendsto (fun n : ℕ => (⌈x * (n : ℝ)⌉₊ : ℝ) / n) atTop (𝓝 x) :=
    (tendsto_nat_ceil_mul_div_atTop hx0.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : Tendsto (fun n : ℕ => ‖algPow A ((⌈x * (n : ℝ)⌉₊ : ℝ) / n)‖) atTop
      (𝓝 ‖algPow A x‖) :=
    (((continuousOn_algPow A).continuousAt (Ioi_mem_nhds hx0)).tendsto.comp hr).norm
  have hu : Tendsto (fun n : ℕ => 2 * (a + 2) ^ ρ * ((⌈x * (n : ℝ)⌉₊ : ℝ) / n) ^ ρ) atTop
      (𝓝 (2 * (a + 2) ^ ρ * x ^ ρ)) :=
    ((Real.continuousAt_rpow_const x ρ (Or.inl hx0.ne')).tendsto.comp hr).const_mul _
  refine le_of_tendsto_of_tendsto hl hu ?_
  filter_upwards [hj.eventually_ge_atTop (max N 1), eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.comp hj).eventually_ge_atTop (2 * expansionConst A a)]
    with n h2 h3 h4
  set j := ⌈x * (n : ℝ)⌉₊ with hjdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h3
  have hj1 : 1 ≤ j := (le_max_right _ _).trans h2
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hjn : j ≤ n := Nat.ceil_le.2 (mul_le_of_le_one_left hn0.le hx1)
  obtain ⟨R, hR, e⟩ := exists_stepProd_eq h1 ha hj1 hjn (A := A)
  have hR2 : ‖R‖ ≤ 1 / 2 := by
    refine hR.trans ?_
    rw [div_le_iff₀ hj0]
    have h5 : 2 * expansionConst A a ≤ (j : ℝ) := h4
    linarith
  have hP := norm_stepProd_le h1 ha hρ hc hj1 ((le_max_left _ _).trans h2) hjn
  have e2 : algPow A ((j : ℝ) / n) = stepProd A a j n - algPow A ((j : ℝ) / n) * R := by
    rw [e]
    noncomm_ring
  have h6 : ‖algPow A ((j : ℝ) / n)‖ ≤
      (a + 2) ^ ρ * ((j : ℝ) / n) ^ ρ + ‖algPow A ((j : ℝ) / n)‖ * (1 / 2) := by
    calc ‖algPow A ((j : ℝ) / n)‖ = ‖stepProd A a j n - algPow A ((j : ℝ) / n) * R‖ :=
          congrArg _ e2
      _ ≤ ‖stepProd A a j n‖ + ‖algPow A ((j : ℝ) / n) * R‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hP ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left hR2 (norm_nonneg _)))
  linarith

end Power

section Sum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A Γ : H →L[ℝ] H} {a ρ : ℝ} {N : ℕ} {u : H}

 
noncomputable def covarianceTerm (A Γ : H →L[ℝ] H) (a : ℝ) (u : H) (n k : ℕ) : ℝ :=
  n * ((a + k + 1)⁻¹ ^ 2 * sandwichForm Γ u (stepProd A a (k + 1) n))

 
theorem abs_covarianceTerm_le (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) (Γ : H →L[ℝ] H) (u : H)
    {n k : ℕ} (hk : N ≤ k) (hkn : k < n) :
    |covarianceTerm A Γ a u n k| ≤ ((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2 *
      ((n : ℝ) ^ (-(2 * ρ - 1)) * ((k : ℝ) ^ (2 * ρ - 1 - 1) * ‖Γ‖)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hN.trans hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hN.trans hk).trans hkn.le
  have h1 : ‖(1 : H →L[ℝ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 := inv_mul_norm_stepProd_le h1 ha hρ hρ1 hN hc hk hkn
  have hs : 0 ≤ (a + k + 1)⁻¹ := by positivity
  have h3 := pow_le_pow_left₀ (mul_nonneg hs (norm_nonneg _)) h2 2
  have e1 : (n : ℝ) * ((n : ℝ) ^ (-ρ)) ^ 2 = (n : ℝ) ^ (-(2 * ρ - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]
    congr 1
    push_cast
    ring
  have e2 : ((k : ℝ) ^ (ρ - 1)) ^ 2 = (k : ℝ) ^ (2 * ρ - 1 - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
    congr 1
    push_cast
    ring
  calc |covarianceTerm A Γ a u n k|
      = n * ((a + k + 1)⁻¹ ^ 2 * |sandwichForm Γ u (stepProd A a (k + 1) n)|) := by
        rw [covarianceTerm, abs_mul, abs_mul, abs_of_pos hn0, abs_of_nonneg (sq_nonneg _)]
    _ ≤ n * ((a + k + 1)⁻¹ ^ 2 * (‖Γ‖ * ‖u‖ ^ 2 * ‖stepProd A a (k + 1) n‖ ^ 2)) := by
        gcongr
        exact abs_sandwichForm_le _ _ _
    _ = (n * (‖Γ‖ * ‖u‖ ^ 2)) * ((a + k + 1)⁻¹ * ‖stepProd A a (k + 1) n‖) ^ 2 := by ring
    _ ≤ (n * (‖Γ‖ * ‖u‖ ^ 2)) * ((a + 2) ^ ρ * ((n : ℝ) ^ (-ρ) * (k : ℝ) ^ (ρ - 1))) ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = ((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2 *
          ((n * ((n : ℝ) ^ (-ρ)) ^ 2) * (((k : ℝ) ^ (ρ - 1)) ^ 2 * ‖Γ‖)) := by ring
    _ = _ := by rw [e1, e2]

 
theorem abs_covarianceSum_slice_le (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) (Γ : H →L[ℝ] H) (u : H)
    {n K : ℕ} (hK : K ≤ n) :
    |∑ k ∈ Ico N K, covarianceTerm A Γ a u n k| ≤ ((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2 * ‖Γ‖ *
      (2 / (2 * ρ - 1)) * ((K : ℝ) / n) ^ (2 * ρ - 1) := by
  have hs : 0 < 2 * ρ - 1 := by linarith
  calc |∑ k ∈ Ico N K, covarianceTerm A Γ a u n k|
      ≤ ∑ k ∈ Ico N K, |covarianceTerm A Γ a u n k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Ico N K, ((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2 *
          ((n : ℝ) ^ (-(2 * ρ - 1)) * ((k : ℝ) ^ (2 * ρ - 1 - 1) * ‖Γ‖)) :=
        sum_le_sum fun k hk => abs_covarianceTerm_le ha (by linarith) hρ1 hN hc Γ u
          (mem_Ico.1 hk).1 ((mem_Ico.1 hk).2.trans_le hK)
    _ = ((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2 * ‖Γ‖ * (n : ℝ) ^ (-(2 * ρ - 1)) *
          ∑ k ∈ Ico N K, (k : ℝ) ^ (2 * ρ - 1 - 1) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring
    _ ≤ ((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2 * ‖Γ‖ * (n : ℝ) ^ (-(2 * ρ - 1)) *
          (2 / (2 * ρ - 1) * (K : ℝ) ^ (2 * ρ - 1)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_le hs (by linarith) hN K) (by positivity)
    _ = _ := by
        rw [Real.div_rpow K.cast_nonneg n.cast_nonneg, Real.rpow_neg n.cast_nonneg]
        ring

 
noncomputable def covarianceIntegrand (A Γ : H →L[ℝ] H) (u : H) (x : ℝ) : ℝ :=
  sandwichForm Γ u (algPow (A - 1) x)

theorem continuousOn_covarianceIntegrand (A Γ : H →L[ℝ] H) (u : H) :
    ContinuousOn (covarianceIntegrand A Γ u) (Set.Ioi 0) :=
  (continuous_sandwichForm Γ u).comp_continuousOn (continuousOn_algPow _)

theorem norm_algPow_sub_one_le (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1) : ‖algPow (A - 1) x‖ ≤ 2 * (a + 2) ^ ρ * x ^ (ρ - 1) := by
  rw [algPow_sub_one A hx0, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx0.le),
    Real.rpow_sub_one hx0.ne', div_eq_inv_mul]
  have h := mul_le_mul_of_nonneg_left
    (norm_algPow_le_rpow ContinuousLinearMap.norm_id_le ha hρ hc hx0 hx1) (inv_nonneg.2 hx0.le)
  refine h.trans (le_of_eq ?_)
  ring

 
theorem integrableOn_covarianceIntegrand (ha : 0 ≤ a) (hρ : 1 / 2 < ρ)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) (Γ : H →L[ℝ] H) (u : H) :
    IntegrableOn (covarianceIntegrand A Γ u) (Set.Ioc 0 1) := by
  have h1 : IntegrableOn (fun x : ℝ => ‖Γ‖ * ‖u‖ ^ 2 * (2 * (a + 2) ^ ρ) ^ 2 * x ^ (2 * ρ - 2))
      (Set.Ioc 0 1) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (show -1 < 2 * ρ - 2 by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    exact h.const_mul _
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun x hx => hx.1
  refine h1.mono' (((continuousOn_covarianceIntegrand A Γ u).mono hsub).aestronglyMeasurable
    measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have h2 := norm_algPow_sub_one_le ha (by linarith) hc hx.1 hx.2
  have e : (x ^ (ρ - 1)) ^ 2 = x ^ (2 * ρ - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
    congr 1
    push_cast
    ring
  rw [Real.norm_eq_abs]
  calc |covarianceIntegrand A Γ u x| ≤ ‖Γ‖ * ‖u‖ ^ 2 * ‖algPow (A - 1) x‖ ^ 2 :=
        abs_sandwichForm_le _ _ _
    _ ≤ ‖Γ‖ * ‖u‖ ^ 2 * (2 * (a + 2) ^ ρ * x ^ (ρ - 1)) ^ 2 := by gcongr
    _ = _ := by
        rw [mul_pow, e]
        ring



theorem norm_scaled_stepProd_sub_le (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) {L : ℝ} (hL : 1 ≤ L)
    {n k : ℕ} (hk : (n : ℝ) / L ≤ k + 1) (hkn : k < n) :
    ‖((n : ℝ) * (a + k + 1)⁻¹) • stepProd A a (k + 1) n - algPow (A - 1) (((k : ℝ) + 1) / n)‖ ≤
      L ^ 2 * (2 * (a + 2) ^ ρ) * (expansionConst A a + a) / n := by
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hkn
  have hj0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hs : 0 < a + k + 1 := by positivity
  have h1 : ‖(1 : H →L[ℝ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hC := expansionConst_nonneg (A := A) ha
  have hx0 : 0 < ((k : ℝ) + 1) / n := by positivity
  have hx1 : ((k : ℝ) + 1) / n ≤ 1 := by
    rw [div_le_one hn0]
    exact_mod_cast hkn
  obtain ⟨R, hR, e⟩ := exists_stepProd_eq h1 ha k.succ_pos hkn (A := A)
  set P := algPow A (((k : ℝ) + 1) / n) with hP
  have hcast : ((k.succ : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hR e
  have hPn : ‖P‖ ≤ 2 * (a + 2) ^ ρ := by
    refine (norm_algPow_le_rpow h1 ha hρ hc hx0 hx1).trans ?_
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hx0.le hx1 hρ)
  have hnj : (n : ℝ) / (k + 1) ≤ L := by
    rw [div_le_iff₀ hj0]
    rw [div_le_iff₀ hL0] at hk
    linarith
  have h1j : 1 / ((k : ℝ) + 1) ≤ L / n := by
    rw [div_le_div_iff₀ hj0 hn0]
    rw [div_le_iff₀ hL0] at hk
    linarith
  have hna : (n : ℝ) * (a + k + 1)⁻¹ ≤ L := by
    refine le_trans ?_ hnj
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hj0 (by linarith)) hn0.le
  have hna0 : 0 ≤ (n : ℝ) * (a + k + 1)⁻¹ := by positivity
  have hdiff : |(n : ℝ) * (a + k + 1)⁻¹ - (((k : ℝ) + 1) / n)⁻¹| ≤ L * (a * (L / n)) := by
    have e1 : (n : ℝ) * (a + k + 1)⁻¹ - (((k : ℝ) + 1) / n)⁻¹ =
        -((n : ℝ) * (a + k + 1)⁻¹ * (a * (1 / ((k : ℝ) + 1)))) := by
      field_simp
      ring
    rw [e1, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul hna (mul_le_mul_of_nonneg_left h1j ha) (by positivity) hL0.le
  have e2 : ((n : ℝ) * (a + k + 1)⁻¹) • stepProd A a (k + 1) n -
      algPow (A - 1) (((k : ℝ) + 1) / n) = ((n : ℝ) * (a + k + 1)⁻¹) • (P * R) +
        ((n : ℝ) * (a + k + 1)⁻¹ - (((k : ℝ) + 1) / n)⁻¹) • P := by
    rw [algPow_sub_one A hx0, e, ← hP, sub_smul, mul_add, mul_one, smul_add]
    abel
  have hR' : ‖R‖ ≤ expansionConst A a * (L / n) := by
    refine hR.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h1j hC
  rw [e2]
  calc ‖((n : ℝ) * (a + k + 1)⁻¹) • (P * R) +
        ((n : ℝ) * (a + k + 1)⁻¹ - (((k : ℝ) + 1) / n)⁻¹) • P‖
      ≤ (n : ℝ) * (a + k + 1)⁻¹ * (‖P‖ * ‖R‖) +
          |(n : ℝ) * (a + k + 1)⁻¹ - (((k : ℝ) + 1) / n)⁻¹| * ‖P‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg hna0]
          exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) hna0
        · rw [norm_smul, Real.norm_eq_abs]
    _ ≤ L * ((2 * (a + 2) ^ ρ) * (expansionConst A a * (L / n))) +
          L * (a * (L / n)) * (2 * (a + 2) ^ ρ) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul hna (mul_le_mul hPn hR' (norm_nonneg _) (by positivity))
            (by positivity) hL0.le
        · exact mul_le_mul hdiff hPn (norm_nonneg _) (by positivity)
    _ = _ := by ring

 
theorem tendsto_covarianceSum_window (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) (Γ : H →L[ℝ] H) (u : H) {L : ℝ}
    (hL : 1 ≤ L) :
    Tendsto (fun n : ℕ => ∑ k ∈ Ico ⌊(n : ℝ) / L⌋₊ n, covarianceTerm A Γ a u n k) atTop
      (𝓝 (∫ x in L⁻¹..1, covarianceIntegrand A Γ u x)) := by
  have hL0 : 0 < L := by linarith
  set C₁ := 2 * (a + 2) ^ ρ with hC₁
  set C₂ := L ^ 2 * C₁ * (expansionConst A a + a) with hC₂
  have hC := expansionConst_nonneg (A := A) ha
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hC₁0 : 0 ≤ C₁ := by positivity
  set K := ‖Γ‖ * ‖u‖ ^ 2 * (2 * (L * C₁) + C₂) * C₂ with hK
  have hK0 : 0 ≤ K := by positivity
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun x hx => hx.1
  have hmain := tendsto_window_average_of_uniform (L := L) (g := covarianceIntegrand A Γ u)
    (u := fun n k => (n : ℝ) * covarianceTerm A Γ a u n k) hL
    ((continuousOn_covarianceIntegrand A Γ u).mono hsub) ?_
  · refine hmain.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  · intro ε hε
    have ht : Tendsto (fun n : ℕ => K * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
      rwa [mul_zero] at h
    filter_upwards [ht.eventually (eventually_le_nhds hε), eventually_gt_atTop 0] with n h1 h2 k hk
    refine le_trans ?_ h1
    obtain ⟨hk1, hk2⟩ := mem_Ico.1 hk
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h2
    have hkL : (n : ℝ) / L ≤ k + 1 := by
      refine (Nat.lt_floor_add_one ((n : ℝ) / L)).le.trans ?_
      exact_mod_cast Nat.succ_le_succ hk1
    have hx0 : 0 < ((k : ℝ) + 1) / n := by positivity
    have hx1 : ((k : ℝ) + 1) / n ≤ 1 := by
      rw [div_le_one hn0]
      exact_mod_cast hk2
    set T := ((n : ℝ) * (a + k + 1)⁻¹) • stepProd A a (k + 1) n with hT
    set P := algPow (A - 1) (((k : ℝ) + 1) / n) with hP
    have e : (n : ℝ) * covarianceTerm A Γ a u n k = sandwichForm Γ u T := by
      rw [hT, sandwichForm_smul, covarianceTerm]
      ring
    have h3 : ‖T - P‖ ≤ C₂ * (n : ℝ)⁻¹ := norm_scaled_stepProd_sub_le ha hρ hc hL hkL hk2
    have h4 : ‖P‖ ≤ L * C₁ := by
      rw [hP, algPow_sub_one A hx0, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx0.le)]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) hL0.le
      · rw [inv_div, div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hL0] at hkL
        linarith
      · refine (norm_algPow_le_rpow ContinuousLinearMap.norm_id_le ha hρ hc hx0 hx1).trans ?_
        exact mul_le_of_le_one_right hC₁0 (Real.rpow_le_one hx0.le hx1 hρ)
    have h5 : ‖T‖ ≤ L * C₁ + C₂ := by
      have h6 : ‖T‖ ≤ ‖P‖ + ‖T - P‖ := by
        have h := norm_add_le P (T - P)
        rwa [add_sub_cancel] at h
      have h7 : C₂ * (n : ℝ)⁻¹ ≤ C₂ := mul_le_of_le_one_right hC₂0 (inv_le_one_of_one_le₀ hn1)
      linarith
    have h8 : ‖T‖ + ‖P‖ ≤ 2 * (L * C₁) + C₂ := by linarith
    rw [e]
    calc |sandwichForm Γ u T - covarianceIntegrand A Γ u (((k : ℝ) + 1) / n)|
        ≤ ‖Γ‖ * ‖u‖ ^ 2 * (‖T‖ + ‖P‖) * ‖T - P‖ := abs_sandwichForm_sub_le _ _ _ _
      _ ≤ ‖Γ‖ * ‖u‖ ^ 2 * (2 * (L * C₁) + C₂) * (C₂ * (n : ℝ)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h8 (by positivity)) h3 (norm_nonneg _)
            (by positivity)
      _ = K * (n : ℝ)⁻¹ := by rw [hK]; ring

 
theorem tendsto_integral_covarianceIntegrand (ha : 0 ≤ a) (hρ : 1 / 2 < ρ)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) (Γ : H →L[ℝ] H) (u : H) :
    Tendsto (fun m : ℕ => ∫ x in ((m : ℝ) + 1)⁻¹..1, covarianceIntegrand A Γ u x) atTop
      (𝓝 (∫ x in Set.Ioc 0 1, covarianceIntegrand A Γ u x)) := by
  have hU : ⋃ m : ℕ, Set.Ioc ((m : ℝ) + 1)⁻¹ 1 = Set.Ioc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · rintro ⟨m, h1, h2⟩
      exact ⟨lt_trans (by positivity) h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt h1
      exact ⟨m, by rwa [one_div] at hm, h2⟩
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := covarianceIntegrand A Γ u)
    (s := fun m : ℕ => Set.Ioc ((m : ℝ) + 1)⁻¹ 1) (fun m => measurableSet_Ioc)
    (fun m m' hm => Set.Ioc_subset_Ioc_left (inv_anti₀ (by positivity) (by
      have : (m : ℝ) ≤ m' := by exact_mod_cast hm
      linarith)))
    (by rw [hU]; exact integrableOn_covarianceIntegrand ha hρ hc Γ u)
  rw [hU] at h
  refine h.congr fun m => ?_
  rw [intervalIntegral.integral_of_le (inv_le_one_of_one_le₀ (by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith))]

 
theorem tendsto_covarianceSum (ha : 0 ≤ a) (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N)
    (hc : ∀ k ≥ N, ‖1 - (a + k + 1)⁻¹ • A‖ ≤ 1 - ρ * (a + k + 1)⁻¹) (Γ : H →L[ℝ] H) (u : H) :
    Tendsto (fun n : ℕ => ∑ k ∈ Ico N n, covarianceTerm A Γ a u n k) atTop
      (𝓝 (∫ x in Set.Ioc 0 1, covarianceIntegrand A Γ u x)) := by
  have hs : 0 < 2 * ρ - 1 := by linarith
  set C := ((a + 2) ^ ρ) ^ 2 * ‖u‖ ^ 2 * ‖Γ‖ * (2 / (2 * ρ - 1)) with hC
  have hC0 : 0 ≤ C := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := (Metric.tendsto_nhds.1 (tendsto_integral_covarianceIntegrand ha hρ hc Γ u)) (ε / 3)
    (by positivity)
  have h2 : Tendsto (fun m : ℕ => C * ((m : ℝ) + 1)⁻¹ ^ (2 * ρ - 1)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [one_div] using h
    have h4 := (h3.rpow_const (Or.inr hs.le)).const_mul C
    rwa [Real.zero_rpow hs.ne', mul_zero] at h4
  obtain ⟨m, hm1, hm2⟩ := (h1.and (h2.eventually (eventually_lt_nhds
    (show (0 : ℝ) < ε / 3 by positivity)))).exists
  set L : ℝ := (m : ℝ) + 1 with hL
  have hL1 : 1 ≤ L := by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (((Metric.tendsto_nhds.1 (tendsto_covarianceSum_window ha (by linarith) hc Γ u hL1)) (ε / 3)
      (by positivity)).and (((tendsto_floor_div hL1).eventually_ge_atTop N).and
        (eventually_gt_atTop 0)))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h5, h6, h7⟩ := hn₀ n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h7
  have h8 := abs_covarianceSum_slice_le ha hρ hρ1 hN hc Γ u (floor_le_self hL1 n)
  have h9 : ((⌊(n : ℝ) / L⌋₊ : ℝ) / n) ^ (2 * ρ - 1) ≤ L⁻¹ ^ (2 * ρ - 1) := by
    refine Real.rpow_le_rpow (by positivity) ?_ hs.le
    rw [div_le_iff₀ hn0, inv_mul_eq_div]
    exact Nat.floor_le (by positivity)
  have h10 : |∑ k ∈ Ico N ⌊(n : ℝ) / L⌋₊, covarianceTerm A Γ a u n k| < ε / 3 :=
    (h8.trans (mul_le_mul_of_nonneg_left h9 hC0)).trans_lt hm2
  rw [Real.dist_eq] at h5 hm1 ⊢
  rw [← sum_Ico_consecutive _ h6 (floor_le_self hL1 n)]
  rw [abs_lt] at h5 hm1 h10 ⊢
  constructor <;> linarith [h5.1, h5.2, hm1.1, hm1.2, h10.1, h10.2]



theorem integral_sandwichForm_eq (A Γ : H →L[ℝ] H) (u : H) :
    ∫ x in Set.Ioc 0 1, covarianceIntegrand A Γ u x =
      ∫ t in Set.Ioi (0 : ℝ),
        sandwichForm Γ u (NormedSpace.exp (t • -(A - (2 : ℝ)⁻¹ • (1 : H →L[ℝ] H)))) := by
  have himg : (fun t : ℝ => Real.exp (-t)) '' Set.Ici 0 = Set.Ioc 0 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_Ioc]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨-Real.log x, by linarith [Real.log_nonpos h1.le h2], by rw [neg_neg, Real.exp_log h1]⟩
  have hder (t : ℝ) (_ : t ∈ Set.Ici (0 : ℝ)) :
      HasDerivWithinAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) (Set.Ici 0) t := by
    have h := ((hasDerivAt_id t).neg).exp
    simp only [mul_neg, mul_one] at h
    exact h.hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ => Real.exp (-t)) (Set.Ici 0) := fun s _ t _ h =>
    neg_injective (Real.exp_injective h)
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ici hder hinj
    (covarianceIntegrand A Γ u)
  rw [himg, integral_Ici_eq_integral_Ioi] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul]
  have hsq : Real.exp (-t) = Real.exp (-t / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have : NormedAlgebra ℚ (H →L[ℝ] H) := NormedAlgebra.restrictScalars ℚ ℝ _
  have e : NormedSpace.exp (t • -(A - (2 : ℝ)⁻¹ • (1 : H →L[ℝ] H))) =
      Real.exp (-t / 2) • algPow (A - 1) (Real.exp (-t)) := by
    have h1 : t • -(A - (2 : ℝ)⁻¹ • (1 : H →L[ℝ] H)) =
        algebraMap ℝ (H →L[ℝ] H) (-t / 2) + (-t) • (A - 1) := by
      rw [Algebra.algebraMap_eq_smul_one]
      module
    rw [h1, NormedSpace.exp_add_of_commute (Algebra.commutes _ _),
      ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, algPow, Real.log_exp]
    exact (Algebra.smul_def _ _).symm
  rw [covarianceIntegrand, e, sandwichForm_smul, ← hsq]

end Sum

end CovarianceLoss.LocalizedSampling
