import CovarianceLoss.BergerCorollary.PowerBounds
import CovarianceLoss.GaussianInterval.MartingaleCLT

















namespace CovarianceLoss.BergerCorollary

open Finset Filter SpectralCollapse
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {Γ : H →L[ℝ] H}
  {D : ℕ → H →L[ℝ] H} {u ξ : ℕ → H} {z : H} {h γ a g ρ ε : ℝ}



noncomputable def frozenSum (Γ : H →L[ℝ] H) (ρ : ℝ) (ξ : ℕ → H) (n : ℕ) : H :=
  ∑ k ∈ range n, ((k : ℝ) + 1) ^ (-ρ) • algPow Γ (((k : ℝ) + 1) / n) (ξ (k + 1))

 
noncomputable def pastAverage (a h : ℝ) (q : ℕ → H) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (-a) *
    ∑ k ∈ range n, ((k : ℝ) + 1) ^ (a - 1) * (1 + ((k : ℝ) + 1) ^ h * ‖q k‖)

omit [NormedSpace ℝ H] in
theorem pastAverage_nonneg (a h : ℝ) (q : ℕ → H) (n : ℕ) : 0 ≤ pastAverage a h q n := by
  unfold pastAverage
  positivity

 
theorem tendsto_rpow_ratio (h : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (((n : ℝ) / (n + 1)) ^ (-h) - 1)) atTop (𝓝 h) := by
  have h1 := Real.hasDerivAt_rpow_const (x := 1) (p := -h) (Or.inl one_ne_zero)
  rw [Real.one_rpow, mul_one] at h1
  have h2 := hasDerivAt_iff_tendsto_slope.1 h1
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_natCast_div_add_atTop 1, .of_forall fun n => ?_⟩
    rw [Set.mem_compl_singleton_iff, Ne, div_eq_one_iff_eq (by positivity)]
    linarith
  have h4 := (h2.comp h3).neg
  rw [neg_neg] at h4
  refine h4.congr fun n => ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : (n : ℝ) / (n + 1) - 1 = -((n : ℝ) + 1)⁻¹ := by
    field_simp
    ring
  rw [Function.comp_apply, slope_def_field, Real.one_rpow, e, div_neg, neg_neg, div_inv_eq_mul,
    mul_comm]

variable [CompleteSpace H]

theorem frozenSum_succ (Γ : H →L[ℝ] H) (ρ : ℝ) (ξ : ℕ → H) (n : ℕ) :
    frozenSum Γ ρ ξ (n + 1) = algPow Γ ((n : ℝ) / (n + 1)) (frozenSum Γ ρ ξ n) +
      ((n : ℝ) + 1) ^ (-ρ) • ξ (n + 1) := by
  rw [frozenSum, sum_range_succ, frozenSum, map_sum]
  push_cast
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun k hk => ?_
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt (mem_range.1 hk)
    have h1 : algPow Γ (((k : ℝ) + 1) / (n + 1)) =
        algPow Γ ((n : ℝ) / (n + 1)) * algPow Γ (((k : ℝ) + 1) / n) := by
      rw [← algPow_mul Γ (by positivity) (by positivity)]
      refine congrArg (algPow Γ) ?_
      field_simp
    rw [map_smul, h1]
    rfl
  · rw [div_self (by positivity), algPow_one]
    rfl

 
noncomputable def driftError (Γ : H →L[ℝ] H) (D : ℕ → H →L[ℝ] H) (n : ℕ) : ℝ :=
  ‖D (n + 1) - Γ‖ + stepConst Γ * (((n : ℝ) + 1) * ((n : ℝ) ^ 2)⁻¹)

omit [CompleteSpace H] in
theorem tendsto_driftError (hD : Tendsto D atTop (𝓝 Γ)) :
    Tendsto (driftError Γ D) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ‖D (n + 1) - Γ‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (hD.comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have h3 := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h4 := h3.add (h3.pow 2)
    rw [zero_pow two_ne_zero, add_zero] at h4
    refine h4.congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
  have h3 := h1.add (h2.const_mul (stepConst Γ))
  rw [mul_zero, add_zero] at h3
  exact h3

 
theorem norm_step_sub_algPow_le (Γ : H →L[ℝ] H) (D : ℕ → H →L[ℝ] H) {n : ℕ} (hn : 0 < n) :
    ‖(1 - ((n : ℝ) + 1)⁻¹ • D (n + 1)) - algPow Γ ((n : ℝ) / (n + 1))‖ ≤
      ((n : ℝ) + 1)⁻¹ * driftError Γ D n := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : (1 - ((n : ℝ) + 1)⁻¹ • D (n + 1)) - algPow Γ ((n : ℝ) / (n + 1)) =
      ((1 - ((n : ℝ) + 1)⁻¹ • Γ) - algPow Γ ((n : ℝ) / (n + 1))) -
        ((n : ℝ) + 1)⁻¹ • (D (n + 1) - Γ) := by
    rw [smul_sub]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn1.le), driftError, mul_add, add_comm]
  refine add_le_add le_rfl ((norm_one_sub_smul_sub_algPow_le (A := Γ) hn).trans (le_of_eq ?_))
  field_simp

 
theorem eventually_norm_step_le (hD : Tendsto D atTop (𝓝 Γ))
    (hΓ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Γ s‖ ≤ s ^ γ) (hγ : 0 ≤ γ) (hg : g < γ) :
    ∀ᶠ n : ℕ in atTop, ‖1 - ((n : ℝ) + 1)⁻¹ • D (n + 1)‖ ≤ 1 - g / (n + 1) := by
  have h1 : Tendsto (fun n : ℕ => driftError Γ D n + γ ^ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h2 := (tendsto_driftError hD).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (γ ^ 2))
    rwa [mul_zero, add_zero] at h2
  filter_upwards [h1.eventually_le_const (sub_pos.2 hg), eventually_gt_atTop 0] with n h2 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set v := γ * ((n : ℝ) + 1)⁻¹ with hv
  have hv0 : 0 ≤ v := by positivity
  have hx : 0 < (n : ℝ) / (n + 1) := by positivity
  have h3 : ‖algPow Γ ((n : ℝ) / (n + 1))‖ ≤ 1 - v + v ^ 2 := by
    refine (hΓ _ ⟨hx, (div_le_one hn1).2 (by linarith)⟩).trans ?_
    have h4 : Real.log ((n : ℝ) / (n + 1)) ≤ -((n : ℝ) + 1)⁻¹ := by
      refine (Real.log_le_sub_one_of_pos hx).trans (le_of_eq ?_)
      field_simp
      ring
    have h5 : ((n : ℝ) / (n + 1)) ^ γ ≤ Real.exp (-v) := by
      rw [Real.rpow_def_of_pos hx]
      refine Real.exp_le_exp.2 ?_
      have h6 := mul_le_mul_of_nonneg_right h4 hγ
      rw [hv]
      linarith
    have h6 := (abs_le.1 (GaussianInterval.abs_exp_neg_sub_linear_le hv0)).2
    linarith
  have h4 := norm_step_sub_algPow_le Γ D hn
  have h5 : ‖1 - ((n : ℝ) + 1)⁻¹ • D (n + 1)‖ ≤
      ((n : ℝ) + 1)⁻¹ * driftError Γ D n + (1 - v + v ^ 2) := by
    have h6 := norm_add_le ((1 - ((n : ℝ) + 1)⁻¹ • D (n + 1)) - algPow Γ ((n : ℝ) / (n + 1)))
      (algPow Γ ((n : ℝ) / (n + 1)))
    rw [sub_add_cancel] at h6
    exact h6.trans (add_le_add h4 h3)
  refine h5.trans ?_
  have h6 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hn1.le)
  have e1 : v ^ 2 = ((n : ℝ) + 1)⁻¹ * (γ ^ 2 * (1 / ((n : ℝ) + 1))) := by
    rw [hv]
    ring
  have e2 : g / ((n : ℝ) + 1) = ((n : ℝ) + 1)⁻¹ * g := by rw [div_eq_mul_inv, mul_comm]
  rw [e1, e2, hv]
  linarith

omit [CompleteSpace H] in


theorem tendsto_constant_error (hD : Tendsto D atTop (𝓝 Γ)) (h : ℝ) (z : H) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 + h) •
      ((n : ℝ) ^ (-h) • (1 - ((n : ℝ) + 1)⁻¹ • D (n + 1)) z +
        ((n : ℝ) + 1) ^ (-1 - h) • (Γ z - h • z) - ((n : ℝ) + 1) ^ (-h) • z)) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_ratio h
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) / (n + 1)) ^ (-h)) atTop (𝓝 1) := by
    have h3 := (tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const (p := -h) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at h3
  have h3 : Tendsto (fun n : ℕ => D (n + 1) z) atTop (𝓝 (Γ z)) :=
    ((ContinuousLinearMap.apply ℝ H z).continuous.tendsto Γ).comp
      (hD.comp (tendsto_add_atTop_nat 1))
  have h4 := ((((h1.sub_const h).smul_const z).sub (h2.smul h3)).add_const (Γ z))
  rw [sub_self, zero_smul, one_smul, zero_sub, neg_add_cancel] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set r := ((n : ℝ) / (n + 1)) ^ (-h) with hr
  have e1 : ((n : ℝ) + 1) ^ (1 + h) * (n : ℝ) ^ (-h) = ((n : ℝ) + 1) * r := by
    rw [hr, Real.div_rpow hn'.le hn1.le, Real.rpow_neg hn1.le, div_inv_eq_mul,
      Real.rpow_add hn1, Real.rpow_one]
    ring
  have e2 : ((n : ℝ) + 1) ^ (1 + h) * ((n : ℝ) + 1) ^ (-1 - h) = 1 := by
    rw [← Real.rpow_add hn1, show 1 + h + (-1 - h) = 0 by ring, Real.rpow_zero]
  have e3 : ((n : ℝ) + 1) ^ (1 + h) * ((n : ℝ) + 1) ^ (-h) = (n : ℝ) + 1 := by
    rw [← Real.rpow_add hn1, add_neg_cancel_right, Real.rpow_one]
  have e4 : ((n : ℝ) + 1) * r * ((n : ℝ) + 1)⁻¹ = r := by field_simp
  have e5 : (1 - ((n : ℝ) + 1)⁻¹ • D (n + 1)) z = z - ((n : ℝ) + 1)⁻¹ • D (n + 1) z := rfl
  have e6 (P A B C : ℝ) :
      P • (A • (z - ((n : ℝ) + 1)⁻¹ • D (n + 1) z) + B • (Γ z - h • z) - C • z) =
        (P * A) • z - (P * A * ((n : ℝ) + 1)⁻¹) • D (n + 1) z + (P * B) • (Γ z - h • z) -
          (P * C) • z := by module
  rw [e5, e6, e1, e2, e3, e4]
  module





theorem eventually_norm_error_le (hD : Tendsto D atTop (𝓝 Γ))
    (hΓ : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖algPow Γ s‖ ≤ s ^ γ) (h0 : 0 ≤ h) (ha : 0 < a)
    (haγ : a + h < γ)
    (hu : ∀ n : ℕ, u (n + 1) = u n - ((n : ℝ) + 1)⁻¹ • D (n + 1) (u n) +
      ((n : ℝ) + 1) ^ (-ρ) • ξ (n + 1) + ((n : ℝ) + 1) ^ (-1 - h) • (Γ z - h • z))
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ h * ‖u n - frozenSum Γ ρ ξ n - (n : ℝ) ^ (-h) • z‖ ≤
      ε * (1 + pastAverage a h (frozenSum Γ ρ ξ) n) := by
  set q := frozenSum Γ ρ ξ with hq
  set g := a + h with hg
  have hg0 : 0 < g := by positivity
  set e : ℕ → H := fun n => u n - q n - (n : ℝ) ^ (-h) • z with he
  have h2g : (1 : ℝ) ≤ 2 ^ g := Real.one_le_rpow one_le_two hg0.le
  set δ := ε / 2 ^ g with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : 2 ^ g * δ = ε := by
    rw [hδ]
    field_simp
  set w : ℕ → ℝ := fun k => ((k : ℝ) + 1) ^ (g - 1) * (‖q k‖ + ((k : ℝ) + 1) ^ (-h)) with hw
  have hrec (n : ℕ) : e (n + 1) = (1 - ((n : ℝ) + 1)⁻¹ • D (n + 1)) (e n) +
      ((1 - ((n : ℝ) + 1)⁻¹ • D (n + 1)) - algPow Γ ((n : ℝ) / (n + 1))) (q n) +
      ((n : ℝ) ^ (-h) • (1 - ((n : ℝ) + 1)⁻¹ • D (n + 1)) z +
        ((n : ℝ) + 1) ^ (-1 - h) • (Γ z - h • z) - ((n : ℝ) + 1) ^ (-h) • z) := by
    have h1 : e (n + 1) = u (n + 1) - q (n + 1) - ((n : ℝ) + 1) ^ (-h) • z := by
      rw [he]
      push_cast
      rfl
    have h2 (v : H) : (1 - ((n : ℝ) + 1)⁻¹ • D (n + 1)) v = v - ((n : ℝ) + 1)⁻¹ • D (n + 1) v :=
      rfl
    have h3 (v : H) (B : H →L[ℝ] H) : ((1 - ((n : ℝ) + 1)⁻¹ • D (n + 1)) - B) v =
        v - ((n : ℝ) + 1)⁻¹ • D (n + 1) v - B v := rfl
    rw [h1, hu, hq, frozenSum_succ, ← hq, h3, h2, h2, he]
    simp only [map_sub, map_smul]
    module
  have hstep : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1 + 1) ^ g * ‖e (n + 1)‖ ≤
      ((n : ℝ) + 1) ^ g * ‖e n‖ + ε * w n := by
    have h1 : ∀ᶠ n : ℕ in atTop, ‖((n : ℝ) + 1) ^ (1 + h) •
        ((n : ℝ) ^ (-h) • (1 - ((n : ℝ) + 1)⁻¹ • D (n + 1)) z +
          ((n : ℝ) + 1) ^ (-1 - h) • (Γ z - h • z) - ((n : ℝ) + 1) ^ (-h) • z)‖ ≤ δ := by
      have h2 := (tendsto_constant_error hD h z).norm
      rw [norm_zero] at h2
      exact h2.eventually_le_const hδ0
    filter_upwards [eventually_norm_step_le hD hΓ (by linarith) haγ, h1,
      (tendsto_driftError hD).eventually_le_const hδ0, eventually_gt_atTop 0] with n h2 h3 h4 hn
    set t := (n : ℝ) + 1 with ht
    have ht0 : 0 < t := by positivity
    have ht1 : 1 ≤ t := by rw [ht]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    set c := (n : ℝ) ^ (-h) • (1 - t⁻¹ • D (n + 1)) z + t ^ (-1 - h) • (Γ z - h • z) -
      t ^ (-h) • z with hc
    have h5 : ‖c‖ ≤ t ^ (-1 - h) * δ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)] at h3
      have h6 : t ^ (-1 - h) * t ^ (1 + h) = 1 := by
        rw [← Real.rpow_add ht0, show -1 - h + (1 + h) = 0 by ring, Real.rpow_zero]
      calc ‖c‖ = t ^ (-1 - h) * (t ^ (1 + h) * ‖c‖) := by rw [← mul_assoc, h6, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg ht0.le _)
    have h6 : ‖e (n + 1)‖ ≤ (1 - g / t) * ‖e n‖ + δ * (t⁻¹ * ‖q n‖ + t ^ (-1 - h)) := by
      rw [hrec n]
      refine (norm_add₃_le).trans ?_
      have h7 : ‖((1 - t⁻¹ • D (n + 1)) - algPow Γ ((n : ℝ) / t)) (q n)‖ ≤ t⁻¹ * δ * ‖q n‖ := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (norm_step_sub_algPow_le Γ D hn).trans
          (mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 ht0.le))
      have h8 : ‖(1 - t⁻¹ • D (n + 1)) (e n)‖ ≤ (1 - g / t) * ‖e n‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      linarith
    have h7 : (t + 1) ^ g * (1 - g / t) ≤ t ^ g := by
      have h8 := ChungLimit.mul_rpow_neg_le hg0.le ht0
      have h9 : t ^ (-g) * t ^ g = 1 := by rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero]
      have h10 : (t + 1) ^ (-g) * (t + 1) ^ g = 1 := by
        rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
      have h11 : 0 ≤ t ^ g * (t + 1) ^ g := by positivity
      calc (t + 1) ^ g * (1 - g / t) = (t + 1) ^ g * (1 - g / t) * (t ^ (-g) * t ^ g) := by
            rw [h9, mul_one]
        _ = (1 - g / t) * t ^ (-g) * (t ^ g * (t + 1) ^ g) := by ring
        _ ≤ (t + 1) ^ (-g) * (t ^ g * (t + 1) ^ g) := mul_le_mul_of_nonneg_right h8 h11
        _ = t ^ g * ((t + 1) ^ (-g) * (t + 1) ^ g) := by ring
        _ = t ^ g := by rw [h10, mul_one]
    have h8 : (t + 1) ^ g ≤ 2 ^ g * t ^ g := by
      rw [← Real.mul_rpow zero_le_two ht0.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hg0.le
    have h9 : t ^ g * (t⁻¹ * ‖q n‖ + t ^ (-1 - h)) = w n := by
      have h10 : t ^ g * t⁻¹ = t ^ (g - 1) := by rw [Real.rpow_sub_one ht0.ne', div_eq_mul_inv]
      have h11 : t ^ g * t ^ (-1 - h) = t ^ (g - 1) * t ^ (-h) := by
        rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
        congr 1
        ring
      rw [mul_add, ← mul_assoc, h10, h11, ← mul_add]
    have h10 : 0 ≤ δ * (t⁻¹ * ‖q n‖ + t ^ (-1 - h)) := by positivity
    calc (t + 1) ^ g * ‖e (n + 1)‖
        ≤ (t + 1) ^ g * ((1 - g / t) * ‖e n‖ + δ * (t⁻¹ * ‖q n‖ + t ^ (-1 - h))) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = (t + 1) ^ g * (1 - g / t) * ‖e n‖ +
            (t + 1) ^ g * (δ * (t⁻¹ * ‖q n‖ + t ^ (-1 - h))) := by ring
      _ ≤ t ^ g * ‖e n‖ + 2 ^ g * t ^ g * (δ * (t⁻¹ * ‖q n‖ + t ^ (-1 - h))) :=
          add_le_add (mul_le_mul_of_nonneg_right h7 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h8 h10)
      _ = t ^ g * ‖e n‖ + 2 ^ g * δ * (t ^ g * (t⁻¹ * ‖q n‖ + t ^ (-1 - h))) := by ring
      _ = _ := by rw [h9, hδε]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hstep
  have hw0 (k : ℕ) : 0 ≤ w k := by positivity
  have hind (n : ℕ) (hn : N ≤ n) : ((n : ℝ) + 1) ^ g * ‖e n‖ ≤
      ((N : ℝ) + 1) ^ g * ‖e N‖ + ε * ∑ k ∈ range n, w k := by
    induction n, hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (mul_nonneg hε.le (sum_nonneg fun k _ => hw0 k))
    | succ n hn ih =>
      rw [sum_range_succ, mul_add]
      push_cast
      linarith [hN n hn]
  have hsum (n : ℕ) : ((n : ℝ) + 1) ^ (-a) * ∑ k ∈ range n, w k = pastAverage a h q n := by
    rw [pastAverage]
    refine congrArg (((n : ℝ) + 1) ^ (-a) * ·) (sum_congr rfl fun k _ => ?_)
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : ((k : ℝ) + 1) ^ (g - 1) = ((k : ℝ) + 1) ^ (a - 1) * ((k : ℝ) + 1) ^ h := by
      rw [← Real.rpow_add hk]
      congr 1
      ring
    have h2 : ((k : ℝ) + 1) ^ h * ((k : ℝ) + 1) ^ (-h) = 1 := by
      rw [← Real.rpow_add hk, add_neg_cancel, Real.rpow_zero]
    rw [hw]
    simp only
    rw [h1, mul_assoc, mul_add, h2, add_comm (_ * _) (1 : ℝ)]
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-a) * (((N : ℝ) + 1) ^ g * ‖e N‖)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := ((tendsto_rpow_neg_atTop ha).comp h1).mul_const (((N : ℝ) + 1) ^ g * ‖e N‖)
    rwa [zero_mul] at h2
  filter_upwards [hlim.eventually_le_const hε, eventually_ge_atTop N] with n h1 hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (n : ℝ) ^ h * ‖e n‖ ≤ ((n : ℝ) + 1) ^ (-a) * (((n : ℝ) + 1) ^ g * ‖e n‖) := by
    have h3 : ((n : ℝ) + 1) ^ (-a) * ((n : ℝ) + 1) ^ g = ((n : ℝ) + 1) ^ h := by
      rw [← Real.rpow_add hn1]
      congr 1
      rw [hg]
      ring
    rw [← mul_assoc, h3]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow n.cast_nonneg (by linarith) h0) (norm_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (hind n hn) (Real.rpow_nonneg hn1.le (-a))
  have h4 : ((n : ℝ) + 1) ^ (-a) * (((N : ℝ) + 1) ^ g * ‖e N‖ + ε * ∑ k ∈ range n, w k) =
      ((n : ℝ) + 1) ^ (-a) * (((N : ℝ) + 1) ^ g * ‖e N‖) + ε * pastAverage a h q n := by
    rw [← hsum]
    ring
  rw [h4] at h3
  linarith

end CovarianceLoss.BergerCorollary
