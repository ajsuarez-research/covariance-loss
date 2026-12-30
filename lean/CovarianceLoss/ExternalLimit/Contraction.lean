import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Module
import CovarianceLoss.SpectralCollapse.WindowProduct
import CovarianceLoss.ExternalLimit.ScalarRecursion

















namespace CovarianceLoss.ExternalLimit

open Filter Finset CovarianceLoss.SpectralCollapse
open scoped Topology RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
theorem coercive_of_norm_sub_le {G T : H →L[ℝ] H} {ρ' ε : ℝ}
    (hG : ∀ x, ρ' * ‖x‖ ^ 2 ≤ ⟪x, G x⟫) (h : ‖T - G‖ ≤ ε) (x : H) :
    (ρ' - ε) * ‖x‖ ^ 2 ≤ ⟪x, T x⟫ := by
  have h1 : T x = G x + (T - G) x := by simp
  have h2 : ‖(T - G) x‖ ≤ ε * ‖x‖ :=
    ((T - G).le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h3 := abs_real_inner_le_norm x ((T - G) x)
  have h4 := neg_abs_le ⟪x, (T - G) x⟫
  have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg x)
  rw [h1, inner_add_right]
  nlinarith [hG x]



theorem norm_one_sub_smul_le {T : H →L[ℝ] H} {ρ₁ ρ g γ : ℝ}
    (hT : ∀ x, ρ₁ * ‖x‖ ^ 2 ≤ ⟪x, T x⟫) (hg : ‖T‖ ≤ g) (hγ : 0 ≤ γ)
    (hγg : γ * g ^ 2 ≤ 2 * (ρ₁ - ρ)) (hργ : ρ * γ ≤ 1) : ‖1 - γ • T‖ ≤ 1 - ρ * γ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
  have h1 : ‖(1 - γ • T) x‖ ^ 2 ≤ ((1 - ρ * γ) * ‖x‖) ^ 2 := by
    have e : (1 - γ • T) x = x - γ • T x := by simp
    have h2 : ‖T x‖ ≤ g * ‖x‖ :=
      (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
    have h3 : ‖T x‖ ^ 2 ≤ (g * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have a1 := mul_le_mul_of_nonneg_left (hT x) hγ
    have a2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg γ)
    have a3 := mul_le_mul_of_nonneg_left hγg (mul_nonneg hγ (sq_nonneg ‖x‖))
    have a4 : 0 ≤ (ρ * γ) ^ 2 * ‖x‖ ^ 2 := by positivity
    rw [e, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))
    two_ne_zero).1 h1

 
theorem sandwich_identity {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (G W V C : A) {n : ℝ} (hn : n + 1 ≠ 0) :
    n • ((n + 1) • ((1 - (n + 1)⁻¹ • G) * W * star (1 - (n + 1)⁻¹ • G) + ((n + 1)⁻¹) ^ 2 • C)
        - V) =
      (n + 1) • ((1 - (n + 1)⁻¹ • G) * (n • W - V) * star (1 - (n + 1)⁻¹ • G)) +
        (n * (n + 1)⁻¹) • (C - (G * V + V * star G - V)) +
          (n + 1)⁻¹ • (G * V * star G - (G * V + V * star G - V)) := by
  simp only [star_sub, star_one, star_smul, star_trivial, sub_mul, mul_sub, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, mul_assoc]
  match_scalars <;> field_simp <;> ring

variable [CompleteSpace H] {G V Γ : H →L[ℝ] H} {C : ℕ → H →L[ℝ] H} {N n : ℕ} {ρ : ℝ}

 
noncomputable def covSum (G : H →L[ℝ] H) (C : ℕ → H →L[ℝ] H) (N n : ℕ) : H →L[ℝ] H :=
  ∑ j ∈ Ico N n,
    (((j : ℝ) + 1)⁻¹) ^ 2 • (windowProd G (j + 1) n * C j * star (windowProd G (j + 1) n))

theorem covSum_of_le (G : H →L[ℝ] H) (C : ℕ → H →L[ℝ] H) (h : n ≤ N) : covSum G C N n = 0 := by
  rw [covSum, Ico_eq_empty_of_le h, sum_empty]

 
theorem covSum_succ (G : H →L[ℝ] H) (C : ℕ → H →L[ℝ] H) (hN : N ≤ n) :
    covSum G C N (n + 1) =
      (1 - ((n : ℝ) + 1)⁻¹ • G) * covSum G C N n * star (1 - ((n : ℝ) + 1)⁻¹ • G) +
        (((n : ℝ) + 1)⁻¹) ^ 2 • C n := by
  rw [covSum, sum_Ico_succ_top hN, windowProd_self, one_mul, star_one, mul_one, covSum, mul_sum,
    sum_mul]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [windowProd_succ G (Nat.succ_le_of_lt (mem_Ico.1 hj).2), star_mul, mul_smul_comm,
    smul_mul_assoc]
  congr 1

 
theorem norm_scaled_covSum_succ_le (V : H →L[ℝ] H) (C : ℕ → H →L[ℝ] H) (hρ : 1 / 2 < ρ)
    (hN : N ≤ n) (hn : startTime ρ ≤ n)
    (hG : ‖1 - ((n : ℝ) + 1)⁻¹ • G‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹) :
    ‖((n : ℝ) + 1) • covSum G C N (n + 1) - V‖ ≤
      (1 - (ρ - 1 / 2) * ((n : ℝ) + 1)⁻¹) * ‖(n : ℝ) • covSum G C N n - V‖ +
        ((n : ℝ) + 1)⁻¹ * (‖C n - (G * V + V * star G - V)‖ +
          (n : ℝ)⁻¹ * ‖G * V * star G - (G * V + V * star G - V)‖) := by
  obtain ⟨hn0, -, -⟩ := startTime_spec hρ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hid := sandwich_identity G (covSum G C N n) V (C n) hs.ne'
  rw [← covSum_succ G C hN] at hid
  set D := (n : ℝ) • covSum G C N n - V with hD
  set D' := ((n : ℝ) + 1) • covSum G C N (n + 1) - V with hD'
  set Γ' := G * V + V * star G - V with hΓ'
  have h1 : (n : ℝ) * ‖D'‖ ≤ ((n : ℝ) + 1) * ((1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 * ‖D‖) +
      (n : ℝ) * ((n : ℝ) + 1)⁻¹ * ‖C n - Γ'‖ + ((n : ℝ) + 1)⁻¹ * ‖G * V * star G - Γ'‖ := by
    have h2 : ‖(n : ℝ) • D'‖ = (n : ℝ) * ‖D'‖ := by rw [norm_smul, Real.norm_of_nonneg hn'.le]
    rw [← h2, hid]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_smul, Real.norm_of_nonneg hs.le]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      calc ‖(1 - ((n : ℝ) + 1)⁻¹ • G) * D * star (1 - ((n : ℝ) + 1)⁻¹ • G)‖
          ≤ ‖1 - ((n : ℝ) + 1)⁻¹ • G‖ * ‖D‖ * ‖star (1 - ((n : ℝ) + 1)⁻¹ • G)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖1 - ((n : ℝ) + 1)⁻¹ • G‖ ^ 2 * ‖D‖ := by
            rw [ContinuousLinearMap.star_eq_adjoint,
              (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H) (F := H)).norm_map]
            ring
        _ ≤ (1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 * ‖D‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hG 2) (norm_nonneg _)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h3 := mul_le_mul_of_nonneg_right (weighted_contraction_le hρ hn)
    (mul_nonneg hn'.le (norm_nonneg D))
  have e1 : ((n : ℝ) + 1) / n * (1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 * (n * ‖D‖) =
      ((n : ℝ) + 1) * ((1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 * ‖D‖) := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hn'
  have e2 : (n : ℝ) * ((1 - (ρ - 1 / 2) * ((n : ℝ) + 1)⁻¹) * ‖D‖ +
      ((n : ℝ) + 1)⁻¹ * (‖C n - Γ'‖ + (n : ℝ)⁻¹ * ‖G * V * star G - Γ'‖)) =
      (1 - (ρ - 1 / 2) * ((n : ℝ) + 1)⁻¹) * (n * ‖D‖) +
        (n : ℝ) * ((n : ℝ) + 1)⁻¹ * ‖C n - Γ'‖ + ((n : ℝ) + 1)⁻¹ * ‖G * V * star G - Γ'‖ := by
    field_simp
    ring
  rw [e2]
  linarith



theorem tendsto_scaled_covSum {n₁ : ℕ} (hρ : 1 / 2 < ρ) (hV : G * V + V * star G - V = Γ)
    (hn₁ : startTime ρ ≤ n₁) (hN : N ≤ n₁)
    (hG : ∀ n, n₁ ≤ n → ‖1 - ((n : ℝ) + 1)⁻¹ • G‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹)
    (hC : Tendsto C atTop (𝓝 Γ)) :
    Tendsto (fun n : ℕ => (n : ℝ) • covSum G C N n) atTop (𝓝 V) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hκ : 0 < ρ - 1 / 2 := by linarith
  have hη : Tendsto (fun n : ℕ => ‖C n - Γ‖ + (n : ℝ)⁻¹ * ‖G * V * star G - Γ‖) atTop (𝓝 0) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hC).add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        ‖G * V * star G - Γ‖)
    simpa using h1
  refine tendsto_zero_of_recursion (n₀ := n₁) hκ (fun n => norm_nonneg _) hη fun n hn => ?_
  have h := norm_scaled_covSum_succ_le V C hρ (hN.trans hn) (hn₁.trans hn) (hG n hn)
  rw [hV] at h
  push_cast
  exact h



theorem norm_scaled_covSum_le {c : ℝ} (hρ : 1 / 2 < ρ) (hV : G * V + V * star G - V = Γ)
    (hN : startTime ρ ≤ N)
    (hG : ∀ n, N ≤ n → ‖1 - ((n : ℝ) + 1)⁻¹ • G‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹)
    (hC : ∀ n, N ≤ n → ‖C n - Γ‖ ≤ c) :
    ∀ n, N ≤ n → ‖(n : ℝ) • covSum G C N n - V‖ ≤
      max ‖V‖ ((c + ‖G * V * star G - Γ‖) / (ρ - 1 / 2)) := by
  have hκ : 0 < ρ - 1 / 2 := by linarith
  have h0 : ‖(N : ℝ) • covSum G C N N - V‖ = ‖V‖ := by
    rw [covSum_of_le G C le_rfl, smul_zero, zero_sub, norm_neg]
  have h := le_max_of_recursion (x := fun n : ℕ => ‖(n : ℝ) • covSum G C N n - V‖)
    (e := c + ‖G * V * star G - Γ‖) (n₀ := N) hκ
    (fun n hn => rate_mul_inv_succ_le_one hρ (hN.trans hn)) fun n hn => by
      obtain ⟨hn0, -, -⟩ := startTime_spec hρ (hN.trans hn)
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      have h1 := norm_scaled_covSum_succ_le V C hρ hn (hN.trans hn) (hG n hn)
      rw [hV] at h1
      have h2 : (n : ℝ)⁻¹ * ‖G * V * star G - Γ‖ ≤ ‖G * V * star G - Γ‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn')
      have h3 : ((n : ℝ) + 1)⁻¹ * (‖C n - Γ‖ + (n : ℝ)⁻¹ * ‖G * V * star G - Γ‖) ≤
          ((n : ℝ) + 1)⁻¹ * (c + ‖G * V * star G - Γ‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (hC n hn) h2) (by positivity)
      push_cast
      linarith
  intro n hn
  have h4 := h n hn
  rwa [h0] at h4

omit [CompleteSpace H] in


theorem sq_norm_windowProd_le {n₁ j : ℕ} (hρ : 1 / 2 < ρ) (hn₁ : startTime ρ ≤ n₁)
    (hG : ∀ n, n₁ ≤ n → ‖1 - ((n : ℝ) + 1)⁻¹ • G‖ ≤ 1 - ρ * ((n : ℝ) + 1)⁻¹) (hj : n₁ ≤ j)
    (hjn : j < n) :
    (n : ℝ) * ((((j : ℝ) + 1)⁻¹) ^ 2 * ‖windowProd G (j + 1) n‖ ^ 2) ≤ incBound (ρ - 1 / 2) n := by
  induction n, Nat.succ_le_of_lt hjn using Nat.le_induction with
  | base =>
    have h1 : ‖windowProd G (j + 1) (j + 1)‖ ^ 2 ≤ 1 := by
      rw [windowProd_self, ContinuousLinearMap.one_def]
      exact pow_le_one₀ (norm_nonneg _) ContinuousLinearMap.norm_id_le
    have h2 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h3 : (((j + 1 : ℕ) : ℝ)) * ((((j : ℝ) + 1)⁻¹) ^ 2 * 1) = ((j : ℝ) + 1)⁻¹ := by
      push_cast
      field_simp
    calc ((j + 1 : ℕ) : ℝ) * ((((j : ℝ) + 1)⁻¹) ^ 2 * ‖windowProd G (j + 1) (j + 1)‖ ^ 2)
        ≤ ((j + 1 : ℕ) : ℝ) * ((((j : ℝ) + 1)⁻¹) ^ 2 * 1) := by gcongr
      _ = ((j : ℝ) + 1)⁻¹ := h3
      _ ≤ incBound (ρ - 1 / 2) (j + 1) := le_max_right _ _
  | succ n hn ih =>
    have hjn' : j < n := hn
    have hn₁n : n₁ ≤ n := hj.trans hjn'.le
    obtain ⟨hn0, -, -⟩ := startTime_spec hρ (hn₁.trans hn₁n)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h0 := contraction_nonneg hρ (hn₁.trans hn₁n)
    have h1 : ‖windowProd G (j + 1) (n + 1)‖ ^ 2 ≤
        (1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 * ‖windowProd G (j + 1) n‖ ^ 2 := by
      rw [windowProd_succ G hn, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hG n hn₁n) (norm_nonneg _))) 2
    have h2 := mul_le_mul_of_nonneg_right (weighted_contraction_le hρ (hn₁.trans hn₁n))
      (mul_nonneg hn'.le (mul_nonneg (sq_nonneg ((j : ℝ) + 1)⁻¹)
        (sq_nonneg ‖windowProd G (j + 1) n‖)))
    have h3 : 0 ≤ 1 - (ρ - 1 / 2) * ((n : ℝ) + 1)⁻¹ := by
      linarith [rate_mul_inv_succ_le_one hρ (hn₁.trans hn₁n)]
    have e1 : ((n : ℝ) + 1) / n * (1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 *
        (n * ((((j : ℝ) + 1)⁻¹) ^ 2 * ‖windowProd G (j + 1) n‖ ^ 2)) =
        ((n : ℝ) + 1) * ((((j : ℝ) + 1)⁻¹) ^ 2 *
          ((1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 * ‖windowProd G (j + 1) n‖ ^ 2)) := by
      field_simp
    calc ((n + 1 : ℕ) : ℝ) * ((((j : ℝ) + 1)⁻¹) ^ 2 * ‖windowProd G (j + 1) (n + 1)‖ ^ 2)
        ≤ ((n : ℝ) + 1) * ((((j : ℝ) + 1)⁻¹) ^ 2 *
            ((1 - ρ * ((n : ℝ) + 1)⁻¹) ^ 2 * ‖windowProd G (j + 1) n‖ ^ 2)) := by
          push_cast
          gcongr
      _ ≤ (1 - (ρ - 1 / 2) * ((n : ℝ) + 1)⁻¹) *
            (n * ((((j : ℝ) + 1)⁻¹) ^ 2 * ‖windowProd G (j + 1) n‖ ^ 2)) := by
          rw [← e1]
          exact h2
      _ ≤ (1 - (ρ - 1 / 2) * ((n : ℝ) + 1)⁻¹) * incBound (ρ - 1 / 2) n :=
          mul_le_mul_of_nonneg_left (ih hjn') h3
      _ ≤ incBound (ρ - 1 / 2) (n + 1) := le_max_left _ _

end CovarianceLoss.ExternalLimit
