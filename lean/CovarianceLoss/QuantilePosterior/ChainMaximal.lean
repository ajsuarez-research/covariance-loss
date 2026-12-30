import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov



















namespace CovarianceLoss.QuantilePosterior

open MeasureTheory Finset Filter
open scoped Topology ENNReal

theorem add_pow_four_le (x y : ℝ) : (x + y) ^ 4 ≤ 216 * x ^ 4 + 216 / 125 * y ^ 4 := by
  have h : 0 ≤ 91 * y ^ 2 + 410 * (x * y) + 1075 * x ^ 2 := by
    nlinarith [sq_nonneg (91 * y + 205 * x), sq_nonneg x]
  nlinarith [mul_nonneg (sq_nonneg (y - 5 * x)) h]





theorem exists_dominating_chain {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SeminormedAddCommGroup E] {S : ℕ → Ω → E} {G : ℕ → ℝ} (hG : Monotone G) {A : ℝ} (hA : 0 ≤ A)
    (hi : ∀ i j, Integrable (fun ω => ‖S j ω - S i ω‖ ^ 4) μ)
    (h : ∀ i j, i ≤ j → ∫ ω, ‖S j ω - S i ω‖ ^ 4 ∂μ ≤ A * (G j - G i) ^ 2) (m a : ℕ) :
    ∃ N : Ω → ℝ, Integrable N μ ∧ (∀ ω, 0 ≤ N ω) ∧
      (∀ j ≤ m, ∀ ω, ‖S (a + j) ω - S a ω‖ ^ 4 ≤ N ω) ∧
        ∫ ω, N ω ∂μ ≤ 1600 * A * (G (a + m) - G a) ^ 2 := by
  classical
  induction m using Nat.strong_induction_on generalizing a with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨fun _ => 0, integrable_zero _ _ _, fun _ => le_rfl, fun j hj ω => ?_, by simp⟩
      rw [Nat.le_zero.1 hj, add_zero, sub_self, norm_zero]
      norm_num
    · set U := G (a + m) - G a with hU
      have hU0 : 0 ≤ U := sub_nonneg.2 (hG (Nat.le_add_right a m))
      have hm1 : a + (m - 1) + 1 = a + m := by omega
      have hex : ∃ i, U / 2 ≤ G (a + i + 1) - G a := ⟨m - 1, by rw [hm1]; linarith⟩
      obtain ⟨i, hi1, hi2⟩ : ∃ i, U / 2 ≤ G (a + i + 1) - G a ∧
          ∀ k < i, ¬U / 2 ≤ G (a + k + 1) - G a :=
        ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
      have him : i < m := by
        by_contra hc
        exact hi2 (m - 1) (by omega) (by rw [hm1]; linarith)
      have hleft : G (a + i) - G a ≤ U / 2 := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · rw [h0, add_zero, sub_self]
          positivity
        · have h1 := hi2 (i - 1) (by omega)
          rw [show a + (i - 1) + 1 = a + i by omega] at h1
          exact (not_le.1 h1).le
      obtain ⟨N₁, h10, h11, h12, h13⟩ := ih i him a
      obtain ⟨N₂, h20, h21, h22, h23⟩ := ih (m - (i + 1)) (by omega) (a + i + 1)
      rw [show a + i + 1 + (m - (i + 1)) = a + m by omega] at h23
      have h30 := (hi a (a + i + 1)).const_mul 216
      have h31 : Integrable (fun ω => 216 / 125 * (N₁ ω + N₂ ω)) μ := (h10.add h20).const_mul _
      refine ⟨fun ω => 216 * ‖S (a + i + 1) ω - S a ω‖ ^ 4 + 216 / 125 * (N₁ ω + N₂ ω),
        h30.add h31, fun ω => ?_, fun j hj ω => ?_, ?_⟩
      · have := h11 ω
        have := h21 ω
        positivity
      · have h4 : 0 ≤ ‖S (a + i + 1) ω - S a ω‖ ^ 4 := by positivity
        rcases Nat.lt_or_ge i j with hij | hij
        · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
          have h5 := h22 l (by omega) ω
          have h6 : ‖S (a + (i.succ + l)) ω - S a ω‖ ≤
              ‖S (a + i + 1) ω - S a ω‖ + ‖S (a + i + 1 + l) ω - S (a + i + 1) ω‖ := by
            rw [show a + (i.succ + l) = a + i + 1 + l by omega]
            exact (norm_sub_le_norm_sub_add_norm_sub (S (a + i + 1 + l) ω) (S (a + i + 1) ω)
              (S a ω)).trans_eq (add_comm _ _)
          refine (pow_le_pow_left₀ (norm_nonneg _) h6 4).trans ((add_pow_four_le _ _).trans ?_)
          linarith [h11 ω]
        · have h5 := h12 j hij ω
          linarith [h11 ω, h21 ω]
      · have h6 : ∫ ω, 216 * ‖S (a + i + 1) ω - S a ω‖ ^ 4 + 216 / 125 * (N₁ ω + N₂ ω) ∂μ =
            216 * ∫ ω, ‖S (a + i + 1) ω - S a ω‖ ^ 4 ∂μ +
              216 / 125 * (∫ ω, N₁ ω ∂μ + ∫ ω, N₂ ω ∂μ) := by
          rw [integral_add h30 h31, integral_const_mul, integral_const_mul, integral_add h10 h20]
        have h7 := h a (a + i + 1) (by omega)
        have h8 : 0 ≤ G (a + i + 1) - G a := sub_nonneg.2 (hG (by omega))
        have h9 : G (a + i + 1) ≤ G (a + m) := hG (by omega)
        have h14 : (G (a + i + 1) - G a) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ h8 (by linarith) 2
        have h15 : (G (a + i) - G a) ^ 2 ≤ (U / 2) ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.2 (hG (Nat.le_add_right a i))) hleft 2
        have h16 : (G (a + m) - G (a + i + 1)) ^ 2 ≤ (U / 2) ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.2 h9) (by linarith) 2
        have h17 := mul_le_mul_of_nonneg_left h14 hA
        have h18 := mul_le_mul_of_nonneg_left h15 (by positivity : 0 ≤ 1600 * A)
        have h19 := mul_le_mul_of_nonneg_left h16 (by positivity : 0 ≤ 1600 * A)
        have h20' : 0 ≤ A * U ^ 2 := by positivity
        rw [h6]
        nlinarith

section Convergence

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddCommGroup E]
  {S : ℕ → Ω → E} {G : ℕ → ℝ} {A V : ℝ}

 
theorem measure_exists_le_of_chain [IsFiniteMeasure μ] (hG : Monotone G) (hA : 0 ≤ A)
    (hi : ∀ i j, Integrable (fun ω => ‖S j ω - S i ω‖ ^ 4) μ)
    (h : ∀ i j, i ≤ j → ∫ ω, ‖S j ω - S i ω‖ ^ 4 ∂μ ≤ A * (G j - G i) ^ 2) (hV : ∀ k, G k ≤ V)
    {ε : ℝ} (hε : 0 < ε) (a : ℕ) : μ {ω | ∃ j, ε ≤ ‖S (a + j) ω - S a ω‖} ≤
      ENNReal.ofReal (1600 * A * (V - G a) ^ 2 / ε ^ 4) := by
  have h1 : {ω | ∃ j, ε ≤ ‖S (a + j) ω - S a ω‖} =
      ⋃ m : ℕ, {ω | ∃ j ≤ m, ε ≤ ‖S (a + j) ω - S a ω‖} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, j, le_rfl, hj⟩, fun ⟨_, j, _, hj⟩ => ⟨j, hj⟩⟩
  have h2 : Monotone fun m : ℕ => {ω | ∃ j ≤ m, ε ≤ ‖S (a + j) ω - S a ω‖} :=
    fun _ _ hmn _ ⟨j, hj, hω⟩ => ⟨j, hj.trans hmn, hω⟩
  rw [h1, h2.measure_iUnion]
  refine iSup_le fun m => ?_
  obtain ⟨N, hN, hN0, hN1, hN2⟩ := exists_dominating_chain hG hA hi h m a
  have h3 : {ω | ∃ j ≤ m, ε ≤ ‖S (a + j) ω - S a ω‖} ⊆ {ω | ε ^ 4 ≤ N ω} := by
    rintro ω ⟨j, hj, hω⟩
    exact (pow_le_pow_left₀ hε.le hω 4).trans (hN1 j hj ω)
  refine (measure_mono h3).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hN0) hN _).trans (hN2.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_left₀ (sub_nonneg.2 (hG (Nat.le_add_right a m))) (by linarith [hV (a + m)]) 2



theorem ae_cauchySeq_of_chain [IsFiniteMeasure μ] (hG : Monotone G) (hA : 0 ≤ A)
    (hi : ∀ i j, Integrable (fun ω => ‖S j ω - S i ω‖ ^ 4) μ)
    (h : ∀ i j, i ≤ j → ∫ ω, ‖S j ω - S i ω‖ ^ 4 ∂μ ≤ A * (G j - G i) ^ 2)
    (hV : Tendsto G atTop (𝓝 V)) : ∀ᵐ ω ∂μ, CauchySeq fun k => S k ω := by
  have h1 (r : ℕ) : ∀ᵐ ω ∂μ, ∃ a, ∀ j, ‖S (a + j) ω - S a ω‖ < 1 / ((r : ℝ) + 1) := by
    have hr : 0 < 1 / ((r : ℝ) + 1) := by positivity
    have h2 : Tendsto (fun a => ENNReal.ofReal
        (1600 * A * (V - G a) ^ 2 / (1 / ((r : ℝ) + 1)) ^ 4)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun a => 1600 * A * (V - G a) ^ 2 / (1 / ((r : ℝ) + 1)) ^ 4) atTop
          (𝓝 0) := by
        have h4 := (((hV.const_sub V).pow 2).const_mul (1600 * A)).div_const
          ((1 / ((r : ℝ) + 1)) ^ 4)
        rwa [sub_self, zero_pow two_ne_zero, mul_zero, zero_div] at h4
      simpa using ENNReal.tendsto_ofReal h3
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' h2 fun a => ?_) zero_le
    refine (measure_mono fun ω hω => ?_).trans
      (measure_exists_le_of_chain hG hA hi h (hG.ge_of_tendsto hV) hr a)
    simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_lt] at hω ⊢
    exact hω a
  filter_upwards [ae_all_iff.2 h1] with ω hω
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  obtain ⟨a, ha⟩ := hω r
  refine ⟨a, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [dist_eq_norm]
  exact (ha j).trans hr

 
theorem integral_le_of_ae_tendsto {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {c : ℕ → ℝ} {C : ℝ}
    (h0 : ∀ n ω, 0 ≤ f n ω) (hi : ∀ n, Integrable (f n) μ) (hc : ∀ n, ∫ ω, f n ω ∂μ ≤ c n)
    (hC : Tendsto c atTop (𝓝 C)) (h : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Integrable g μ ∧ ∫ ω, g ω ∂μ ≤ C := by
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) h
  have hg0 : 0 ≤ᵐ[μ] g := h.mono fun ω hω => ge_of_tendsto' hω fun n => h0 n ω
  have hC0 : 0 ≤ C := ge_of_tendsto' hC fun n => (integral_nonneg (h0 n)).trans (hc n)
  have h1 : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤ ENNReal.ofReal C := by
    have h2 : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤
        liminf (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ) atTop := by
      refine (lintegral_congr_ae ?_).trans_le
        (lintegral_liminf_le' fun n => (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      filter_upwards [h] with ω hω
      exact (ENNReal.tendsto_ofReal hω).liminf_eq.symm
    refine h2.trans ?_
    rw [← (ENNReal.tendsto_ofReal hC).liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (h0 n))]
    exact ENNReal.ofReal_le_ofReal (hc n)
  have h3 : Integrable g μ := by
    refine ⟨hgm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hg0]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h3, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hg0 hgm]
  exact ENNReal.toReal_le_of_le_ofReal hC0 h1

end Convergence

section Signs

 
def coinSign (b : Bool) : ℝ := bif b then 1 else -1

theorem sum_cons_signs {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ e, f e = ∑ e : Fin n → Bool, (f (Fin.cons true e) + f (Fin.cons false e)) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  rfl

theorem sum_signs_cons {n : ℕ} (c : Fin (n + 1) → ℝ) (b : Bool) (e : Fin n → Bool) :
    ∑ i, coinSign ((Fin.cons b e : Fin (n + 1) → Bool) i) * c i =
      coinSign b * c 0 + ∑ i, coinSign (e i) * c i.succ := by
  rw [Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]

theorem sum_signs_sq : ∀ {n : ℕ} (c : Fin n → ℝ),
    ∑ e : Fin n → Bool, (∑ i, coinSign (e i) * c i) ^ 2 = 2 ^ n * ∑ i, c i ^ 2
  | 0, c => by simp
  | n + 1, c => by
    have ih := sum_signs_sq fun i => c i.succ
    rw [sum_cons_signs, Fin.sum_univ_succ]
    simp only [sum_signs_cons]
    have h (e : Fin n → Bool) : (coinSign true * c 0 + ∑ i, coinSign (e i) * c i.succ) ^ 2 +
        (coinSign false * c 0 + ∑ i, coinSign (e i) * c i.succ) ^ 2 =
          2 * c 0 ^ 2 + 2 * (∑ i, coinSign (e i) * c i.succ) ^ 2 := by
      simp only [coinSign, Bool.cond_true, Bool.cond_false]
      ring
    simp only [h]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ih]
    push_cast
    ring

 
theorem sum_signs_pow_four_le : ∀ {n : ℕ} (c : Fin n → ℝ),
    ∑ e : Fin n → Bool, (∑ i, coinSign (e i) * c i) ^ 4 ≤ 2 ^ n * 3 * (∑ i, c i ^ 2) ^ 2
  | 0, c => by simp
  | n + 1, c => by
    have ih := sum_signs_pow_four_le fun i => c i.succ
    have h2 := sum_signs_sq fun i => c i.succ
    rw [sum_cons_signs, Fin.sum_univ_succ]
    simp only [sum_signs_cons]
    have h (e : Fin n → Bool) : (coinSign true * c 0 + ∑ i, coinSign (e i) * c i.succ) ^ 4 +
        (coinSign false * c 0 + ∑ i, coinSign (e i) * c i.succ) ^ 4 =
          2 * c 0 ^ 4 + 12 * c 0 ^ 2 * (∑ i, coinSign (e i) * c i.succ) ^ 2 +
            2 * (∑ i, coinSign (e i) * c i.succ) ^ 4 := by
      simp only [coinSign, Bool.cond_true, Bool.cond_false]
      ring
    simp only [h]
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← mul_sum, h2]
    push_cast
    have h3 : 0 ≤ (2 : ℝ) ^ n * c 0 ^ 4 := by positivity
    have h4 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [h4]
    nlinarith

end Signs

end CovarianceLoss.QuantilePosterior
