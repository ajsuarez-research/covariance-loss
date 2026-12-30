import CovarianceLoss.Intervention.BlockRecursion
import CovarianceLoss.Intervention.MeanSquare













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped Topology ENNReal

section Norms

variable {Ω F : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup F]

theorem lpNorm_natCast_pow {f : Ω → F} (hf : AEStronglyMeasurable f μ) {k : ℕ} (hk : k ≠ 0) :
    lpNorm f k μ ^ k = ∫ ω, ‖f ω‖ ^ k ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hk) (ENNReal.natCast_ne_top k) hf,
    ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun ω => by positivity) hk

 
theorem lpNorm_natCast_le {f : Ω → F} (hf : AEStronglyMeasurable f μ) {k : ℕ} (hk : k ≠ 0) {c : ℝ}
    (hc : 0 ≤ c) (h : ∫ ω, ‖f ω‖ ^ k ∂μ ≤ c ^ k) : lpNorm f k μ ≤ c := by
  rw [← lpNorm_natCast_pow hf hk] at h
  exact le_of_pow_le_pow_left₀ hk hc h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {a κ β : ℝ} {m : ℕ → ℝ} {u : ℕ → Ω → ℝ}
  {g ζ U : ℕ → Ω → H}

 
theorem BudgetedRecursion.lpNorm_two_blockNoise_le (h : BudgetedRecursion μ ℱ a κ β m u g ζ U)
    (hβ : 0 ≤ β) (N n : ℕ) :
    lpNorm (fun ω => partialSups (fun k => ‖blockNoise ζ N k ω‖) n) 2 μ ≤ 2 * β * √n := by
  have hS := h.boundedMartingale_blockNoise N
  have h1 := lpNorm_natCast_le (h.memLp_blockNoiseSup (p := 2) N n).aestronglyMeasurable
    two_ne_zero (by positivity : 0 ≤ 2 * β * √n) (by
      simp only [Real.norm_of_nonneg (BoundedMartingale.partialSups_nonneg _ _)]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact hS.integral_sq_partialSups_const_le n)
  exact_mod_cast h1

 
theorem BudgetedRecursion.lpNorm_four_blockNoise_le (h : BudgetedRecursion μ ℱ a κ β m u g ζ U)
    (hβ : 0 ≤ β) (N n : ℕ) :
    lpNorm (fun ω => partialSups (fun k => ‖blockNoise ζ N k ω‖) n) 4 μ ≤ 2 * β * √n := by
  have hS := h.boundedMartingale_blockNoise N
  have h1 := lpNorm_natCast_le (h.memLp_blockNoiseSup (p := 4) N n).aestronglyMeasurable
    four_ne_zero (by positivity : 0 ≤ 2 * β * √n) (by
      simp only [Real.norm_of_nonneg (BoundedMartingale.partialSups_nonneg _ _)]
      have h2 : √(n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [mul_pow, h2]
      exact hS.integral_pow_four_partialSups_const_le n)
  exact_mod_cast h1

end Norms

section Lemma

universe v w

 
theorem lpNorm_le_of_blockSup {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {H : Type*}
    [NormedAddCommGroup H] {p : ℝ≥0∞} {U : ℕ → Ω → H} (hU : ∀ n, MemLp (U n) p μ) {C D : ℝ}
    (hD : lpNorm (U 0) p μ ≤ D)
    (hC : ∀ k : ℕ, lpNorm (blockSup U (2 ^ k) (2 ^ k)) p μ ≤ C * √(2 ^ k)) (n : ℕ) :
    lpNorm (U n) p μ ≤ max C D * √(n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Or.inr hD
  · have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h1
    have h3 : j ≤ 2 ^ Nat.log 2 n := by
      rw [pow_succ] at h2
      omega
    have h4 : lpNorm (U n) p μ ≤ C * √(2 ^ Nat.log 2 n) := by
      refine (lpNorm_mono_real (memLp_partialSups_norm (fun k => hU (2 ^ Nat.log 2 n + k)) _)
        fun ω => ?_).trans (hC (Nat.log 2 n))
      nth_rw 1 [hj]
      exact norm_le_blockSup U _ h3 ω
    have h5 : √(2 ^ Nat.log 2 n : ℝ) ≤ √(n + 1) := by
      refine Real.sqrt_le_sqrt ?_
      have : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
      push_cast at this
      linarith
    have h6 : 0 ≤ C := by
      have h7 := lpNorm_nonneg.trans (hC 0)
      rwa [pow_zero, Real.sqrt_one, mul_one] at h7
    exact h4.trans ((mul_le_mul_of_nonneg_left h5 h6).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))




theorem exists_fourth_moment_le {a κ β D : ℝ} {m : ℕ → ℝ} (ha : 0 < a) (hκ : 0 ≤ κ) (hβ : 0 ≤ β)
    (hD : 0 ≤ D) (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type v} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
      [IsProbabilityMeasure μ] {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {ℱ : Filtration ℕ m₀} {u : ℕ → Ω → ℝ} {g ζ U : ℕ → Ω → H},
      BudgetedRecursion μ ℱ a κ β m u g ζ U → MemLp (U 0) 4 μ → ∫ ω, ‖U 0 ω‖ ^ 4 ∂μ ≤ D ^ 4 →
        ∀ n : ℕ, ∫ ω, ‖U n ω‖ ^ 4 ∂μ ≤ C * (n + 1) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_lpNorm_blockSup_le.{v, w} (c := 2 * β) (D := D) ha hκ hβ
    (by positivity) hD hm (p := 4) (by norm_num)
  refine ⟨max C D ^ 4, by positivity, fun {Ω m₀ μ _ H _ _ _ ℱ u g ζ U} hr h0 hD' n => ?_⟩
  have hU := hr.memLp ha hκ h0
  have h1 : lpNorm (U 0) 4 μ ≤ D := by
    exact_mod_cast lpNorm_natCast_le h0.aestronglyMeasurable four_ne_zero hD hD'
  have h2 := lpNorm_le_of_blockSup hU h1
    (h hr h0 h1 fun N => hr.lpNorm_four_blockNoise_le hβ N N) n
  have h3 := pow_le_pow_left₀ lpNorm_nonneg h2 4
  have h4 : lpNorm (U n) 4 μ ^ 4 = ∫ ω, ‖U n ω‖ ^ 4 ∂μ := by
    exact_mod_cast lpNorm_natCast_pow (hU n).aestronglyMeasurable four_ne_zero
  have h5 : √((n : ℝ) + 1) ^ 4 = ((n : ℝ) + 1) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  rwa [h4, mul_pow, h5] at h3

end Lemma

section Rule

universe u v

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {Ψ : E → H} {B : ℝ}

 
noncomputable def meanError (R : HarmonicRule E a) (Ψ : E → H) (P : Measure E) (n : ℕ)
    (ω : ℕ → E) : H :=
  ∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, Ψ y ∂P

variable (R : HarmonicRule E a) (P : Measure E) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem stronglyMeasurable_meanError (hΨ : StronglyMeasurable Ψ) (n : ℕ) :
    StronglyMeasurable (meanError R Ψ P n) :=
  ((hΨ.integral_kernel (κ := R.opinion n)).comp_measurable (measurable_samplePrefix n)).sub
    stronglyMeasurable_const

theorem norm_meanError_le (hB : ∀ y, ‖Ψ y‖ ≤ B) (n : ℕ) (ω : ℕ → E) :
    ‖meanError R Ψ P n ω‖ ≤ 2 * B := by
  have h (q : Measure E) [IsProbabilityMeasure q] : ‖∫ y, Ψ y ∂q‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := q) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  rw [meanError]
  linarith [norm_sub_le (∫ y, Ψ y ∂(R.opinion n (samplePrefix n ω))) (∫ y, Ψ y ∂P),
    h (R.opinion n (samplePrefix n ω)), h P]

theorem memLp_meanError (hΨ : StronglyMeasurable Ψ) (hB : ∀ y, ‖Ψ y‖ ≤ B) (n : ℕ) (p : ℝ≥0∞) :
    MemLp (meanError R Ψ P n) p (Measure.infinitePi fun _ : ℕ => P) :=
  MemLp.of_bound (stronglyMeasurable_meanError R P hΨ n).aestronglyMeasurable _
    (ae_of_all _ (norm_meanError_le R P hB n))

omit [IsProbabilityMeasure P] in
theorem norm_scaledError_eq (ha : 0 ≤ a) (n : ℕ) (ω : ℕ → E) :
    ‖Mixture.scaledError R Ψ P n ω‖ = (a + n) * ‖meanError R Ψ P n ω‖ := by
  rw [Mixture.scaledError, norm_smul, Real.norm_of_nonneg (by positivity), meanError]

 
theorem integral_sq_le_sqrt {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 4 μ) :
    (∫ ω, f ω ^ 2 ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 4 ∂μ := by
  have h1 : MemLp (fun ω => f ω ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).2 ?_
    have h2 := hf.integrable_norm_pow (p := 4) (by norm_num)
    refine h2.congr (ae_of_all _ fun ω => ?_)
    have h3 : |f ω| ^ 4 = f ω ^ 4 := (by decide : Even 4).pow_abs (f ω)
    calc ‖f ω‖ ^ 4 = f ω ^ 4 := h3
      _ = (f ω ^ 2) ^ 2 := by ring
  have h3 := variance_nonneg (fun ω => f ω ^ 2) μ
  rw [variance_eq_sub h1] at h3
  simp only [Pi.pow_apply, ← pow_mul] at h3
  exact sub_nonneg.1 h3

variable [StandardBorelSpace E] [Nonempty E] [CompleteSpace H]




theorem exists_moment_bounds {a : ℝ} (ha : 0 < a) {m : ℕ → ℝ} (B L : ℝ)
    (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type u) [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
      (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (R : HarmonicRule E a) (M : Mixture R) (Ψ : E → H) (P : Measure E) [IsProbabilityMeasure P],
      M.WithinBudget m → M.BoundedOperators Ψ L → StronglyMeasurable Ψ → (∀ y, ‖Ψ y‖ ≤ B) →
        (∀ n : ℕ, ∫ ω, ‖meanError R Ψ P n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
          C / (n + 1)) ∧
        (∀ n : ℕ, ∫ ω, ‖meanError R Ψ P n ω‖ ^ 4 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
          C / (n + 1) ^ 2) ∧
        ∀ k : ℕ, lpNorm (blockSup (meanError R Ψ P) (2 ^ k) (2 ^ k)) 2
          (Measure.infinitePi fun _ : ℕ => P) ≤ C / √(2 ^ k) := by
  rcases lt_or_ge L 0 with hL | hL
  · refine ⟨0, le_rfl, fun E _ _ _ H _ _ _ R M Ψ P _ _ S => ?_⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty (Fin 0 → E))
    exact absurd ((norm_nonneg _).trans (S.norm_op_le 0 x)) (not_le.2 hL)
  have hκ : 0 ≤ 1 + L := by linarith
  have hβ : 0 ≤ 2 * |B| := by positivity
  have hD : 0 ≤ 2 * |B| * a := by positivity
  obtain ⟨C₄, hC₄, h₄⟩ := exists_fourth_moment_le.{u, v} ha hκ hβ hD hm
  obtain ⟨C₂, hC₂, h₂⟩ := exists_lpNorm_blockSup_le.{u, v} (c := 2 * (2 * |B|)) (D := 2 * |B| * a)
    ha hκ hβ (by positivity) hD hm (p := 2) (by norm_num)
  set b := min a 1 with hb
  have hb0 : 0 < b := lt_min ha one_pos
  have hC0 : 0 ≤ C₄ / b ^ 4 := by positivity
  refine ⟨max (max (√(C₄ / b ^ 4)) (C₄ / b ^ 4)) C₂, le_max_of_le_right hC₂,
    fun E _ _ _ H _ _ _ R M Ψ P _ hbud S hΨ hB => ?_⟩
  have hB' (y : E) : ‖Ψ y‖ ≤ |B| := (hB y).trans (le_abs_self B)
  have hr := Mixture.budgetedRecursion P ha hbud S hΨ hB'
  have hU (n : ℕ) (p : ℝ≥0∞) : MemLp (Mixture.scaledError R Ψ P n) p
      (Measure.infinitePi fun _ : ℕ => P) :=
    (memLp_meanError R P hΨ hB' n p).const_smul (a + n)
  have hU0 (ω : ℕ → E) : ‖Mixture.scaledError R Ψ P 0 ω‖ ≤ 2 * |B| * a := by
    simpa using Mixture.norm_scaledError_le P ha.le hB' 0 ω
  have hU4 : ∫ ω, ‖Mixture.scaledError R Ψ P 0 ω‖ ^ 4 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      (2 * |B| * a) ^ 4 := by
    have h1 := integral_mono_of_nonneg (μ := Measure.infinitePi fun _ : ℕ => P)
      (ae_of_all _ fun ω => by positivity) (integrable_const ((2 * |B| * a) ^ 4))
      (ae_of_all _ fun ω => pow_le_pow_left₀ (norm_nonneg _) (hU0 ω) 4)
    simpa using h1
  have hfour (n : ℕ) : ∫ ω, ‖meanError R Ψ P n ω‖ ^ 4 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      C₄ / b ^ 4 / (n + 1) ^ 2 := by
    have h1 := h₄ hr (hU 0 4) hU4 n
    simp only [norm_scaledError_eq R P ha.le, mul_pow] at h1
    rw [integral_const_mul] at h1
    have h2 : b * (n + 1) ≤ a + n := by
      have h3 : b * n ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg n) (min_le_right _ _)
      linarith [min_le_left a 1]
    have h4 : (b * (n + 1)) ^ 4 ≤ (a + n) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
    have h5 : 0 ≤ ∫ ω, ‖meanError R Ψ P n ω‖ ^ 4 ∂(Measure.infinitePi fun _ : ℕ => P) :=
      integral_nonneg fun ω => by positivity
    rw [div_div, le_div_iff₀ (by positivity)]
    have h6 := (mul_le_mul_of_nonneg_right h4 h5).trans h1
    have h7 : (0 : ℝ) < (n + 1) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h7
    calc _ = (b * (n + 1)) ^ 4 * ∫ ω, ‖meanError R Ψ P n ω‖ ^ 4
          ∂(Measure.infinitePi fun _ : ℕ => P) := by ring
      _ ≤ _ := h6
  refine ⟨fun n => ?_, fun n => (hfour n).trans ?_, fun k => ?_⟩
  · have h1 := (integral_sq_le_sqrt (memLp_meanError R P hΨ hB' n 4).norm).trans (hfour n)
    have h2 := Real.le_sqrt_of_sq_le h1
    rw [Real.sqrt_div hC0, Real.sqrt_sq (by positivity)] at h2
    exact h2.trans (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (by positivity))
  · exact div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)
  · have h0 : lpNorm (Mixture.scaledError R Ψ P 0) 2 (Measure.infinitePi fun _ : ℕ => P) ≤
        2 * |B| * a := by
      have h1 := lpNorm_mono_real (memLp_const (2 * |B| * a)) hU0
        (μ := Measure.infinitePi fun _ : ℕ => P) (p := 2)
      rwa [lpNorm_const two_ne_zero (IsProbabilityMeasure.ne_zero _), probReal_univ,
        Real.one_rpow, mul_one, Real.norm_of_nonneg hD] at h1
    have h1 := h₂ hr (hU 0 2) h0 (fun N => hr.lpNorm_two_blockNoise_le hβ N N) k
    have hs : 0 < √(2 ^ k : ℝ) := by positivity
    have h2 : √(2 ^ k : ℝ) ^ 2 = 2 ^ k := Real.sq_sqrt (by positivity)
    have h3 : lpNorm (blockSup (meanError R Ψ P) (2 ^ k) (2 ^ k)) 2
        (Measure.infinitePi fun _ : ℕ => P) ≤
          (2 ^ k : ℝ)⁻¹ * lpNorm (blockSup (Mixture.scaledError R Ψ P) (2 ^ k) (2 ^ k)) 2
            (Measure.infinitePi fun _ : ℕ => P) := by
      have h4 := lpNorm_const_smul (p := 2) ((2 ^ k : ℝ)⁻¹)
        (blockSup (Mixture.scaledError R Ψ P) (2 ^ k) (2 ^ k)) (Measure.infinitePi fun _ : ℕ => P)
      rw [Real.nnNorm_of_nonneg (by positivity), NNReal.coe_mk] at h4
      rw [← h4]
      refine lpNorm_mono_real ((BudgetedRecursion.memLp_blockSup (fun n => hU n 2) _ _).const_smul
        _) fun ω => ?_
      rw [Real.norm_of_nonneg (blockSup_nonneg _ _ _ ω), Pi.smul_apply, smul_eq_mul]
      refine partialSups_le _ _ _ fun j hj => ?_
      rw [le_inv_mul_iff₀ (by positivity)]
      refine le_trans ?_ (norm_le_blockSup (Mixture.scaledError R Ψ P) (2 ^ k) hj ω)
      rw [norm_scaledError_eq R P ha.le]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
    refine h3.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le_max_right _ C₂) hs.le)
    rw [eq_div_iff hs.ne', mul_assoc, mul_assoc, ← pow_two, h2]
    field_simp

end Rule

end CovarianceLoss.Intervention
