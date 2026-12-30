import CovarianceLoss.Interior.StoppedContiguity
















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Interior
open scoped ENNReal Topology

universe u

section Recursion

variable {E : Type*} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]
  {ν : Measure (ℕ → E)} [IsProbabilityMeasure ν] {κ : ∀ m, Kernel (Fin m → E) E}
  [∀ m, IsMarkovKernel (κ m)] {n : ℕ} {V : ∀ m, (Fin m → E) → ℝ} {a : ℝ} {c : ℕ}




theorem window_moment_pow_le (h : DrawsFrom ν κ n) (hn : 0 < n) (ha : 0 ≤ a)
    (hV0 : ∀ m z, 0 ≤ V m z)
    (hstep : ∀ m z, ∫ y, V (m + 1) (Fin.snoc (α := fun _ => E) z y) ∂(κ m z) ≤
      (1 + c * (a + m + 1)⁻¹) * V m z + (a + m + 1)⁻¹ ^ 2) (k : ℕ) :
    ∫ ω, V (n + k) (samplePrefix (n + k) ω) ∂ν ≤ (((n + k : ℕ) : ℝ) / n) ^ c *
      (∫ ω, V n (samplePrefix n ω) ∂ν + (1 / n - 1 / ((n + k : ℕ) : ℝ))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction k with
  | zero => simp [hn'.ne']
  | succ k ih =>
    set s : ℝ := ((n + k : ℕ) : ℝ) with hs
    have hns : (n : ℝ) ≤ s := by
      rw [hs]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hs0 : 0 < s := hn'.trans_le hns
    have hs1 : ((n + (k + 1) : ℕ) : ℝ) = s + 1 := by
      rw [hs]
      push_cast
      ring
    set γ := (a + s + 1)⁻¹ with hγ
    have hγ0 : 0 ≤ γ := by positivity
    have hγ1 : γ ≤ 1 / (s + 1) := by
      rw [hγ, one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    set U₀ := ∫ ω, V n (samplePrefix n ω) ∂ν
    set U := ∫ ω, V (n + k) (samplePrefix (n + k) ω) ∂ν with hU
    have hUk : 0 ≤ U := integral_nonneg fun ω => hV0 _ _
    have h1 : ∫ ω, V (n + (k + 1)) (samplePrefix (n + (k + 1)) ω) ∂ν ≤
        (1 + c * γ) * U + γ ^ 2 := by
      refine (h.integral_snoc k (V (n + k + 1))).trans_le ?_
      have h2 : ∫ ω, ((1 + c * γ) * V (n + k) (samplePrefix (n + k) ω) + γ ^ 2) ∂ν =
          (1 + c * γ) * U + γ ^ 2 := by
        rw [integral_add ((integrable_samplePrefix (V (n + k))).const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      rw [← h2]
      exact integral_mono
        (integrable_samplePrefix fun z => ∫ y, V (n + k + 1) (Fin.snoc (α := fun _ => E) z y)
          ∂(κ (n + k) z))
        (integrable_samplePrefix fun z => (1 + c * γ) * V (n + k) z + γ ^ 2)
        fun ω => hstep (n + k) _
    have h3 : 1 + c * γ ≤ ((s + 1) / s) ^ c := by
      have h4 : (-2 : ℝ) ≤ 1 / s := by
        have : 0 < 1 / s := by positivity
        linarith
      have h5 : γ ≤ 1 / s := hγ1.trans (one_div_le_one_div_of_le hs0 (by linarith))
      have h6 : (s + 1) / s = 1 + 1 / s := by
        rw [add_div, div_self hs0.ne']
      rw [h6]
      refine le_trans ?_ (one_add_mul_le_pow h4 c)
      linarith [mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) c)]
    have h7 : γ ^ 2 ≤ 1 / s - 1 / (s + 1) := by
      have h8 : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by
        field_simp
        ring
      rw [h8]
      refine (pow_le_pow_left₀ hγ0 hγ1 2).trans ?_
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h8 : ((s + 1) / n) ^ c = ((s + 1) / s) ^ c * (s / n) ^ c := by
      rw [← mul_pow]
      congr 1
      field_simp
    have h9 : 1 ≤ ((s + 1) / n) ^ c := one_le_pow₀ (by
      rw [le_div_iff₀ hn']
      linarith)
    rw [hs1]
    calc ∫ ω, V (n + (k + 1)) (samplePrefix (n + (k + 1)) ω) ∂ν
        ≤ (1 + c * γ) * U + γ ^ 2 := h1
      _ ≤ ((s + 1) / s) ^ c * ((s / n) ^ c * (U₀ + (1 / n - 1 / s))) +
          ((s + 1) / n) ^ c * (1 / s - 1 / (s + 1)) :=
        add_le_add (mul_le_mul h3 ih hUk (by positivity))
          (h7.trans (le_mul_of_one_le_left ((sq_nonneg γ).trans h7) h9))
      _ = ((s + 1) / n) ^ c * (U₀ + (1 / n - 1 / (s + 1))) := by
        rw [h8]
        ring

 
theorem window_moment_le_pow (h : DrawsFrom ν κ n) (hn : 0 < n) (ha : 0 ≤ a)
    (hV0 : ∀ m z, 0 ≤ V m z)
    (hstep : ∀ m z, ∫ y, V (m + 1) (Fin.snoc (α := fun _ => E) z y) ∂(κ m z) ≤
      (1 + c * (a + m + 1)⁻¹) * V m z + (a + m + 1)⁻¹ ^ 2) {i N : ℕ} (hi : n ≤ i) (hN : i ≤ N) :
    ∫ ω, V i (samplePrefix i ω) ∂ν ≤ ((N : ℝ) / n) ^ c *
      (∫ ω, V n (samplePrefix n ω) ∂ν + 1 / n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ ∫ ω, V n (samplePrefix n ω) ∂ν := integral_nonneg fun ω => hV0 _ _
  have h1 : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by
    push_cast
    positivity
  have h2 : (1 : ℝ) / ((n + k : ℕ) : ℝ) ≤ 1 / n := by
    refine one_div_le_one_div_of_le hn' ?_
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h3 : 0 < (1 : ℝ) / ((n + k : ℕ) : ℝ) := by positivity
  refine (window_moment_pow_le h hn ha hV0 hstep k).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ c) (by linarith) (by linarith)
      (by positivity))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hN) hn'.le

 
theorem window_sum_moment_le (h : DrawsFrom ν κ n) (hn : 0 < n) (ha : 0 ≤ a)
    (hV0 : ∀ m z, 0 ≤ V m z)
    (hstep : ∀ m z, ∫ y, V (m + 1) (Fin.snoc (α := fun _ => E) z y) ∂(κ m z) ≤
      (1 + c * (a + m + 1)⁻¹) * V m z + (a + m + 1)⁻¹ ^ 2) {N : ℕ} (hN : n ≤ N) :
    ∫ ω, ∑ i ∈ Ico n N, V i (samplePrefix i ω) ∂ν ≤ ((N : ℝ) - n) / n * ((N : ℝ) / n) ^ c *
      (n * ∫ ω, V n (samplePrefix n ω) ∂ν + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [integral_finsetSum _ fun i _ => integrable_samplePrefix (V i)]
  refine (sum_le_card_nsmul _ _ _ fun i hi => window_moment_le_pow h hn ha hV0 hstep
    (mem_Ico.mp hi).1 (mem_Ico.mp hi).2.le).trans (le_of_eq ?_)
  rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hN]
  field_simp

end Recursion

section WindowSum

variable {E : Type*}

 
def windowSum (V : ∀ m, (Fin m → E) → ℝ) (n k : ℕ) (z : Fin (n + k) → E) : ℝ :=
  ∑ j : Fin k, V (n + j) fun i => z (Fin.castLE (Nat.add_le_add_left j.2.le n) i)

theorem windowSum_samplePrefix (V : ∀ m, (Fin m → E) → ℝ) (n k : ℕ) (ω : ℕ → E) :
    windowSum V n k (samplePrefix (n + k) ω) = ∑ i ∈ Ico n (n + k), V i (samplePrefix i ω) := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    ← Fin.sum_univ_eq_sum_range fun j => V (n + j) (samplePrefix (n + j) ω)]
  rfl

end WindowSum

section FiniteState

variable {E : Type u} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E] {a : ℝ}
  (R : HarmonicRule E a) (P : Measure E) [IsProbabilityMeasure P] {m : ℕ}

omit [IsProbabilityMeasure P] in
theorem one_step_continuation (ha : 0 ≤ a) (i : ℕ) (z : Fin i → E) :
    ∫ y, stateError R P (i + 1) (Fin.snoc (α := fun _ => E) z y) ∂(R.opinion i z) ≤
      (1 + (1 + 2 * Fintype.card E : ℕ) * (a + i + 1)⁻¹) * stateError R P i z +
        (a + i + 1)⁻¹ ^ 2 := by
  push_cast
  exact stateError_step_opinion' R P ha i z

theorem one_step_external (ha : 0 ≤ a) (i : ℕ) (z : Fin i → E) :
    ∫ y, stateError R P (i + 1) (Fin.snoc (α := fun _ => E) z y)
        ∂(Kernel.const (Fin i → E) P z) ≤
      (1 + (1 + 2 * Fintype.card E : ℕ) * (a + i + 1)⁻¹) * stateError R P i z +
        (a + i + 1)⁻¹ ^ 2 := by
  push_cast
  exact stateError_step_external R P ha i z

omit [Fintype E] [IsProbabilityMeasure P] in
theorem integral_startedLaw_self [Countable E] (x : Fin m → E) (μ : Measure (ℕ → E))
    [IsProbabilityMeasure μ] (g : (Fin m → E) → ℝ) :
    ∫ ω, g (samplePrefix m ω) ∂(startedLaw x μ) = g x := by
  have h := integral_startedLaw x μ (g := fun ω => g (samplePrefix m ω))
    ((measurable_of_countable g).comp (measurable_samplePrefix m)).stronglyMeasurable
  rw [h]
  simp only [samplePrefix_joinedPath_self, integral_const, probReal_univ, one_smul]

omit [IsProbabilityMeasure P] in


theorem continuation_moment_le [Nonempty E] (ha : 0 ≤ a) (hm : 0 < m) (x : Fin m → E) {i N : ℕ}
    (hi : m ≤ i) (hN : i ≤ N) :
    ∫ ω, stateError R P i (samplePrefix i ω) ∂(startedLaw x (continuation (R.future m) x)) ≤
      ((N : ℝ) / m) ^ (1 + 2 * Fintype.card E) * (stateError R P m x + 1 / m) := by
  have h := window_moment_le_pow (drawsFrom_started_continuation x R) hm ha (stateError_nonneg R P)
    (one_step_continuation R P ha) hi hN
  rwa [integral_startedLaw_self] at h

omit [IsProbabilityMeasure P] in


theorem continuation_sum_le [Nonempty E] (ha : 0 ≤ a) (hm : 0 < m) (x : Fin m → E) {N : ℕ}
    (hN : m ≤ N) :
    ∫ ω, ∑ i ∈ Ico m N, stateError R P i (samplePrefix i ω)
        ∂(startedLaw x (continuation (R.future m) x)) ≤
      ((N : ℝ) - m) / m * ((N : ℝ) / m) ^ (1 + 2 * Fintype.card E) *
        (m * stateError R P m x + 1) := by
  have h := window_sum_moment_le (drawsFrom_started_continuation x R) hm ha (stateError_nonneg R P)
    (one_step_continuation R P ha) hN
  rwa [integral_startedLaw_self] at h



theorem external_moment_le (ha : 0 ≤ a) (hm : 0 < m) (x : Fin m → E) {i N : ℕ} (hi : m ≤ i)
    (hN : i ≤ N) :
    ∫ ω, stateError R P i (samplePrefix i ω)
        ∂(startedLaw x (Measure.infinitePi fun _ : ℕ => P)) ≤
      ((N : ℝ) / m) ^ (1 + 2 * Fintype.card E) * (stateError R P m x + 1 / m) := by
  have h := window_moment_le_pow (drawsFrom_started_external x P) hm ha (stateError_nonneg R P)
    (one_step_external R P ha) hi hN
  rwa [integral_startedLaw_self] at h



theorem external_sum_le (ha : 0 ≤ a) (hm : 0 < m) (x : Fin m → E) {N : ℕ} (hN : m ≤ N) :
    ∫ ω, ∑ i ∈ Ico m N, stateError R P i (samplePrefix i ω)
        ∂(startedLaw x (Measure.infinitePi fun _ : ℕ => P)) ≤
      ((N : ℝ) - m) / m * ((N : ℝ) / m) ^ (1 + 2 * Fintype.card E) *
        (m * stateError R P m x + 1) := by
  have h := window_sum_moment_le (drawsFrom_started_external x P) hm ha (stateError_nonneg R P)
    (one_step_external R P ha) hN
  rwa [integral_startedLaw_self] at h

 
theorem condExp_sum_le (ha : 0 ≤ a) (hm : 0 < m) {N : ℕ} (hN : m ≤ N) :
    (Measure.infinitePi fun _ : ℕ => P)[fun ω => ∑ i ∈ Ico m N,
        stateError R P i (samplePrefix i ω) | prefixFiltration E m]
      ≤ᵐ[Measure.infinitePi fun _ : ℕ => P] fun ω =>
        ((N : ℝ) - m) / m * ((N : ℝ) / m) ^ (1 + 2 * Fintype.card E) *
          (m * stateError R P m (samplePrefix m ω) + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨C, hC⟩ := exists_abs_bound (windowSum (stateError R P) m k)
  have h1 := condExp_external P k
    (measurable_of_countable (windowSum (stateError R P) m k)).stronglyMeasurable hC
  simp only [windowSum_samplePrefix] at h1
  refine h1.trans_le (ae_of_all _ fun ω => ?_)
  have h2 := external_sum_le R P ha hm (samplePrefix m ω) hN
  have h3 := integral_startedLaw_prefix (samplePrefix m ω) (Measure.infinitePi fun _ : ℕ => P)
    (m + k) (windowSum (stateError R P) m k)
  simp only [windowSum_samplePrefix] at h3
  rw [h3] at h2
  exact h2



theorem condExp_sum_le_of_ratio (ha : 0 ≤ a) {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) {δ : ℝ}
    (h : (n : ℝ) / k ≤ 2 / δ) :
    (Measure.infinitePi fun _ : ℕ => P)[fun ω => ∑ i ∈ Ico k n,
        stateError R P i (samplePrefix i ω) | prefixFiltration E k]
      ≤ᵐ[Measure.infinitePi fun _ : ℕ => P] fun ω =>
        (2 / δ) ^ (2 + 2 * Fintype.card E) * (k * stateError R P k (samplePrefix k ω) + 1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine (condExp_sum_le R P ha hk hkn).trans (ae_of_all _ fun ω => ?_)
  have h0 : 0 ≤ (k : ℝ) * stateError R P k (samplePrefix k ω) + 1 :=
    add_nonneg (mul_nonneg hk'.le (stateError_nonneg R P k _)) zero_le_one
  refine mul_le_mul_of_nonneg_right ?_ h0
  have h1 : (0 : ℝ) ≤ (n : ℝ) / k := by positivity
  have h2 : ((n : ℝ) - k) / k ≤ 2 / δ :=
    (div_le_div_of_nonneg_right (by linarith) hk'.le).trans h
  calc ((n : ℝ) - k) / k * ((n : ℝ) / k) ^ (1 + 2 * Fintype.card E)
      ≤ 2 / δ * (2 / δ) ^ (1 + 2 * Fintype.card E) :=
        mul_le_mul h2 (pow_le_pow_left₀ h1 h _) (by positivity) (h1.trans h)
    _ = (2 / δ) ^ (2 + 2 * Fintype.card E) := by
        rw [← pow_succ']
        congr 1
        omega

end FiniteState

section LowerBound

variable {E : Type u} [MeasurableSpace E] [Fintype E] {a : ℝ} (R : HarmonicRule E a)
  (P : Measure E) {p₀ κ L : ℝ} {n i : ℕ} {ω : ℕ → E}



theorem coordinate_bounds (ha : 0 < a) (hκ : 1 < κ) (hp₀ : 0 < p₀) (hP : ∀ y, p₀ ≤ massVec P y)
    (hn : max 1 (4 * L / p₀ ^ 2) ≤ (n : ℝ)) (hω : n * stateError R P n (samplePrefix n ω) ≤ L)
    (hi : n ≤ i) (hiκ : (i : ℝ) ≤ κ * n) (y : E) :
    p₀ / 2 ≤ R.stateVec n (samplePrefix n ω) y ∧
      (a + n) / (a + i) * R.stateVec n (samplePrefix n ω) y ≤
        R.stateVec i (samplePrefix i ω) y ∧
          p₀ / (2 * κ) < R.stateVec i (samplePrefix i ω) y := by
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hn
  have hn' : (0 : ℝ) < n := by linarith
  have h1 : stateError R P n (samplePrefix n ω) ≤ (p₀ / 2) ^ 2 := by
    have h2 := (le_max_right _ _).trans hn
    rw [div_le_iff₀ (by positivity)] at h2
    refine le_of_mul_le_mul_left ?_ hn'
    nlinarith
  have h2 : ‖R.stateVec n (samplePrefix n ω) - massVec P‖ ≤ p₀ / 2 :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  have h3 := (PiLp.norm_apply_le (R.stateVec n (samplePrefix n ω) - massVec P) y).trans h2
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le] at h3
  have h4 : p₀ / 2 ≤ R.stateVec n (samplePrefix n ω) y := by linarith [h3.1, hP y]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  have h5 := stateVec_mul_le R ha.le n j ω y
  have hai : (0 : ℝ) < a + (n + j : ℕ) := by positivity
  have h6 : (a + n) / (a + (n + j : ℕ)) * R.stateVec n (samplePrefix n ω) y ≤
      R.stateVec (n + j) (samplePrefix (n + j) ω) y := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hai, mul_comm (R.stateVec (n + j) _ y)]
    exact h5
  refine ⟨h4, h6, lt_of_lt_of_le ?_ h6⟩
  have h7 : 1 / κ < (a + n) / (a + (n + j : ℕ)) := by
    rw [div_lt_div_iff₀ (by linarith) hai]
    nlinarith
  calc p₀ / (2 * κ) = 1 / κ * (p₀ / 2) := by
        field_simp
    _ < (a + n) / (a + (n + j : ℕ)) * (p₀ / 2) :=
        mul_lt_mul_of_pos_right h7 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)



theorem chiSquare_bounds {ρ : ℝ} (hρ : 0 < ρ) (hP : ∀ y, ρ ≤ massVec P y) (z : Fin i → E)
    (hq : ∀ y, ρ ≤ R.stateVec i z y) :
    chiSquare (R.opinion i z) P ≤ stateError R P i z / ρ ∧
      chiSquare P (R.opinion i z) ≤ stateError R P i z / ρ := by
  refine ⟨chiSquare_le hρ hP, (chiSquare_le hρ hq).trans (le_of_eq ?_)⟩
  rw [norm_sub_rev]
  rfl

end LowerBound

end CovarianceLoss.PrintedSteps
