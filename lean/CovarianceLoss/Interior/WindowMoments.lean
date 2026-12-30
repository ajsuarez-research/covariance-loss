import Mathlib.Algebra.Order.Chebyshev
import CovarianceLoss.Interior.WindowTransfer
import CovarianceLoss.SpectralCollapse.FiniteState












namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology RealInnerProductSpace

universe u

section Recursion

variable {E : Type*} [MeasurableSpace E] {ν : Measure (ℕ → E)} [IsProbabilityMeasure ν]
  {κ : ∀ m, Kernel (Fin m → E) E} [∀ m, IsMarkovKernel (κ m)] {n : ℕ}

omit [MeasurableSpace E] in
theorem abs_indicator_one_le {X : Type*} (G : Set X) (z : X) :
    |G.indicator (fun _ => (1 : ℝ)) z| ≤ 1 := by
  by_cases hz : z ∈ G <;> simp [hz]

 
theorem DrawsFrom.integral_mul_succ (h : DrawsFrom ν κ n) {u : (Fin n → E) → ℝ}
    (hu : Measurable u) {D : ℝ} (hD : ∀ z, |u z| ≤ D) (k : ℕ) {g : (Fin (n + k + 1) → E) → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    ∫ ω, u (samplePrefix n ω) * g (samplePrefix (n + k + 1) ω) ∂ν =
      ∫ ω, u (samplePrefix n ω) * ∫ y, g (Fin.snoc (α := fun _ => E) (samplePrefix (n + k) ω) y)
        ∂(κ (n + k) (samplePrefix (n + k) ω)) ∂ν := by
  have hr : Measurable fun z : Fin (n + k + 1) → E =>
      fun i : Fin n => z (Fin.castLE (by omega) i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have h1 := h.integral_succ (Nat.le_add_right n k)
    (g := fun z : Fin (n + k + 1) → E => u (fun i => z (Fin.castLE (by omega) i)) * g z)
    ((hu.comp hr).mul hg).stronglyMeasurable (C := D * C) fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hD _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hD fun i =>
        z (Fin.castLE (by omega) i)))
  refine h1.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  congr 2
  funext i
  have h2 : (Fin.castLE (by omega) i : Fin (n + k + 1)) =
      Fin.castSucc (Fin.castLE (Nat.le_add_right n k) i) := rfl
  rw [h2, Fin.snoc_castSucc]
  rfl

variable {V : ∀ m, (Fin m → E) → ℝ} {c C a : ℝ}



theorem window_moment_le (h : DrawsFrom ν κ n) (hn : 0 < n) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hVm : ∀ m, Measurable (V m)) (hV0 : ∀ m z, 0 ≤ V m z) (hVC : ∀ m z, V m z ≤ C)
    (hstep : ∀ m z, ∫ y, V (m + 1) (Fin.snoc (α := fun _ => E) z y) ∂(κ m z) ≤
      (1 + c * (a + m + 1)⁻¹) * V m z + (a + m + 1)⁻¹ ^ 2)
    {G : Set (Fin n → E)} (hG : MeasurableSet G) {L : ℝ} (hL : ∀ z ∈ G, n * V n z ≤ L)
    (hL0 : 0 ≤ L) (k : ℕ) :
    ∫ ω, G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) * V (n + k) (samplePrefix (n + k) ω) ∂ν ≤
      Real.exp (c * k / n) * (L / n + k / n ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : Measurable (G.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hG
  have hu1 (z : Fin n → E) : |G.indicator (fun _ => (1 : ℝ)) z| ≤ 1 := abs_indicator_one_le G z
  have hu0 (z : Fin n → E) : 0 ≤ G.indicator (fun _ => (1 : ℝ)) z :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) z
  have hVb (m : ℕ) (z : Fin m → E) : |V m z| ≤ C := by
    rw [abs_of_nonneg (hV0 m z)]
    exact hVC m z
  have hi (k : ℕ) : Integrable (fun ω => G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) *
      V (n + k) (samplePrefix (n + k) ω)) ν :=
    Integrable.of_bound ((hu.comp (measurable_samplePrefix n)).mul
      ((hVm _).comp (measurable_samplePrefix _))).aestronglyMeasurable (1 * C)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hu1 _) (hVb _ _) (abs_nonneg _) zero_le_one)
  induction k with
  | zero =>
    have h1 : ∫ ω, G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) *
        V n (samplePrefix n ω) ∂ν ≤ ∫ _ω, L / n ∂ν := by
      refine integral_mono (hi 0) (integrable_const _) fun ω => ?_
      by_cases hω : samplePrefix n ω ∈ G
      · simp only [Set.indicator_of_mem hω, one_mul]
        rw [le_div_iff₀ hn', mul_comm]
        exact hL _ hω
      · simp only [Set.indicator_of_notMem hω, zero_mul]
        positivity
    simpa using h1
  | succ k ih =>
    have h1 := h.integral_mul_succ hu hu1 k (hVm (n + k + 1)) (hVb _)
    set γ := (a + (n + k : ℕ) + 1)⁻¹ with hγ
    have hγ0 : 0 ≤ γ := by positivity
    have hγ1 : γ ≤ 1 / n := by
      rw [hγ, one_div]
      refine inv_anti₀ hn' ?_
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : ∫ ω, G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) *
        V (n + k + 1) (samplePrefix (n + k + 1) ω) ∂ν ≤
        ∫ ω, ((1 + c * γ) * (G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) *
          V (n + k) (samplePrefix (n + k) ω)) + γ ^ 2) ∂ν := by
      rw [h1]
      refine integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg (hu0 _)
        (integral_nonneg fun y => hV0 _ _)) (((hi k).const_mul _).add (integrable_const _))
        (ae_of_all _ fun ω => ?_)
      have h3 := mul_le_mul_of_nonneg_left (hstep (n + k) (samplePrefix (n + k) ω))
        (hu0 (samplePrefix n ω))
      have h4 : G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) * γ ^ 2 ≤ 1 * γ ^ 2 :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hu1 _)) (sq_nonneg _)
      simp only [← hγ] at h3
      simp only
      nlinarith
    rw [integral_add ((hi k).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at h2
    set U := ∫ ω, G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) *
      V (n + k) (samplePrefix (n + k) ω) ∂ν with hU
    have hU0 : 0 ≤ U := integral_nonneg fun ω => mul_nonneg (hu0 _) (hV0 _ _)
    have h5 : (1 + c * γ) * U ≤ Real.exp (c / n) * U := by
      refine mul_le_mul_of_nonneg_right ?_ hU0
      have h6 : c * γ ≤ c / n := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hγ1 hc
      linarith [Real.add_one_le_exp (c / n)]
    have h7 : γ ^ 2 ≤ 1 / n ^ 2 := by
      have h8 := pow_le_pow_left₀ hγ0 hγ1 2
      rwa [div_pow, one_pow] at h8
    have h9 : Real.exp (c * (k + 1 : ℕ) / n) = Real.exp (c / n) * Real.exp (c * k / n) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have h10 : (1 : ℝ) ≤ Real.exp (c * (k + 1 : ℕ) / n) := Real.one_le_exp (by positivity)
    have h11 : (0 : ℝ) ≤ 1 / n ^ 2 := by positivity
    calc _ ≤ Real.exp (c / n) * U + 1 / n ^ 2 := h2.trans (add_le_add h5 h7)
      _ ≤ Real.exp (c / n) * (Real.exp (c * k / n) * (L / n + k / n ^ 2)) +
          Real.exp (c * (k + 1 : ℕ) / n) * (1 / n ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
          (le_mul_of_one_le_left h11 h10)
      _ = Real.exp (c * (k + 1 : ℕ) / n) * (L / n + (k + 1 : ℕ) / n ^ 2) := by
        rw [h9]
        push_cast
        ring



noncomputable def windowConst (c τ L : ℝ) : ℝ := τ * (Real.exp (c * τ) * (L + τ))

 
theorem window_sum_tail (h : DrawsFrom ν κ n) (hn : 0 < n) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hVm : ∀ m, Measurable (V m)) (hV0 : ∀ m z, 0 ≤ V m z) (hVC : ∀ m z, V m z ≤ C)
    (hstep : ∀ m z, ∫ y, V (m + 1) (Fin.snoc (α := fun _ => E) z y) ∂(κ m z) ≤
      (1 + c * (a + m + 1)⁻¹) * V m z + (a + m + 1)⁻¹ ^ 2)
    {L : ℝ} (hL0 : 0 ≤ L) {τ : ℝ} {K : ℕ} (hK : (K : ℝ) ≤ τ * n) {A : ℝ} (hA : 0 < A) :
    ν.real {ω | A ≤ ∑ j ∈ range K, V (n + j) (samplePrefix (n + j) ω)} ≤
      ν.real {ω | L < n * V n (samplePrefix n ω)} + windowConst c τ L / A := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ : 0 ≤ τ := by
    by_contra hcon
    have h1 := mul_neg_of_neg_of_pos (not_le.mp hcon) hn'
    linarith [Nat.cast_nonneg (α := ℝ) K]
  set G : Set (Fin n → E) := {z | n * V n z ≤ L} with hGdef
  have hG : MeasurableSet G := measurableSet_le ((hVm n).const_mul _) measurable_const
  have hu : Measurable (G.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hG
  have hu0 (z : Fin n → E) : 0 ≤ G.indicator (fun _ => (1 : ℝ)) z :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) z
  have hVb (m : ℕ) (z : Fin m → E) : |V m z| ≤ C := by
    rw [abs_of_nonneg (hV0 m z)]
    exact hVC m z
  have hi (j : ℕ) : Integrable (fun ω => G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) *
      V (n + j) (samplePrefix (n + j) ω)) ν :=
    Integrable.of_bound ((hu.comp (measurable_samplePrefix n)).mul
      ((hVm _).comp (measurable_samplePrefix _))).aestronglyMeasurable (1 * C)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_indicator_one_le G _) (hVb _ _) (abs_nonneg _) zero_le_one)
  set S : (ℕ → E) → ℝ := fun ω => ∑ j ∈ range K,
    G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) * V (n + j) (samplePrefix (n + j) ω) with hS
  have hS0 (ω : ℕ → E) : 0 ≤ S ω := sum_nonneg fun j _ => mul_nonneg (hu0 _) (hV0 _ _)
  have hSi : Integrable S ν := integrable_finsetSum _ fun j _ => hi j
  have h1 : ∫ ω, S ω ∂ν ≤ windowConst c τ L := by
    rw [hS, integral_finsetSum _ fun j _ => hi j]
    have h2 (j : ℕ) (hj : j ∈ range K) :
        ∫ ω, G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) *
          V (n + j) (samplePrefix (n + j) ω) ∂ν ≤ Real.exp (c * τ) * ((L + τ) / n) := by
      refine (window_moment_le h hn ha hc hVm hV0 hVC hstep hG (L := L)
        (fun z hz => hz) hL0 j).trans ?_
      have h3 : (j : ℝ) ≤ τ * n :=
        (Nat.cast_le.mpr (mem_range.mp hj).le).trans hK
      have h4 : c * j / n ≤ c * τ := by
        rw [div_le_iff₀ hn', mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 hc
      have h5 : (j : ℝ) / n ^ 2 ≤ τ / n := by
        rw [div_le_div_iff₀ (by positivity) hn']
        calc (j : ℝ) * n ≤ τ * n * n := mul_le_mul_of_nonneg_right h3 hn'.le
          _ = τ * n ^ 2 := by ring
      rw [add_div]
      exact mul_le_mul (Real.exp_le_exp.mpr h4) (add_le_add le_rfl h5) (by positivity)
        (Real.exp_pos _).le
    refine (sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [card_range, nsmul_eq_mul, windowConst]
    have h6 : 0 ≤ Real.exp (c * τ) * ((L + τ) / n) := by positivity
    calc (K : ℝ) * (Real.exp (c * τ) * ((L + τ) / n))
        ≤ τ * n * (Real.exp (c * τ) * ((L + τ) / n)) := mul_le_mul_of_nonneg_right hK h6
      _ = τ * (Real.exp (c * τ) * (L + τ)) := by field_simp
  have h2 : ν.real {ω | A ≤ S ω} ≤ windowConst c τ L / A := by
    rw [le_div_iff₀ hA, mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hS0) hSi A).trans h1
  refine (measureReal_mono (s₂ := {ω | L < n * V n (samplePrefix n ω)} ∪ {ω | A ≤ S ω})
    (fun ω hω => ?_)).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl h2))
  by_cases h3 : samplePrefix n ω ∈ G
  · right
    simpa only [hS, Set.mem_ofPred_eq, Set.indicator_of_mem h3, one_mul] using hω
  · left
    rw [Set.mem_ofPred_eq]
    by_contra h4
    exact h3 (not_lt.mp h4)

end Recursion

section FiniteState

variable {E : Type u} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]

 
theorem integral_sq_norm_add_smul_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (r : Measure E) [IsProbabilityMeasure r] (u : H) (g : ℝ) {k : E → H}
    (hk : ∀ y, ‖k y‖ ≤ 1) :
    ∫ y, ‖u + g • k y‖ ^ 2 ∂r ≤ ‖u + g • ∫ y, k y ∂r‖ ^ 2 + g ^ 2 := by
  have hi : Integrable k r := Integrable.of_finite
  have h1 : ∫ y, ‖u + g • k y‖ ^ 2 ∂r =
      ‖u‖ ^ 2 + 2 * (g * ⟪u, ∫ y, k y ∂r⟫) + g ^ 2 * ∫ y, ‖k y‖ ^ 2 ∂r := by
    have h2 (y : E) : ‖u + g • k y‖ ^ 2 =
        ‖u‖ ^ 2 + 2 * (g * ⟪u, k y⟫) + g ^ 2 * ‖k y‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [h2]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_inner hi u]
  have h3 : ∫ y, ‖k y‖ ^ 2 ∂r ≤ 1 := by
    have h := integral_mono (μ := r) (f := fun y => ‖k y‖ ^ 2) (g := fun _ => (1 : ℝ))
      Integrable.of_finite Integrable.of_finite fun y => pow_le_one₀ (norm_nonneg _) (hk y)
    simpa using h
  rw [h1, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg g, mul_le_mul_of_nonneg_left h3 (sq_nonneg g),
    mul_nonneg (sq_nonneg g) (sq_nonneg ‖∫ y, k y ∂r‖)]

variable {a : ℝ} (R : HarmonicRule E a) (P : Measure E) [IsProbabilityMeasure P]

 
noncomputable def stateError (m : ℕ) (z : Fin m → E) : ℝ :=
  ‖R.stateVec m z - massVec P‖ ^ 2

omit [MeasurableSingletonClass E] [IsProbabilityMeasure P] in
theorem stateError_nonneg (m : ℕ) (z : Fin m → E) : 0 ≤ stateError R P m z :=
  sq_nonneg _

theorem stateError_le (m : ℕ) (z : Fin m → E) : stateError R P m z ≤ 4 := by
  have h2 : ‖R.stateVec m z‖ ≤ 1 := norm_massVec_le_one (R.opinion m z)
  have h1 : ‖R.stateVec m z - massVec P‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [norm_massVec_le_one P])
  calc stateError R P m z ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = 4 := by norm_num

theorem integral_kernelRow_opinion (m : ℕ) (z : Fin m → E) :
    ∫ y, R.kernelRow m z y ∂(R.opinion m z) = R.stateVec m z := by
  rw [integral_eq_sum_massVec]
  ext j
  rw [← R.sum_stateVec_mul_kernelMatrix m z j, WithLp.ofLp_sum, Finset.sum_apply]
  rfl

omit [MeasurableSingletonClass E] [IsProbabilityMeasure P] in
theorem stateError_succ (ha : 0 ≤ a) (m : ℕ) (z : Fin m → E) (y : E) :
    stateError R P (m + 1) (Fin.snoc (α := fun _ => E) z y) =
      ‖(R.stateVec m z - massVec P - (a + m + 1)⁻¹ • R.stateVec m z) +
        (a + m + 1)⁻¹ • R.kernelRow m z y‖ ^ 2 := by
  rw [stateError, R.stateVec_snoc ha, smul_sub]
  congr 2
  abel

omit [IsProbabilityMeasure P] in


theorem stateError_step_opinion (ha : 0 ≤ a) (m : ℕ) (z : Fin m → E) :
    ∫ y, stateError R P (m + 1) (Fin.snoc (α := fun _ => E) z y) ∂(R.opinion m z) ≤
      stateError R P m z + (a + m + 1)⁻¹ ^ 2 := by
  simp only [stateError_succ R P ha]
  refine (integral_sq_norm_add_smul_le _ _ _ fun y => R.norm_kernelRow_le_one m z y).trans ?_
  rw [integral_kernelRow_opinion, sub_add_cancel, stateError]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
 
theorem sq_sum_abs_le (x : EuclideanSpace ℝ E) :
    (∑ j, |x j|) ^ 2 ≤ Fintype.card E * ‖x‖ ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset E)) (f := fun j => |x j|)
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [card_univ, Real.norm_eq_abs] using h



theorem stateError_step_external (ha : 0 ≤ a) (m : ℕ) (z : Fin m → E) :
    ∫ y, stateError R P (m + 1) (Fin.snoc (α := fun _ => E) z y) ∂P ≤
      (1 + (1 + 2 * Fintype.card E) * (a + m + 1)⁻¹) * stateError R P m z +
        (a + m + 1)⁻¹ ^ 2 := by
  have hpos : (1 : ℝ) ≤ a + m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  set g := (a + m + 1)⁻¹ with hg
  have hg0 : 0 ≤ g := by positivity
  have hg1 : g ≤ 1 := inv_le_one_of_one_le₀ hpos
  simp only [stateError_succ R P ha, ← hg]
  refine (integral_sq_norm_add_smul_le _ _ _ fun y => R.norm_kernelRow_le_one m z y).trans ?_
  refine add_le_add ?_ le_rfl
  set θ := R.stateVec m z - massVec P with hθ
  have h1 : θ - g • R.stateVec m z + g • ∫ y, R.kernelRow m z y ∂P =
      θ - g • ∑ y, θ y • R.kernelRow m z y := by
    have h2 : R.stateVec m z = ∑ y, R.stateVec m z y • R.kernelRow m z y := by
      conv_lhs => rw [← integral_kernelRow_opinion]
      exact integral_eq_sum_massVec _ _
    rw [integral_eq_sum_massVec P]
    have h3 : ∑ y, θ y • R.kernelRow m z y =
        R.stateVec m z - ∑ y, massVec P y • R.kernelRow m z y := by
      conv_rhs => rw [h2]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← sub_smul]
      rfl
    rw [h3, smul_sub]
    abel
  rw [h1]
  have h4 : ‖∑ y, θ y • R.kernelRow m z y‖ ≤ ∑ y, |θ y| := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (R.norm_kernelRow_le_one m z y)
  have h5 := sq_sum_abs_le θ
  set s := ∑ y, |θ y| with hs
  have hs0 : 0 ≤ s := sum_nonneg fun y _ => abs_nonneg _
  have h6 : ‖θ - g • ∑ y, θ y • R.kernelRow m z y‖ ≤ ‖θ‖ + g * s := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg hg0]
    exact mul_le_mul_of_nonneg_left h4 hg0
  refine (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans ?_
  have h7 : stateError R P m z = ‖θ‖ ^ 2 := rfl
  rw [h7]
  have h8 : 0 ≤ ‖θ‖ := norm_nonneg θ
  have h9 : g * s ^ 2 ≤ g * (Fintype.card E * ‖θ‖ ^ 2) := mul_le_mul_of_nonneg_left h5 hg0
  have h10 : g ^ 2 * s ^ 2 ≤ g * s ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
    nlinarith
  nlinarith [mul_nonneg hg0 (sq_nonneg (‖θ‖ - s))]

end FiniteState

end CovarianceLoss.Interior
