import CovarianceLoss.Interior.InProbability
import CovarianceLoss.Interior.WindowMoments












namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

section ChiSquare

variable {E : Type*} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]

 
theorem sq_integral_le_chiSq (q r : Measure E) [IsProbabilityMeasure q] [IsProbabilityMeasure r]
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ y, ρ ≤ massVec r y) (G : E → ℝ) :
    (∫ y, G y ∂q) ^ 2 ≤
      (1 + ‖massVec q - massVec r‖ ^ 2 / ρ) * ∫ y, G y ^ 2 ∂r := by
  have hr0 (y : E) : 0 < massVec r y := hρ.trans_le (hr y)
  have h1 := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun y => massVec q y * G y)
    (f := fun y => massVec q y ^ 2 / massVec r y) (g := fun y => massVec r y * G y ^ 2)
    (fun y _ => div_nonneg (sq_nonneg _) (hr0 y).le)
    (fun y _ => mul_nonneg (hr0 y).le (sq_nonneg _)) fun y _ => le_of_eq (by
      have := (hr0 y).ne'
      field_simp)
  rw [integral_eq_sum_massVec q, integral_eq_sum_massVec r]
  simp only [smul_eq_mul]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun y _ => mul_nonneg (hr0 y).le (sq_nonneg _)))
  have h2 (y : E) : massVec q y ^ 2 / massVec r y ≤ massVec r y +
      2 * (massVec q y - massVec r y) + (massVec q y - massVec r y) ^ 2 / ρ := by
    have h3 : massVec q y ^ 2 / massVec r y = massVec r y +
        2 * (massVec q y - massVec r y) + (massVec q y - massVec r y) ^ 2 / massVec r y := by
      have := (hr0 y).ne'
      field_simp
      ring
    rw [h3]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) hρ (hr y))
  refine (sum_le_sum fun y _ => h2 y).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_massVec, sum_massVec,
    ← sum_div, EuclideanSpace.norm_sq_eq]
  simp

 
theorem sq_exp_mul_integral_le (q r : Measure E) [IsProbabilityMeasure q]
    [IsProbabilityMeasure r] {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ y, ρ ≤ massVec r y) (G : E → ℝ) :
    (Real.exp (-(‖massVec q - massVec r‖ ^ 2 / (2 * ρ))) * ∫ y, G y ∂q) ^ 2 ≤
      ∫ y, G y ^ 2 ∂r := by
  have h1 := sq_integral_le_chiSq q r hρ hr G
  set x := ‖massVec q - massVec r‖ ^ 2 / ρ with hx
  have hx0 : 0 ≤ x := by positivity
  have h0 : 0 ≤ ∫ y, G y ^ 2 ∂r := integral_nonneg fun y => sq_nonneg _
  have h2 : Real.exp (-(‖massVec q - massVec r‖ ^ 2 / (2 * ρ))) ^ 2 = Real.exp (-x) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    rw [hx]
    field_simp
    push_cast
    ring
  have h3 : Real.exp (-x) * (1 + x) ≤ 1 := by
    have h4 := Real.add_one_le_exp x
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [mul_pow, h2]
  calc Real.exp (-x) * (∫ y, G y ∂q) ^ 2 ≤ Real.exp (-x) * ((1 + x) * ∫ y, G y ^ 2 ∂r) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (-x) * (1 + x) * ∫ y, G y ^ 2 ∂r := by ring
    _ ≤ 1 * ∫ y, G y ^ 2 ∂r := mul_le_mul_of_nonneg_right h3 h0
    _ = _ := one_mul _

end ChiSquare

section LowerBound

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)

 
theorem stateVec_mul_le (ha : 0 ≤ a) (n k : ℕ) (ω : ℕ → E) (y : E) :
    (a + n) * R.stateVec n (samplePrefix n ω) y ≤
      (a + (n + k : ℕ)) * R.stateVec (n + k) (samplePrefix (n + k) ω) y := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    refine ih.trans ?_
    have h1 : (0 : ℝ) < a + (n + k : ℕ) + 1 := by positivity
    have h2 : R.stateVec (n + (k + 1)) (samplePrefix (n + (k + 1)) ω) =
        R.stateVec (n + k) (samplePrefix (n + k) ω) + (a + (n + k : ℕ) + 1)⁻¹ •
          (R.kernelRow (n + k) (samplePrefix (n + k) ω) (ω (n + k)) -
            R.stateVec (n + k) (samplePrefix (n + k) ω)) := by
      rw [← R.stateVec_snoc ha, ← samplePrefix_succ]
      rfl
    have h3 : 0 ≤ R.kernelRow (n + k) (samplePrefix (n + k) ω) (ω (n + k)) y :=
      massVec_nonneg _ _
    rw [h2]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have h4 : (a + (n + (k + 1) : ℕ) : ℝ) = a + (n + k : ℕ) + 1 := by push_cast; ring
    rw [h4]
    have h5 : (a + (n + k : ℕ) + 1) * (R.stateVec (n + k) (samplePrefix (n + k) ω) y +
        (a + (n + k : ℕ) + 1)⁻¹ * (R.kernelRow (n + k) (samplePrefix (n + k) ω) (ω (n + k)) y -
          R.stateVec (n + k) (samplePrefix (n + k) ω) y)) =
        (a + (n + k : ℕ)) * R.stateVec (n + k) (samplePrefix (n + k) ω) y +
          R.kernelRow (n + k) (samplePrefix (n + k) ω) (ω (n + k)) y := by
      field_simp
      ring
    rw [h5]
    linarith

end LowerBound

section Window

variable {E : Type u} [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (P : Measure E) [IsProbabilityMeasure P]

omit [Nonempty E] [IsProbabilityMeasure P] in
theorem measurable_stateError (m : ℕ) : Measurable (stateError R P m) :=
  measurable_of_countable _

 
noncomputable def stateWindowConst (E : Type*) [Fintype E] (τ L : ℝ) : ℝ :=
  windowConst (1 + 2 * Fintype.card E) τ L

omit [Nonempty E] [IsProbabilityMeasure P] in
theorem stateError_step_opinion' (ha : 0 ≤ a) (m : ℕ) (z : Fin m → E) :
    ∫ y, stateError R P (m + 1) (Fin.snoc (α := fun _ => E) z y) ∂(R.opinion m z) ≤
      (1 + (1 + 2 * Fintype.card E) * (a + m + 1)⁻¹) * stateError R P m z +
        (a + m + 1)⁻¹ ^ 2 := by
  refine (stateError_step_opinion R P ha m z).trans (add_le_add ?_ le_rfl)
  refine le_mul_of_one_le_left (stateError_nonneg R P m z) ?_
  have : (0 : ℝ) ≤ (1 + 2 * Fintype.card E) * (a + m + 1)⁻¹ := by positivity
  linarith

 
theorem stateError_tail_external (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L) {τ : ℝ}
    {K : ℕ} (hK : (K : ℝ) ≤ τ * n) {A : ℝ} (hA : 0 < A) :
    (Measure.infinitePi fun _ : ℕ => P).real
        {ω | A ≤ ∑ j ∈ range K, stateError R P (n + j) (samplePrefix (n + j) ω)} ≤
      (Measure.infinitePi fun _ : ℕ => P).real
        {ω | L < n * stateError R P n (samplePrefix n ω)} + stateWindowConst E τ L / A :=
  window_sum_tail (V := stateError R P) (drawsFrom_infinitePi P n) hn ha (by positivity)
    (measurable_stateError R P) (stateError_nonneg R P) (stateError_le R P)
    (fun m z => stateError_step_external R P ha m z) hL hK hA

theorem hybridLaw_real_prefix {n : ℕ} {S : Set (Fin n → E)} (hS : MeasurableSet S) :
    (hybridLaw R P n).real {ω | samplePrefix n ω ∈ S} =
      (Measure.infinitePi fun _ : ℕ => P).real {ω | samplePrefix n ω ∈ S} := by
  have h1 (μ : Measure (ℕ → E)) : μ.real {ω | samplePrefix n ω ∈ S} =
      (μ.map (samplePrefix n)).real S := by
    rw [measureReal_def, measureReal_def, Measure.map_apply (measurable_samplePrefix n) hS]
    rfl
  rw [h1, h1, map_prefix_hybridLaw]

 
theorem stateError_tail_hybrid (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L) {τ : ℝ}
    {K : ℕ} (hK : (K : ℝ) ≤ τ * n) {A : ℝ} (hA : 0 < A) :
    (hybridLaw R P n).real
        {ω | A ≤ ∑ j ∈ range K, stateError R P (n + j) (samplePrefix (n + j) ω)} ≤
      (Measure.infinitePi fun _ : ℕ => P).real
        {ω | L < n * stateError R P n (samplePrefix n ω)} + stateWindowConst E τ L / A := by
  have h1 := window_sum_tail (V := stateError R P) (drawsFrom_hybridLaw R P n) hn ha
    (by positivity) (measurable_stateError R P) (stateError_nonneg R P) (stateError_le R P)
    (fun m z => stateError_step_opinion' R P ha m z) hL hK hA
  have h2 := hybridLaw_real_prefix R P (n := n) (S := {z | L < n * stateError R P n z})
    (Set.toFinite _).measurableSet
  simp only [Set.mem_ofPred_eq] at h2
  rwa [h2] at h1

 
theorem hybrid_le_external (ha : 0 ≤ a) {p₀ : ℝ} (hp₀ : 0 < p₀) (hP : ∀ y, p₀ ≤ massVec P y)
    {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L) {τ : ℝ} {K : ℕ} (hK : (K : ℝ) ≤ τ * n) {A : ℝ}
    (hA : 0 < A) {F : (Fin (n + K) → E) → ℝ} (hF0 : ∀ z, 0 ≤ F z) (hF1 : ∀ z, F z ≤ 1) :
    ∫ ω, F (samplePrefix (n + K) ω) ∂(hybridLaw R P n) ≤
      Real.exp (A / (2 * p₀)) *
        √(∫ ω, F (samplePrefix (n + K) ω) ∂(Measure.infinitePi fun _ : ℕ => P)) +
      ((Measure.infinitePi fun _ : ℕ => P).real
        {ω | L < n * stateError R P n (samplePrefix n ω)} + stateWindowConst E τ L / A) := by
  have h1 := transfer_le (w := fun m z => Real.exp (-(stateError R P m z / (2 * p₀))))
    (drawsFrom_hybridLaw R P n) (drawsFrom_infinitePi P n) (map_prefix_hybridLaw R P n)
    (fun m => measurable_of_countable _) (fun m z => (Real.exp_pos _).le)
    (fun m z => Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (div_nonneg (stateError_nonneg R P m z) (by positivity))))
    (fun m z G _ _ _ => sq_exp_mul_integral_le (R.opinion m z) P hp₀ hP G) K
    (measurable_of_countable F) hF0 hF1 (Real.exp_pos (-(A / (2 * p₀))))
  refine h1.trans (add_le_add ?_ ((measureReal_mono fun ω hω => ?_).trans
    (stateError_tail_hybrid R P ha hn hL hK hA)))
  · rw [← Real.exp_neg, neg_neg]
  · rw [Set.mem_ofPred_eq, ← Real.exp_sum, Real.exp_lt_exp, sum_neg_distrib, neg_lt_neg_iff,
      ← sum_div, div_lt_div_iff_of_pos_right (by positivity)] at hω
    exact hω.le

omit [MeasurableSingletonClass E] [Nonempty E] [IsProbabilityMeasure P] in
 
theorem le_stateVec_of_stateError (ha : 0 ≤ a) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hP : ∀ y, p₀ ≤ massVec P y) {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : L < n * (p₀ / 2) ^ 2) {τ : ℝ}
    {K : ℕ} (hK : (K : ℝ) ≤ τ * n) {ω : ℕ → E}
    (hω : n * stateError R P n (samplePrefix n ω) ≤ L) {j : ℕ} (hj : j ≤ K) (y : E) :
    p₀ / (2 * (1 + τ)) ≤ R.stateVec (n + j) (samplePrefix (n + j) ω) y := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ : 0 ≤ τ := by
    by_contra hcon
    have h1 := mul_neg_of_neg_of_pos (not_le.mp hcon) hn'
    linarith [Nat.cast_nonneg (α := ℝ) K]
  have h1 : stateError R P n (samplePrefix n ω) < (p₀ / 2) ^ 2 :=
    lt_of_mul_lt_mul_left (hω.trans_lt hL) hn'.le
  have h2 : ‖R.stateVec n (samplePrefix n ω) - massVec P‖ < p₀ / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  have h3 := (PiLp.norm_apply_le (R.stateVec n (samplePrefix n ω) - massVec P) y).trans_lt h2
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at h3
  have h4 : p₀ / 2 ≤ R.stateVec n (samplePrefix n ω) y := by linarith [h3.1, hP y]
  have h5 := stateVec_mul_le R ha n j ω y
  have h6 : (j : ℝ) ≤ τ * n := (Nat.cast_le.mpr hj).trans hK
  have h7 : (a + (n + j : ℕ) : ℝ) ≤ (1 + τ) * (a + n) := by
    push_cast
    nlinarith [mul_nonneg hτ ha]
  have h8 := R.stateVec_nonneg (n + j) (samplePrefix (n + j) ω) y
  have h9 : 0 < a + n := by positivity
  rw [div_le_iff₀ (by positivity)]
  have h10 : (a + n) * (p₀ / 2) ≤
      (a + n) * ((1 + τ) * R.stateVec (n + j) (samplePrefix (n + j) ω) y) := by
    calc (a + n) * (p₀ / 2) ≤ (a + n) * R.stateVec n (samplePrefix n ω) y :=
          mul_le_mul_of_nonneg_left h4 h9.le
      _ ≤ _ := h5
      _ ≤ (1 + τ) * (a + n) * R.stateVec (n + j) (samplePrefix (n + j) ω) y :=
          mul_le_mul_of_nonneg_right h7 h8
      _ = _ := by ring
  linarith [le_of_mul_le_mul_left h10 h9]

open Classical in
 
theorem external_le_hybrid (ha : 0 ≤ a) {p₀ : ℝ} (hp₀ : 0 < p₀) (hP : ∀ y, p₀ ≤ massVec P y)
    {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L) (hLn : L < n * (p₀ / 2) ^ 2) {τ : ℝ} {K : ℕ}
    (hK : (K : ℝ) ≤ τ * n) {A : ℝ} (hA : 0 < A) {F : (Fin (n + K) → E) → ℝ} (hF0 : ∀ z, 0 ≤ F z)
    (hF1 : ∀ z, F z ≤ 1) :
    ∫ ω, F (samplePrefix (n + K) ω) ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      Real.exp (A / (2 * (p₀ / (2 * (1 + τ))))) *
        √(∫ ω, F (samplePrefix (n + K) ω) ∂(hybridLaw R P n)) +
      ((Measure.infinitePi fun _ : ℕ => P).real
          {ω | L < n * stateError R P n (samplePrefix n ω)} +
        ((Measure.infinitePi fun _ : ℕ => P).real
          {ω | L < n * stateError R P n (samplePrefix n ω)} + stateWindowConst E τ L / A)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ : 0 ≤ τ := by
    by_contra hcon
    have h1 := mul_neg_of_neg_of_pos (not_le.mp hcon) hn'
    linarith [Nat.cast_nonneg (α := ℝ) K]
  set ρ := p₀ / (2 * (1 + τ)) with hρdef
  have hρ : 0 < ρ := by positivity
  have h1 := transfer_le (ρ := hybridLaw R P n)
    (w := fun m z => if ∀ y, ρ ≤ R.stateVec m z y then
      Real.exp (-(stateError R P m z / (2 * ρ))) else 0)
    (drawsFrom_infinitePi P n) (drawsFrom_hybridLaw R P n) (map_prefix_hybridLaw R P n).symm
    (fun m => measurable_of_countable _)
    (fun m z => by split_ifs <;> positivity)
    (fun m z => by
      split_ifs
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (div_nonneg (stateError_nonneg R P m z) (by positivity)))
      · exact zero_le_one)
    (fun m z G _ _ _ => by
      split_ifs with h
      · have h2 := sq_exp_mul_integral_le P (R.opinion m z) hρ h G
        rw [norm_sub_rev] at h2
        exact h2
      · rw [zero_mul, zero_pow two_ne_zero]
        exact integral_nonneg fun y => sq_nonneg _) K
    (measurable_of_countable F) hF0 hF1 (Real.exp_pos (-(A / (2 * ρ))))
  refine h1.trans (add_le_add ?_ ?_)
  · rw [← Real.exp_neg, neg_neg]
  · refine (measureReal_mono (s₂ := {ω | L < n * stateError R P n (samplePrefix n ω)} ∪
      {ω | A ≤ ∑ j ∈ range K, stateError R P (n + j) (samplePrefix (n + j) ω)})
      fun ω hω => ?_).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (stateError_tail_external R P ha hn hL hK hA)))
    by_cases hG : L < n * stateError R P n (samplePrefix n ω)
    · exact Or.inl hG
    · right
      have h2 (j : ℕ) (hj : j ∈ range K) (y : E) :
          ρ ≤ R.stateVec (n + j) (samplePrefix (n + j) ω) y :=
        le_stateVec_of_stateError R P ha hp₀ hP hn hLn hK (not_lt.mp hG) (mem_range.mp hj).le y
      rw [Set.mem_ofPred_eq, prod_congr rfl fun j hj => ite_eq_left (h2 j hj), ← Real.exp_sum,
        Real.exp_lt_exp, sum_neg_distrib, neg_lt_neg_iff, ← sum_div,
        div_lt_div_iff_of_pos_right (by positivity)] at hω
      exact hω.le

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Nonempty E] in
theorem stateWindowConst_nonneg {τ L : ℝ} (hτ : 0 ≤ τ) (hL : 0 ≤ L) :
    0 ≤ stateWindowConst E τ L := by
  unfold stateWindowConst windowConst
  positivity

omit [MeasurableSingletonClass E] [Nonempty E] in
 
theorem exists_stateError_bound
    (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖) {ε : ℝ}
    (hε : 0 < ε) : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n : ℕ in atTop, (Measure.infinitePi fun _ : ℕ => P).real
      {ω | L < n * stateError R P n (samplePrefix n ω)} ≤ ε := by
  obtain ⟨M, hM0, hM⟩ := ht.exists_nonneg hε
  refine ⟨M ^ 2, sq_nonneg M, hM.mono fun n hn => (measureReal_mono fun ω hω => ?_).trans hn⟩
  rw [Set.mem_ofPred_eq] at hω ⊢
  have h1 : (n : ℝ) * stateError R P n (samplePrefix n ω) =
      (√n * ‖R.stateVec n (samplePrefix n ω) - massVec P‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), stateError]
  rw [h1] at hω
  rw [abs_of_nonneg (by positivity)]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hω

omit [MeasurableSingletonClass E] [IsProbabilityMeasure P] in
 
theorem exists_mass_lower_bound (hP : ∀ y, 0 < P.real {y}) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ y, p₀ ≤ massVec P y := by
  obtain ⟨y₀, hy₀⟩ := Finite.exists_min fun y => massVec P y
  exact ⟨massVec P y₀, hP y₀, hy₀⟩

variable {R P} {τ : ℝ} {F : ∀ n : ℕ, (Fin ⌊τ * n⌋₊ → E) → ℝ} {b : ℝ}

 
theorem window_tendsto_iff (ha : 0 ≤ a) (hP : ∀ y, 0 < P.real {y}) (hτ : 1 ≤ τ)
    (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖)
    (hF0 : ∀ n z, 0 ≤ F n z) (hFb : ∀ n z, F n z ≤ b) :
    Tendsto (fun n : ℕ => ∫ ω, F n (samplePrefix ⌊τ * n⌋₊ ω) ∂(hybridLaw R P n)) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => ∫ ω, F n (samplePrefix ⌊τ * n⌋₊ ω)
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  obtain ⟨p₀, hp₀, hP'⟩ := exists_mass_lower_bound P hP
  set b' := max b 1 with hb'
  have hb0 : 0 < b' := lt_max_of_lt_right one_pos
  set G : ∀ n : ℕ, (Fin ⌊τ * n⌋₊ → E) → ℝ := fun n z => b'⁻¹ * F n z with hG
  have hG0 (n : ℕ) (z : Fin ⌊τ * n⌋₊ → E) : 0 ≤ G n z :=
    mul_nonneg (inv_nonneg.mpr hb0.le) (hF0 n z)
  have hG1 (n : ℕ) (z : Fin ⌊τ * n⌋₊ → E) : G n z ≤ 1 := by
    change b'⁻¹ * F n z ≤ 1
    rw [← div_eq_inv_mul, div_le_one hb0]
    exact (hFb n z).trans (le_max_left _ _)
  have hscale (μ : ℕ → Measure (ℕ → E)) :
      Tendsto (fun n : ℕ => ∫ ω, F n (samplePrefix ⌊τ * n⌋₊ ω) ∂(μ n)) atTop (𝓝 0) ↔
        Tendsto (fun n : ℕ => ∫ ω, G n (samplePrefix ⌊τ * n⌋₊ ω) ∂(μ n)) atTop (𝓝 0) := by
    simp only [hG, integral_const_mul]
    constructor
    · intro h
      simpa using h.const_mul b'⁻¹
    · intro h
      have h1 := h.const_mul b'
      simpa only [mul_inv_cancel_left₀ hb0.ne', mul_zero] using h1
  have hN (n : ℕ) : n ≤ ⌊τ * n⌋₊ :=
    Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg n) hτ)
  have hN' (n : ℕ) : ((⌊τ * n⌋₊ : ℕ) : ℝ) ≤ τ * n := Nat.floor_le (by positivity)
  have hconst (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
      ∃ A : ℝ, 0 < A ∧ stateWindowConst E τ L / A ≤ ε := by
    have h1 := stateWindowConst_nonneg (E := E) (zero_le_one.trans hτ) hL
    refine ⟨stateWindowConst E τ L / ε + 1, by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
    linarith
  rw [hscale (fun n => hybridLaw R P n), hscale fun _ => Measure.infinitePi fun _ : ℕ => P]
  constructor
  · refine fun h => tendsto_zero_of_le_mul_sqrt_add
      (fun n => integral_nonneg fun ω => hG0 n _) (fun ε hε => ?_) h
    obtain ⟨L, hL0, hL⟩ := exists_stateError_bound R P ht (show 0 < ε / 3 by positivity)
    obtain ⟨A, hA0, hA⟩ := hconst L hL0 (show 0 < ε / 3 by positivity)
    refine ⟨Real.exp (A / (2 * (p₀ / (2 * (1 + τ))))), ?_⟩
    have hbig : ∀ᶠ n : ℕ in atTop, L < n * (p₀ / 2) ^ 2 :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).eventually_gt_atTop L
    filter_upwards [hL, hbig, eventually_gt_atTop 0] with n h1 h2 h3
    obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le (hN n)
    have hK' : (K : ℝ) ≤ τ * n := by
      have h4 := hN' n
      rw [hK] at h4
      push_cast at h4
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h5 : ∀ (N : ℕ), N = n + K → ∀ F : (Fin N → E) → ℝ, (∀ z, 0 ≤ F z) → (∀ z, F z ≤ 1) →
        ∫ ω, F (samplePrefix N ω) ∂(Measure.infinitePi fun _ : ℕ => P) ≤
          Real.exp (A / (2 * (p₀ / (2 * (1 + τ))))) *
            √(∫ ω, F (samplePrefix N ω) ∂(hybridLaw R P n)) + ε := by
      rintro N rfl F hF0 hF1
      refine (external_le_hybrid R P ha hp₀ hP' h3 hL0 h2 hK' hA0 hF0 hF1).trans
        (add_le_add le_rfl ?_)
      linarith
    exact h5 _ hK (G n) (hG0 n) (hG1 n)
  · refine fun h => tendsto_zero_of_le_mul_sqrt_add
      (fun n => integral_nonneg fun ω => hG0 n _) (fun ε hε => ?_) h
    obtain ⟨L, hL0, hL⟩ := exists_stateError_bound R P ht (show 0 < ε / 2 by positivity)
    obtain ⟨A, hA0, hA⟩ := hconst L hL0 (show 0 < ε / 2 by positivity)
    refine ⟨Real.exp (A / (2 * p₀)), ?_⟩
    filter_upwards [hL, eventually_gt_atTop 0] with n h1 h3
    obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le (hN n)
    have hK' : (K : ℝ) ≤ τ * n := by
      have h4 := hN' n
      rw [hK] at h4
      push_cast at h4
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h5 : ∀ (N : ℕ), N = n + K → ∀ F : (Fin N → E) → ℝ, (∀ z, 0 ≤ F z) → (∀ z, F z ≤ 1) →
        ∫ ω, F (samplePrefix N ω) ∂(hybridLaw R P n) ≤ Real.exp (A / (2 * p₀)) *
          √(∫ ω, F (samplePrefix N ω) ∂(Measure.infinitePi fun _ : ℕ => P)) + ε := by
      rintro N rfl F hF0 hF1
      refine (hybrid_le_external R P ha hp₀ hP' h3 hL0 hK' hA0 hF0 hF1).trans
        (add_le_add le_rfl ?_)
      linarith
    exact h5 _ hK (G n) (hG0 n) (hG1 n)






theorem mutual_contiguity (ha : 0 ≤ a) (hP : ∀ y, 0 < P.real {y}) (hτ : 1 ≤ τ)
    (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖)
    (hF0 : ∀ n z, 0 ≤ F n z) (hFb : ∀ n z, F n z ≤ b) :
    ConvergesInProbability P (fun n x => ∫ y, F n (samplePrefix ⌊τ * n⌋₊ (joinedPath x y))
        ∂(CovarianceLoss.JointPath.continuation (R.future n) x)) 0 ↔
      Tendsto (fun n : ℕ => ∫ ω, F n (samplePrefix ⌊τ * n⌋₊ ω)
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  rw [← window_tendsto_iff ha hP hτ ht hF0 hFb, convergesInProbability_iff]
  have h1 (n : ℕ) : ∫ ω, F n (samplePrefix ⌊τ * n⌋₊ ω) ∂(hybridLaw R P n) =
      ∫ ω, ∫ y, F n (samplePrefix ⌊τ * n⌋₊ (joinedPath (samplePrefix n ω) y))
        ∂(CovarianceLoss.JointPath.continuation (R.future n) (samplePrefix n ω))
          ∂(Measure.infinitePi fun _ : ℕ => P) :=
    integral_hybridLaw R P n (g := fun ω => F n (samplePrefix ⌊τ * n⌋₊ ω))
      ((measurable_of_countable (F n)).comp (measurable_samplePrefix _)).stronglyMeasurable
      (C := b) fun ω => by
        rw [Real.norm_of_nonneg (hF0 _ _)]
        exact hFb _ _
  simp only [h1]
  refine tendstoInMeasure_zero_iff_integral (C := b) (fun n => ?_)
    (fun n ω => integral_nonneg fun y => hF0 _ _) fun n ω => ?_
  · exact ((measurable_of_countable fun x : Fin n → E =>
      ∫ y, F n (samplePrefix ⌊τ * n⌋₊ (joinedPath x y))
        ∂(CovarianceLoss.JointPath.continuation (R.future n) x)).comp
          (measurable_samplePrefix n)).aestronglyMeasurable
  · have h2 := norm_integral_le_of_norm_le_const
      (μ := CovarianceLoss.JointPath.continuation (R.future n) (samplePrefix n ω))
      (f := fun y => F n (samplePrefix ⌊τ * n⌋₊ (joinedPath (samplePrefix n ω) y))) (C := b)
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (hF0 _ _)]
        exact hFb _ _)
    rw [probReal_univ, mul_one] at h2
    exact (Real.le_norm_self _).trans h2

end Window

end CovarianceLoss.Interior
