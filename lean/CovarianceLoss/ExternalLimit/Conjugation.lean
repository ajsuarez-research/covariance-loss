import CovarianceLoss.ExternalLimit.CoerciveLimit















namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse
open scoped Topology RealInnerProductSpace NNReal

universe u

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {G X T T' : H →L[ℝ] H}

theorem inner_star_apply (T : H →L[ℝ] H) (x y : H) : ⟪star T x, y⟫ = ⟪x, T y⟫ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem star_mul_star_eq_one (h : T' * T = 1) : star T * star T' = 1 := by
  rw [← star_mul, h, star_one]

omit [CompleteSpace H] in
theorem apply_apply_of_mul_eq_one (h : T * T' = 1) (x : H) : T (T' x) = x := by
  have h1 : (T * T') x = x := by rw [h]; rfl
  exact h1



theorem coercive_conj (hT'T : T' * T = 1) (hX : X = T * star T)
    (hL : G * X + X * star G - X = 1) (z : H) :
    (1 / 2 + 1 / (2 * (‖T‖ ^ 2 + 1))) * ‖z‖ ^ 2 ≤ ⟪z, (T' * G * T) z⟫ := by
  obtain ⟨y, hy⟩ : ∃ y, y = star T' z := ⟨_, rfl⟩
  have hz : star T y = z := by
    rw [hy]
    exact apply_apply_of_mul_eq_one (star_mul_star_eq_one hT'T) z
  have hXs : star X = X := by rw [hX, star_mul, star_star]
  have h1 : ⟪z, (T' * G * T) z⟫ = ⟪y, (G * X) y⟫ := by
    rw [hX]
    change ⟪z, T' (G (T z))⟫ = ⟪y, G (T (star T y))⟫
    rw [hz, hy, inner_star_apply]
  have h2 : ⟪y, (G * X) y⟫ = ⟪y, (X * star G) y⟫ :=
    calc ⟪y, G (X y)⟫ = ⟪star G y, X y⟫ := (inner_star_apply G y (X y)).symm
      _ = ⟪star X (star G y), y⟫ := (inner_star_apply X (star G y) y).symm
      _ = ⟪y, X (star G y)⟫ := by rw [hXs, real_inner_comm]
  have h3 : ⟪y, (G * X) y⟫ + ⟪y, (X * star G) y⟫ - ⟪y, X y⟫ = ‖y‖ ^ 2 := by
    rw [← inner_add_right, ← inner_sub_right, ← real_inner_self_eq_norm_sq]
    have h := congrArg (fun L : H →L[ℝ] H => L y) hL
    exact congrArg (fun w => ⟪y, w⟫) h
  have h4 : ⟪y, X y⟫ = ‖z‖ ^ 2 := by
    rw [hX, ← real_inner_self_eq_norm_sq]
    change ⟪y, T (star T y)⟫ = _
    rw [← inner_star_apply T, hz]
  have h5 : ‖z‖ ≤ ‖T‖ * ‖y‖ :=
    calc ‖z‖ = ‖star T y‖ := by rw [hz]
      _ ≤ ‖star T‖ * ‖y‖ := (star T).le_opNorm y
      _ = ‖T‖ * ‖y‖ := by rw [norm_star_eq]
  have h6 : ‖z‖ ^ 2 ≤ (‖T‖ ^ 2 + 1) * ‖y‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg z) h5 2
    rw [mul_pow] at h
    nlinarith [sq_nonneg ‖y‖]
  have h7 : ‖z‖ ^ 2 / (‖T‖ ^ 2 + 1) ≤ ‖y‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h8 : (1 / 2 + 1 / (2 * (‖T‖ ^ 2 + 1))) * ‖z‖ ^ 2 =
      ‖z‖ ^ 2 / 2 + ‖z‖ ^ 2 / (‖T‖ ^ 2 + 1) / 2 := by
    field_simp
  rw [h8, h1]
  linarith

end Operators

section Recursion

variable {E : Type u} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {P : Measure E} [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] (R : GainRecursion P H) {G Sg V T T' : H →L[ℝ] H}



noncomputable def conj (T T' : H →L[ℝ] H) (hTT' : T * T' = 1) : GainRecursion P H where
  state n x := T' (R.state n x)
  gain n x := T' * R.gain n x * T
  noise y := T' (R.noise y)
  gainBound := ‖T'‖ * R.gainBound * ‖T‖
  noiseBound := ‖T'‖ * R.noiseBound
  norm_gain_le n x :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (R.norm_gain_le n x) (norm_nonneg _))) (norm_nonneg _))
  norm_noise_le y :=
    (T'.le_opNorm _).trans (mul_le_mul_of_nonneg_left (R.norm_noise_le y) (norm_nonneg _))
  integral_noise := by
    rw [T'.integral_comp_comm Integrable.of_finite, R.integral_noise, map_zero]
  step n x y := by
    rw [R.step, map_add, map_smul]
    congr 2
    change T' (R.gain n x (R.noise y - R.state n x)) =
      T' (R.gain n x (T (T' (R.noise y) - T' (R.state n x))))
    rw [← map_sub, apply_apply_of_mul_eq_one hTT']

theorem conj_path (hTT' : T * T' = 1) (n : ℕ) (ω : ℕ → E) :
    (conj R T T' hTT').path n ω = T' (R.path n ω) :=
  rfl

theorem conj_gainAt (hTT' : T * T' = 1) (n : ℕ) (ω : ℕ → E) :
    (conj R T T' hTT').gainAt n ω = T' * R.gainAt n ω * T :=
  rfl





theorem tendsto_law_inner_path_of_conj (u : H) {ρ' : ℝ} (hρ' : 1 / 2 < ρ') (hTT' : T * T' = 1)
    (hG : ∀ x, ρ' * ‖x‖ ^ 2 ≤ ⟪x, (T' * G * T) x⟫)
    (hlim : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => R.gainAt n ω) atTop (𝓝 G))
    (hSg : ∀ w, ∫ y, ⟪w, R.noise y⟫ ^ 2 ∂P = ⟪w, Sg w⟫)
    (hV : G * V + V * star G - V = G * Sg * star G) (hu : 0 ≤ ⟪u, V u⟫) :
    Tendsto (fun n : ℕ => ((Measure.infinitePi fun _ : ℕ => P).map
      fun ω => √(n : ℝ) * ⟪u, R.path n ω⟫).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (⟪u, V u⟫).toNNReal).toProbabilityMeasure) := by
  have hs1 : star T' * star T = 1 := star_mul_star_eq_one hTT'
  have hc1 : ∀ Y : H →L[ℝ] H, T * (T' * Y) = Y := fun Y => by rw [← mul_assoc, hTT', one_mul]
  have hc2 : ∀ Y : H →L[ℝ] H, star T' * (star T * Y) = Y := fun Y => by
    rw [← mul_assoc, hs1, one_mul]
  have e1 : ∀ x : H, ⟪star T u, T' x⟫ = ⟪u, x⟫ := fun x => by
    rw [inner_star_apply, apply_apply_of_mul_eq_one hTT']
  have e2 : (T' * V * star T') (star T u) = T' (V u) := by
    change T' (V (star T' (star T u))) = T' (V u)
    rw [apply_apply_of_mul_eq_one hs1]
  have hlim' : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => (conj R T T' hTT').gainAt n ω) atTop (𝓝 (T' * G * T)) :=
    hlim.mono fun ω hω => (tendsto_const_nhds.mul hω).mul tendsto_const_nhds
  have hSg' : ∀ w, ∫ y, ⟪w, (conj R T T' hTT').noise y⟫ ^ 2 ∂P =
      ⟪w, (T' * Sg * star T') w⟫ := fun w => by
    change ∫ y, ⟪w, T' (R.noise y)⟫ ^ 2 ∂P = ⟪w, T' (Sg (star T' w))⟫
    simp only [← inner_star_apply T']
    exact hSg (star T' w)
  have hV' : T' * G * T * (T' * V * star T') + T' * V * star T' * star (T' * G * T) -
      T' * V * star T' = T' * G * T * (T' * Sg * star T') * star (T' * G * T) :=
    calc T' * G * T * (T' * V * star T') + T' * V * star T' * star (T' * G * T) -
          T' * V * star T' = T' * (G * V + V * star G - V) * star T' := by
          simp only [star_mul, mul_assoc, hc1, hc2, mul_add, add_mul, mul_sub, sub_mul]
      _ = T' * G * T * (T' * Sg * star T') * star (T' * G * T) := by
          rw [hV]
          simp only [star_mul, mul_assoc, hc1, hc2]
  have hu' : 0 ≤ ⟪star T u, (T' * V * star T') (star T u)⟫ := by rwa [e2, e1]
  have key := tendsto_law_inner_path (conj R T T' hTT') (star T u) hρ' hG hlim' hSg' hV' hu'
  simpa only [conj_path, e1, e2] using key

end Recursion

end CovarianceLoss.ExternalLimit
