import CovarianceLoss.TransportRegion.SignModel


























open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath CovarianceLoss.Dirichlet
  CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

universe u

variable {a : ℝ} {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {e₀ e₁ : H}




theorem region_necessary {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (R : HarmonicRule E a) (ha : 0 < a) (n : ℕ) (x : Fin n → E) {Φ : E → H}
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure E ↦ ∫ e, Φ e ∂(p : Measure E))
    let σ := Real.sqrt (n / (a + n + 1) * featureVariance q Φ)
    let W := Real.sqrt (quadraticTransportSq L L').toReal
    0 < σ → (W / σ) ^ 2 ≤ R.featureLoss Φ n x / σ ^ 2 ∧
      R.featureLoss Φ n x / σ ^ 2 ≤ 2 * (W / σ) - (W / σ) ^ 2 := by
  intro q F L L' σ W hσ
  obtain ⟨-, h₁, h₂⟩ := R.observed_transport ha n x hΦ hi
  have hσ2 : 0 < σ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_pow]
    exact div_le_div_of_nonneg_right h₁ hσ2.le
  · rw [div_le_iff₀ hσ2]
    have h : (2 * (W / σ) - (W / σ) ^ 2) * σ ^ 2 = 2 * σ * W - W ^ 2 := by
      field_simp
    rw [h]
    exact h₂




theorem residual_coordinates (ρ : Set.Icc (0 : ℝ) 1) (ha : 0 < a) (hn : 1 ≤ n)
    (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0) (κ β : ℝ)
    (x : Fin n → Bool × Bool) :
    let R := signRule ρ ha n
    let Φ : Bool × Bool → H := planar e₀ e₁ κ signX fun e ↦ β * (signX e - ρ * signY e)
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure (Bool × Bool) ↦ ∫ e, Φ e ∂(p : Measure (Bool × Bool)))
    featureVariance q Φ = κ ^ 2 + β ^ 2 * (1 - ρ ^ 2) ∧
    R.featureLoss Φ n x = n / (a + n + 1) * ((κ ^ 2 + β ^ 2) * (1 - ρ ^ 2)) ∧
    quadraticTransportSq L L' =
      ENNReal.ofReal (n / (a + n + 1) * (κ ^ 2 * (1 - ρ) ^ 2 + β ^ 2 * (1 - ρ ^ 2))) := by
  intro R Φ q F L L'
  have hq : R.opinion n x = signLaw ρ := signRule_opinion ρ ha n x
  have hρ0 := ρ.2.1
  have hρ1 := ρ.2.2
  have hs : 0 < a + n := by positivity
  have hlaw : ∀ (q' : Measure (Bool × Bool)) [IsProbabilityMeasure q'], q' = signLaw ρ →
      (stickLaw (a + n) hs q').map (fun p : ProbabilityMeasure (Bool × Bool) ↦
        ∫ e, signX e ∂(p : Measure (Bool × Bool))) =
      (stickLaw (a + n) hs q').map (fun p : ProbabilityMeasure (Bool × Bool) ↦
        ∫ e, signY e ∂(p : Measure (Bool × Bool))) := by
    intro q' _ h
    subst h
    exact stick_signX_law ρ hs
  have hB : ∀ e, |β * (signX e - ρ * signY e)| ≤ 1 + 2 * |β| := fun e ↦ by
    rw [abs_mul]
    have h : |signX e - ρ * signY e| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_signX, abs_signY, mul_one, abs_of_nonneg hρ0]
      linarith
    nlinarith [abs_nonneg β]
  have h1 : ∀ e, |signX e| ≤ 1 + 2 * |β| := fun e ↦ by
    rw [abs_signX]
    linarith [abs_nonneg β]
  have h1' : ∀ e, |signY e| ≤ 1 + 2 * |β| := fun e ↦ by
    rw [abs_signY]
    linarith [abs_nonneg β]
  have hK₂ : ∀ e, ∫ y, β * (signX y - ρ * signY y) ∂signKernel ρ e = 0 := fun e ↦ by
    rw [integral_const_mul, integral_sub .of_finite .of_finite, integral_const_mul,
      integral_signX_kernel, integral_signY_kernel, sub_self, mul_zero]
  have hq₂ : ∫ y, β * (signX y - ρ * signY y) ∂R.opinion n x = 0 := by
    rw [hq, integral_const_mul, integral_sub .of_finite .of_finite, integral_const_mul,
      integral_signX_law, integral_signY_law, mul_zero, sub_self, mul_zero]
  have hq₁ : ∫ y, signX y ∂R.opinion n x = 0 := by rw [hq, integral_signX_law]
  obtain ⟨c₁, c₂, c₃⟩ := (signRule_continues ρ ha n).collinear (κ := κ) ha hn h₀ h₁ h₀₁
    measurable_signY measurable_signX (measurable_of_countable _) h1' h1 hB hρ0
    (featureVariance_signY_kernel ρ) (integral_signX_kernel ρ) hK₂ x hq₁ hq₂
    (hlaw _ hq)
  have m₁ : ∫ y, signX y ^ 2 ∂(signRule ρ ha n).opinion n x = 1 := by
    rw [hq, integral_signX_sq_law]
  have m₂ : ∫ y, (β * (signX y - ρ * signY y)) ^ 2 ∂(signRule ρ ha n).opinion n x =
      β ^ 2 * (1 - ρ ^ 2) := by rw [hq, integral_residual_sq_law]
  rw [m₁, m₂] at c₁ c₂ c₃
  refine ⟨c₁.trans (by ring), c₂.trans (by ring), c₃.trans ?_⟩
  congr 2
  ring



theorem frozen_coordinates (ha : 0 < a) (hn : 1 ≤ n) (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1)
    (h₀₁ : ⟪e₀, e₁⟫ = 0) (κ α : ℝ) (x : Fin n → Bool × Bool) :
    let ρ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let R := signRule ρ ha n
    let Φ : Bool × Bool → H := planar e₀ e₁ κ signY fun e ↦ α * signX e
    let q := R.opinion n x
    let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
    let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
    let L' := (stickLaw (a + n) (by positivity) q).map
      (F ∘ fun p : ProbabilityMeasure (Bool × Bool) ↦ ∫ e, Φ e ∂(p : Measure (Bool × Bool)))
    featureVariance q Φ = κ ^ 2 + α ^ 2 ∧
    R.featureLoss Φ n x = n / (a + n + 1) * α ^ 2 ∧
    quadraticTransportSq L L' = ENNReal.ofReal (n / (a + n + 1) * α ^ 2) := by
  intro ρ R Φ q F L L'
  have hq : R.opinion n x = signLaw ρ := signRule_opinion ρ ha n x
  have hρ : (ρ : ℝ) = 0 := rfl
  have hB : ∀ e, |α * signX e| ≤ 1 + |α| := fun e ↦ by
    rw [abs_mul, abs_signX, mul_one]
    linarith
  have h1 : ∀ e, |signY e| ≤ 1 + |α| := fun e ↦ by
    rw [abs_signY]
    linarith [abs_nonneg α]
  have hK₁ : ∀ e, ∫ y, signY y ∂signKernel ρ e = 1 * signY e := fun e ↦ by
    rw [integral_signY_kernel, one_mul]
  have hK₂ : ∀ e, ∫ y, α * signX y ∂signKernel ρ e = 0 := fun e ↦ by
    rw [integral_const_mul, integral_signX_kernel, hρ, zero_mul, mul_zero]
  have hq₁ : ∫ y, signY y ∂R.opinion n x = 0 := by rw [hq, integral_signY_law]
  have hq₂ : ∫ y, α * signX y ∂R.opinion n x = 0 := by
    rw [hq, integral_const_mul, integral_signX_law, mul_zero]
  obtain ⟨c₁, c₂, c₃⟩ := (signRule_continues ρ ha n).collinear (κ := κ) ha hn h₀ h₁ h₀₁
    measurable_signY measurable_signY (measurable_of_countable _) h1 h1 hB zero_le_one
    (featureVariance_signY_kernel ρ) hK₁ hK₂ x hq₁ hq₂ rfl
  have m₁ : ∫ y, signY y ^ 2 ∂(signRule ρ ha n).opinion n x = 1 := by
    rw [hq, integral_signY_sq_law]
  have m₂ : ∫ y, (α * signX y) ^ 2 ∂(signRule ρ ha n).opinion n x = α ^ 2 := by
    simp_rw [mul_pow]
    rw [hq, integral_const_mul, integral_signX_sq_law, mul_one]
  rw [m₁, m₂] at c₁ c₂ c₃
  refine ⟨c₁.trans (by ring), c₂.trans (by ring), c₃.trans ?_⟩
  congr 2
  ring

 
theorem residual_parameters {w z : ℝ} (hl : w ^ 2 < z) (hu : z ≤ 2 * w - w ^ 2) :
    ∃ ρ κ β : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ κ ^ 2 + β ^ 2 * (1 - ρ ^ 2) = 1 ∧
      (κ ^ 2 + β ^ 2) * (1 - ρ ^ 2) = z ∧
      κ ^ 2 * (1 - ρ) ^ 2 + β ^ 2 * (1 - ρ ^ 2) = w ^ 2 := by
  have hw0 : 0 < w := by nlinarith
  have hw1 : w < 1 := by nlinarith
  have hz1 : 0 < 1 - z := by nlinarith [sq_pos_of_pos (sub_pos.2 hw1)]
  have hD : 0 < 2 - w ^ 2 - z := by nlinarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 * (1 - z) / (2 - w ^ 2 - z) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    positivity
  have hρ1 : ρ < 1 := by
    rw [hρ, div_lt_one hD]
    linarith
  have hρD : ρ * (2 - w ^ 2 - z) = 2 * (1 - z) := by
    rw [hρ]
    field_simp
  have key : (2 - w ^ 2 - z) ^ 2 ≤ 4 * (1 - z) := by
    have h : 4 * (1 - z) - (2 - w ^ 2 - z) ^ 2 =
        ((1 - z) - (1 - w) ^ 2) * ((1 + w) ^ 2 - (1 - z)) := by ring
    have h' : 0 ≤ ((1 - z) - (1 - w) ^ 2) * ((1 + w) ^ 2 - (1 - z)) :=
      mul_nonneg (by nlinarith) (by nlinarith)
    linarith
  have hρ2 : 1 - z ≤ ρ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left key hz1.le
    have h' : (1 - z) * (2 - w ^ 2 - z) ^ 2 ≤ ρ ^ 2 * (2 - w ^ 2 - z) ^ 2 := by
      have : ρ ^ 2 * (2 - w ^ 2 - z) ^ 2 = (2 * (1 - z)) ^ 2 := by rw [← hρD]; ring
      rw [this]
      linarith
    exact le_of_mul_le_mul_right h' (pow_pos hD 2)
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  have hone : 0 < 1 - ρ ^ 2 := by nlinarith
  obtain ⟨k, hk⟩ : ∃ k, k = (1 - z) / ρ ^ 2 := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by
    rw [hk]
    positivity
  have hk1 : k ≤ 1 := by
    rw [hk, div_le_one hρsq]
    exact hρ2
  have hkρ2 : k * ρ ^ 2 = 1 - z := by
    rw [hk]
    field_simp
  have hkρ : k * ρ = (2 - w ^ 2 - z) / 2 := by
    have h : k * ρ * ρ = (2 - w ^ 2 - z) / 2 * ρ := by
      rw [mul_assoc, ← sq, hkρ2]
      linarith
    exact mul_right_cancel₀ hρ0.ne' h
  refine ⟨ρ, Real.sqrt k, Real.sqrt ((1 - k) / (1 - ρ ^ 2)), hρ0.le, hρ1.le, ?_⟩
  have hb : Real.sqrt ((1 - k) / (1 - ρ ^ 2)) ^ 2 * (1 - ρ ^ 2) = 1 - k := by
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.2 hk1) hone.le), div_mul_cancel₀ _ hone.ne']
  rw [Real.sq_sqrt hk0]
  refine ⟨by rw [hb]; ring, ?_, ?_⟩
  · rw [add_mul, hb]
    linarith
  · rw [hb]
    linear_combination hkρ2 - 2 * hkρ

 
theorem normalized_of_coordinates {c v Ω w z : ℝ} {T : ℝ≥0∞} (hc : 0 < c) (hw : 0 ≤ w)
    (hv : v = 1) (hΩ : Ω = c * z) (hT : T = ENNReal.ofReal (c * w ^ 2)) :
    0 < Real.sqrt (c * v) ∧ Real.sqrt T.toReal = w * Real.sqrt (c * v) ∧
      Ω = z * Real.sqrt (c * v) ^ 2 := by
  rw [hv, mul_one, hT, ENNReal.toReal_ofReal (by positivity), Real.sqrt_mul hc.le,
    Real.sqrt_sq hw, Real.sq_sqrt hc.le, hΩ]
  exact ⟨Real.sqrt_pos.2 hc, mul_comm _ _, mul_comm _ _⟩





theorem region_attained (ha : 0 < a) (hn : 1 ≤ n) (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1)
    (h₀₁ : ⟪e₀, e₁⟫ = 0) {w z : ℝ} (hl : w ^ 2 ≤ z) (hu : z ≤ 2 * w - w ^ 2) :
    ∃ (R : HarmonicRule (Bool × Bool) a) (Φ : Bool × Bool → H),
      (∃ C, ∀ e, ‖Φ e‖ ≤ C) ∧ ∀ x : Fin n → Bool × Bool,
        let q := R.opinion n x
        let F := fun u : H ↦ Real.sqrt n • (u - ∫ e, Φ e ∂q)
        let L := (continuation (R.future n) x).map (F ∘ R.terminalFeature Φ n x)
        let L' := (stickLaw (a + n) (by positivity) q).map
          (F ∘ fun p : ProbabilityMeasure (Bool × Bool) ↦
            ∫ e, Φ e ∂(p : Measure (Bool × Bool)))
        let σ := Real.sqrt (n / (a + n + 1) * featureVariance q Φ)
        let W := Real.sqrt (quadraticTransportSq L L').toReal
        0 < σ ∧ W = w * σ ∧ R.featureLoss Φ n x = z * σ ^ 2 := by
  have hw0 : 0 ≤ w := by nlinarith
  have hw1 : w ≤ 1 := by nlinarith
  have hc : (0 : ℝ) < n / (a + n + 1) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hbd (Φ : Bool × Bool → H) : ∃ C, ∀ e, ‖Φ e‖ ≤ C :=
    ⟨∑ e, ‖Φ e‖, fun e ↦ Finset.single_le_sum (f := fun e ↦ ‖Φ e‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ e)⟩
  rcases hl.eq_or_lt with heq | hlt
  · have hk : 0 ≤ 1 - w ^ 2 := by nlinarith
    refine ⟨signRule ⟨0, le_rfl, zero_le_one⟩ ha n,
      planar e₀ e₁ (Real.sqrt (1 - w ^ 2)) signY fun e ↦ w * signX e, hbd _, fun x ↦ ?_⟩
    obtain ⟨c₁, c₂, c₃⟩ := frozen_coordinates (e₀ := e₀) (e₁ := e₁) ha hn h₀ h₁ h₀₁
      (Real.sqrt (1 - w ^ 2)) w x
    rw [Real.sq_sqrt hk] at c₁
    exact normalized_of_coordinates hc hw0 (c₁.trans (by ring)) (c₂.trans (by rw [heq])) c₃
  · obtain ⟨ρ, κ, β, hρ0, hρ1, e₁', e₂', e₃'⟩ := residual_parameters hlt hu
    refine ⟨signRule ⟨ρ, hρ0, hρ1⟩ ha n,
      planar e₀ e₁ κ signX fun e ↦ β * (signX e - ρ * signY e), hbd _, fun x ↦ ?_⟩
    obtain ⟨c₁, c₂, c₃⟩ := residual_coordinates (e₀ := e₀) (e₁ := e₁) ⟨ρ, hρ0, hρ1⟩ ha hn
      h₀ h₁ h₀₁ κ β x
    exact normalized_of_coordinates hc hw0 (c₁.trans e₁') (c₂.trans (by rw [← e₂']))
      (c₃.trans (by rw [← e₃']))

end CovarianceLoss.TransportRegion
