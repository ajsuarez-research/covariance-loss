import CovarianceLoss.MeasureValuedUrn.Exchangeable

















namespace CovarianceLoss.MeasureValuedUrn

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

section Algebra

variable {F : Type*} [MeasurableSpace F] {κ : Measure F} [IsProbabilityMeasure κ]



theorem integral_error_sq {i d : F → ℝ} (hi : Integrable i κ) (hd : Integrable d κ)
    (hid : Integrable (fun y => i y * d y) κ) (hdd : Integrable (fun y => d y ^ 2) κ)
    (hii : ∀ y, i y * i y = i y) {P a b : ℝ} (h1 : ∫ y, i y ∂κ = P) (h2 : ∫ y, d y ∂κ = 0)
    (h3 : ∫ y, i y * d y ∂κ = -a) (h4 : ∫ y, d y ^ 2 ∂κ = b) (c : ℝ) :
    ∫ y, (i y - P + c * d y) ^ 2 ∂κ = P * (1 - P) - 2 * c * a + c ^ 2 * b := by
  have e1 (y : F) : (i y - P + c * d y) ^ 2 = ((1 - 2 * P) * i y + 2 * c * (i y * d y)) +
      (-(2 * c * P) * d y + c ^ 2 * d y ^ 2) + P ^ 2 := by
    linear_combination hii y
  have i1 : Integrable (fun y => (1 - 2 * P) * i y + 2 * c * (i y * d y)) κ :=
    (hi.const_mul _).add (hid.const_mul _)
  have i2 : Integrable (fun y => -(2 * c * P) * d y + c ^ 2 * d y ^ 2) κ :=
    (hd.const_mul _).add (hdd.const_mul _)
  have i3 : Integrable (fun y => ((1 - 2 * P) * i y + 2 * c * (i y * d y)) +
      (-(2 * c * P) * d y + c ^ 2 * d y ^ 2)) κ := i1.add i2
  simp only [e1]
  rw [integral_add i3 (integrable_const _), integral_add i1 i2,
    integral_add (hi.const_mul _) (hid.const_mul _),
    integral_add (hd.const_mul _) (hdd.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, h1, h2, h3, h4, integral_const, probReal_univ, one_smul]
  ring

end Algebra

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace E] {μ : Measure Ω}
  {X : ℕ → Ω → E} {θ : ℝ} {ν : Measure E} {R : Kernel E E} {A : Set E}

 
noncomputable def clock (θ : ℝ) (R : Kernel E E) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) + 1) / (urnMass θ R (firstObservations X n ω) + 1)

 
noncomputable def scaledDrop (θ : ℝ) (ν : Measure E) (R : Kernel E E) (X : ℕ → Ω → E) (A : Set E)
    (n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) + 1) * (predictive θ ν R X A n ω - predictive θ ν R X A (n + 1) ω)

 
noncomputable def stepVariance (θ : ℝ) (ν : Measure E) (R : Kernel E E) (X : ℕ → Ω → E) (A : Set E)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∫ y in A, (R y).real A ∂(urnLaw θ ν R (firstObservations X n ω)) -
    predictive θ ν R X A n ω * predictive θ ν R X (A \ zeroSet R) n ω

theorem clock_pos (hθ : 0 < θ) (n : ℕ) (ω : Ω) : 0 < clock θ R X n ω := by
  have h1 := urnMass_pos (R := R) hθ (firstObservations X n ω)
  exact div_pos (by positivity) (by linarith)

theorem clock_le (hθ : 0 < θ) (n : ℕ) (ω : Ω) : clock θ R X n ω ≤ (n : ℝ) + 1 := by
  have h1 := urnMass_pos (R := R) hθ (firstObservations X n ω)
  exact div_le_self (by positivity) (by linarith)

theorem measurable_clock (θ : ℝ) (R : Kernel E E) (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable[observedFiltration X hX n] (clock θ R X n) :=
  Measurable.const_div (((measurable_urnMass θ R n).comp (comap_measurable _)).add_const 1) _

variable [IsProbabilityMeasure ν]

theorem scaledDrop_eq (hc : IsCanonical R) (hθ : 0 < θ) (A : Set E) (n : ℕ) (ω : Ω) :
    scaledDrop θ ν R X A n ω = clock θ R X n ω *
      ((R (X n ω)).real Set.univ * predictive θ ν R X A n ω - (R (X n ω)).real A) := by
  rw [scaledDrop, drop_eq hc hθ, clock]
  ring

 
theorem abs_scaledDrop_le (hc : IsCanonical R) (hθ : 0 < θ) (A : Set E) (n : ℕ) (ω : Ω) :
    |scaledDrop θ ν R X A n ω| ≤ clock θ R X n ω := by
  have hR := hc.isFiniteMeasure
  rw [scaledDrop_eq hc hθ, abs_mul, abs_of_pos (clock_pos hθ n ω)]
  refine mul_le_of_le_one_right (clock_pos hθ n ω).le ?_
  have h3 := hc.mass_le_one (X n ω)
  have h4 := hc.real_le_one (X n ω) A
  have h5 : 0 ≤ (R (X n ω)).real Set.univ := measureReal_nonneg
  have h6 : 0 ≤ (R (X n ω)).real A := measureReal_nonneg
  have hP0 := predictive_nonneg (X := X) (θ := θ) (ν := ν) (R := R) A n ω
  have hP1 := predictive_le_one (X := X) (ν := ν) hR hθ A n ω
  have h7 := (mul_le_mul h3 hP1 hP0 zero_le_one).trans (one_mul (1 : ℝ)).le
  have h8 := mul_nonneg h5 hP0
  rw [abs_le]
  constructor <;> linarith

variable [IsProbabilityMeasure μ]



theorem IsMeasureValuedUrn.ae_integrals (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hA : MeasurableSet A) (n : ℕ) : ∀ᵐ ω ∂μ,
      ∫ y, ((R y).real Set.univ * predictive θ ν R X A n ω - (R y).real A)
        ∂(urnLaw θ ν R (firstObservations X n ω)) = 0 ∧
      ∫ y, A.indicator (fun _ => (1 : ℝ)) y *
        ((R y).real Set.univ * predictive θ ν R X A n ω - (R y).real A)
          ∂(urnLaw θ ν R (firstObservations X n ω)) = -stepVariance θ ν R X A n ω ∧
      ∫ y, ((R y).real Set.univ * predictive θ ν R X A n ω - (R y).real A) ^ 2
        ∂(urnLaw θ ν R (firstObservations X n ω)) =
          activeMass ν R * stepVariance θ ν R X A n ω := by
  have hR := hc.isFiniteMeasure
  have hZ := measurableSet_zeroSet R
  have hrA := measurable_kernel_real R hA
  have hrE := measurable_kernel_real R MeasurableSet.univ
  have hsq (y : E) : |(R y).real A ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_kernel_real_le hc A y)
  filter_upwards [h.ae_integral_kernel hc hθ hX hex hA, h.ae_integral_mass hc hθ hX hex,
    h.ae_integral_kernel_sq hc hθ hX hex hA n,
    h.ae_predictive_null hc hθ hX hex (hA.inter hZ) Set.inter_subset_right] with ω g1 g2 g3 g4
  have := isProbabilityMeasure_urnLaw (ν := ν) hR hθ (firstObservations X n ω)
  have g5 := predictive_eq_add_of_diff (X := X) (ν := ν) hR hθ A hZ n ω
  rw [g4 n] at g5
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = urnLaw θ ν R (firstObservations X n ω) := ⟨_, rfl⟩
  have hκp : IsProbabilityMeasure κ := hκ ▸ this
  have g6 : ∫ y, (A \ zeroSet R).indicator (fun _ => (1 : ℝ)) y ∂κ =
      predictive θ ν R X (A \ zeroSet R) n ω := by
    rw [hκ]
    exact integral_indicator_one (hA.diff hZ)
  have g1 := g1 n
  have g2 := g2 n
  rw [stepVariance]
  rw [← hκ] at g1 g2 g3 ⊢
  have i1 : Integrable (fun y => (R y).real A) κ :=
    integrable_of_abs_le hrA (abs_kernel_real_le hc A)
  have i2 : Integrable (fun y => (R y).real Set.univ) κ :=
    integrable_of_abs_le hrE (abs_kernel_real_le hc _)
  have i3 : Integrable (fun y => (R y).real A ^ 2) κ :=
    integrable_of_abs_le (hrA.pow_const 2) hsq
  have i4 : Integrable ((A \ zeroSet R).indicator fun _ => (1 : ℝ)) κ :=
    (integrable_const _).indicator (hA.diff hZ)
  have i5 : Integrable (A.indicator fun y => (R y).real A) κ := i1.indicator hA
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_sub (i2.mul_const _) i1, integral_mul_const, g1, g2, sub_self]
  · have e1 (y : E) : A.indicator (fun _ => (1 : ℝ)) y *
        ((R y).real Set.univ * predictive θ ν R X A n ω - (R y).real A) =
          (A \ zeroSet R).indicator (fun _ => (1 : ℝ)) y * predictive θ ν R X A n ω -
            A.indicator (fun y => (R y).real A) y := by
      by_cases hyA : y ∈ A
      · by_cases hyZ : y ∈ zeroSet R
        · rw [Set.indicator_of_mem hyA, Set.indicator_of_mem hyA,
            Set.indicator_of_notMem fun h1 : y ∈ A \ zeroSet R => h1.2 hyZ,
            kernel_real_of_mem_zeroSet hyZ, one_mul]
        · rw [Set.indicator_of_mem hyA, Set.indicator_of_mem hyA,
            Set.indicator_of_mem (⟨hyA, hyZ⟩ : y ∈ A \ zeroSet R), hc.mass_of_notMem hyZ, one_mul]
      · rw [Set.indicator_of_notMem hyA, Set.indicator_of_notMem hyA,
          Set.indicator_of_notMem fun h1 : y ∈ A \ zeroSet R => hyA h1.1, zero_mul, zero_mul,
          sub_zero]
    simp only [e1]
    rw [integral_sub (i4.mul_const _) i5, integral_mul_const, g6, integral_indicator hA]
    ring
  · have e2 (y : E) : ((R y).real Set.univ * predictive θ ν R X A n ω - (R y).real A) ^ 2 =
        (R y).real Set.univ * predictive θ ν R X A n ω ^ 2 -
          2 * predictive θ ν R X A n ω * (R y).real A + (R y).real A ^ 2 := by
      have h2 := hc.mass_mul y A
      have h3 := hc.mass_mul_self y
      linear_combination predictive θ ν R X A n ω ^ 2 * h3 - 2 * predictive θ ν R X A n ω * h2
    have i6 : Integrable (fun y => (R y).real Set.univ * predictive θ ν R X A n ω ^ 2 -
        2 * predictive θ ν R X A n ω * (R y).real A) κ :=
      (i2.mul_const _).sub (i1.const_mul _)
    simp only [e2]
    rw [integral_add i6 i3, integral_sub (i2.mul_const _) (i1.const_mul _), integral_mul_const,
      integral_const_mul, g1, g2, g3]
    linear_combination -(activeMass ν R * predictive θ ν R X A n ω) * g5

 
noncomputable def dropValue (θ : ℝ) (ν : Measure E) (R : Kernel E E) (A : Set E) {n : ℕ}
    (z : (Fin n → E) × E) : ℝ :=
  ((n : ℝ) + 1) / (urnMass θ R z.1 + 1) *
    ((R z.2).real Set.univ * (urnLaw θ ν R z.1).real A - (R z.2).real A)

omit [IsProbabilityMeasure ν] in
theorem measurable_dropValue (θ : ℝ) (ν : Measure E) (R : Kernel E E) (hA : MeasurableSet A)
    (n : ℕ) : Measurable (dropValue θ ν R A : (Fin n → E) × E → ℝ) :=
  (Measurable.const_div (((measurable_urnMass θ R n).comp measurable_fst).add_const 1) _).mul
    ((((measurable_kernel_real R MeasurableSet.univ).comp measurable_snd).mul
      ((measurable_kernel_real' (urnKernel θ ν R n) hA).comp measurable_fst)).sub
        ((measurable_kernel_real R hA).comp measurable_snd))

theorem abs_dropValue_le (hc : IsCanonical R) (hθ : 0 < θ) (A : Set E) {n : ℕ}
    (z : (Fin n → E) × E) : |dropValue θ ν R A z| ≤ (n : ℝ) + 1 := by
  have := isProbabilityMeasure_urnLaw (ν := ν) hc.isFiniteMeasure hθ z.1
  have h1 := urnMass_pos (R := R) hθ z.1
  have h2 : 0 ≤ ((n : ℝ) + 1) / (urnMass θ R z.1 + 1) := div_nonneg (by positivity) (by linarith)
  have h3 := hc.mass_le_one z.2
  have h4 := hc.real_le_one z.2 A
  have h5 : 0 ≤ (R z.2).real Set.univ := measureReal_nonneg
  have h6 : 0 ≤ (R z.2).real A := measureReal_nonneg
  have hP0 : 0 ≤ (urnLaw θ ν R z.1).real A := measureReal_nonneg
  have hP1 : (urnLaw θ ν R z.1).real A ≤ 1 := measureReal_le_one
  have h7 := (mul_le_mul h3 hP1 hP0 zero_le_one).trans (one_mul (1 : ℝ)).le
  have h8 := mul_nonneg h5 hP0
  rw [dropValue, abs_mul, abs_of_nonneg h2]
  refine (mul_le_of_le_one_right h2 ?_).trans (div_le_self (by positivity) (by linarith))
  rw [abs_le]
  constructor <;> linarith

omit [IsProbabilityMeasure μ] in
theorem scaledDrop_eq_value (hc : IsCanonical R) (hθ : 0 < θ) (A : Set E) (n : ℕ) (ω : Ω) :
    scaledDrop θ ν R X A n ω = dropValue θ ν R A (firstObservations X n ω, X n ω) :=
  scaledDrop_eq hc hθ A n ω

 
theorem IsMeasureValuedUrn.ae_condExp_drop_sq (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hA : MeasurableSet A) (n : ℕ) :
    μ[fun ω => scaledDrop θ ν R X A n ω ^ 2 | observedFiltration X hX n] =ᵐ[μ] fun ω =>
      clock θ R X n ω ^ 2 * (activeMass ν R * stepVariance θ ν R X A n ω) := by
  have h1 := h.condExp_draw hc.isFiniteMeasure hθ hX n (G := fun z => dropValue θ ν R A z ^ 2)
    ((measurable_dropValue θ ν R hA n).pow_const 2) (B := ((n : ℝ) + 1) ^ 2) fun z => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_dropValue_le hc hθ A z) 2
  simp only [scaledDrop_eq_value hc hθ]
  filter_upwards [h1, h.ae_integrals hc hθ hX hex hA n] with ω h2 h3
  rw [h2, ← h3.2.2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact mul_pow _ _ 2

 
noncomputable def errorValue (θ : ℝ) (ν : Measure E) (R : Kernel E E) (A : Set E) {n : ℕ}
    (z : (Fin n → E) × E) : ℝ :=
  A.indicator (fun _ => (1 : ℝ)) z.2 - (urnLaw θ ν R z.1).real A + dropValue θ ν R A z

omit [IsProbabilityMeasure ν] in
theorem measurable_errorValue (θ : ℝ) (ν : Measure E) (R : Kernel E E) (hA : MeasurableSet A)
    (n : ℕ) : Measurable (errorValue θ ν R A : (Fin n → E) × E → ℝ) := by
  have h1 : Measurable fun z : (Fin n → E) × E => A.indicator (fun _ => (1 : ℝ)) z.2 :=
    (measurable_const.indicator hA).comp measurable_snd
  have h2 : Measurable fun z : (Fin n → E) × E => (urnLaw θ ν R z.1).real A :=
    (measurable_kernel_real' (urnKernel θ ν R n) hA).comp measurable_fst
  exact (h1.sub h2).add (measurable_dropValue θ ν R hA n)

theorem abs_errorValue_le (hc : IsCanonical R) (hθ : 0 < θ) (A : Set E) {n : ℕ}
    (z : (Fin n → E) × E) : |errorValue θ ν R A z| ≤ (n : ℝ) + 3 := by
  have := isProbabilityMeasure_urnLaw (ν := ν) hc.isFiniteMeasure hθ z.1
  have h1 : |(urnLaw θ ν R z.1).real A| ≤ 1 := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have h2 := abs_dropValue_le (ν := ν) hc hθ A z
  have h3 := abs_indicator_one_le A z.2
  have h4 := abs_add_le (A.indicator (fun _ => (1 : ℝ)) z.2 - (urnLaw θ ν R z.1).real A)
    (dropValue θ ν R A z)
  have h5 := abs_sub (A.indicator (fun _ => (1 : ℝ)) z.2) ((urnLaw θ ν R z.1).real A)
  rw [errorValue]
  linarith

 
theorem IsMeasureValuedUrn.ae_integral_error_sq (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hA : MeasurableSet A) (n : ℕ) : ∀ᵐ ω ∂μ,
      ∫ y, errorValue θ ν R A (firstObservations X n ω, y) ^ 2
        ∂(urnLaw θ ν R (firstObservations X n ω)) =
          predictive θ ν R X A n ω * (1 - predictive θ ν R X A n ω) -
            2 * clock θ R X n ω * stepVariance θ ν R X A n ω +
              clock θ R X n ω ^ 2 * (activeMass ν R * stepVariance θ ν R X A n ω) := by
  filter_upwards [h.ae_integrals hc hθ hX hex hA n] with ω ⟨h3, h4, h5⟩
  have := isProbabilityMeasure_urnLaw (ν := ν) hc.isFiniteMeasure hθ (firstObservations X n ω)
  obtain ⟨P, hP⟩ : ∃ P, P = predictive θ ν R X A n ω := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : E → ℝ, d = fun y => (R y).real Set.univ * P - (R y).real A := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : E → ℝ, i = A.indicator fun _ => (1 : ℝ) := ⟨_, rfl⟩
  have hdm : Measurable d := by
    rw [hd]
    exact ((measurable_kernel_real R MeasurableSet.univ).mul_const _).sub
      (measurable_kernel_real R hA)
  have him : Measurable i := hi ▸ measurable_const.indicator hA
  have hib (y : E) : |i y| ≤ 1 := hi ▸ abs_indicator_one_le A y
  have hdb (y : E) : |d y| ≤ |P| + 1 := by
    rw [hd]
    refine (abs_sub _ _).trans (add_le_add ?_ (abs_kernel_real_le hc A y))
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg P) (abs_kernel_real_le hc _ y)
  have i1 : Integrable i (urnLaw θ ν R (firstObservations X n ω)) := integrable_of_abs_le him hib
  have i2 : Integrable d (urnLaw θ ν R (firstObservations X n ω)) := integrable_of_abs_le hdm hdb
  have i3 : Integrable (fun y => i y * d y) (urnLaw θ ν R (firstObservations X n ω)) :=
    integrable_of_abs_le (him.mul hdm) (b := 1 * (|P| + 1)) fun y => by
      rw [abs_mul]
      exact mul_le_mul (hib y) (hdb y) (abs_nonneg _) zero_le_one
  have i4 : Integrable (fun y => d y ^ 2) (urnLaw θ ν R (firstObservations X n ω)) :=
    integrable_of_abs_le (hdm.pow_const 2) (b := (|P| + 1) ^ 2) fun y => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdb y) 2
  have hii (y : E) : i y * i y = i y := by
    rw [hi]
    by_cases hy : y ∈ A <;> simp [hy]
  have h1 : ∫ y, i y ∂(urnLaw θ ν R (firstObservations X n ω)) = P := by
    rw [hi, hP]
    exact integral_indicator_one hA
  rw [← hP] at h3 h4 h5 ⊢
  have h7 : ∫ y, d y ∂(urnLaw θ ν R (firstObservations X n ω)) = 0 := by
    rw [hd]
    exact h3
  have h8 : ∫ y, i y * d y ∂(urnLaw θ ν R (firstObservations X n ω)) =
      -stepVariance θ ν R X A n ω := by
    rw [hd, hi]
    exact h4
  have h9 : ∫ y, d y ^ 2 ∂(urnLaw θ ν R (firstObservations X n ω)) =
      activeMass ν R * stepVariance θ ν R X A n ω := by
    rw [hd]
    exact h5
  rw [← integral_error_sq i1 i2 i3 i4 hii h1 h7 h8 h9 (clock θ R X n ω)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  rw [hi, hd, hP]
  rfl



theorem IsMeasureValuedUrn.ae_condExp_error_sq (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hA : MeasurableSet A) (n : ℕ) :
    μ[fun ω => (A.indicator (fun _ => (1 : ℝ)) (X n ω) - predictive θ ν R X A n ω +
      scaledDrop θ ν R X A n ω) ^ 2 | observedFiltration X hX n] =ᵐ[μ] fun ω =>
        predictive θ ν R X A n ω * (1 - predictive θ ν R X A n ω) -
          2 * clock θ R X n ω * stepVariance θ ν R X A n ω +
            clock θ R X n ω ^ 2 * (activeMass ν R * stepVariance θ ν R X A n ω) := by
  have h1 := h.condExp_draw hc.isFiniteMeasure hθ hX n (G := fun z => errorValue θ ν R A z ^ 2)
    ((measurable_errorValue θ ν R hA n).pow_const 2) (B := ((n : ℝ) + 3) ^ 2) fun z => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_errorValue_le hc hθ A z) 2
  simp only [scaledDrop_eq_value hc hθ]
  exact h1.trans (h.ae_integral_error_sq hc hθ hX hex hA n)

end CovarianceLoss.MeasureValuedUrn
