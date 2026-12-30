import CovarianceLoss.MeasureValuedUrn.Model




















namespace CovarianceLoss.MeasureValuedUrn

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

section Swap

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace E] {μ : Measure Ω}
  {X : ℕ → Ω → E}

 
theorem swap_law (h : IsExchangeable μ X) (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    μ.map (fun ω => (firstObservations X n ω, X n ω, X (n + 1) ω)) =
      μ.map fun ω => (firstObservations X n ω, X (n + 1) ω, X n ω) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin (n + 2), (a : ℕ) = n := ⟨⟨n, by lia⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin (n + 2), (b : ℕ) = n + 1 := ⟨⟨n + 1, by lia⟩, rfl⟩
  have hi (i : Fin n) : (i : ℕ) < n + 2 := by lia
  have hg : Measurable fun z : Fin (n + 2) → E =>
      ((fun i : Fin n => z ⟨i, hi i⟩ : Fin n → E), z b, z a) :=
    (measurable_pi_iff.2 fun i => measurable_pi_apply _).prodMk
      ((measurable_pi_apply b).prodMk (measurable_pi_apply a))
  have h1 := congrArg (Measure.map fun z : Fin (n + 2) → E =>
      ((fun i : Fin n => z ⟨i, hi i⟩ : Fin n → E), z b, z a)) (h (n + 2) (Equiv.swap a b))
  rw [Measure.map_map hg (measurable_pi_iff.2 fun i => hX _),
    Measure.map_map hg (measurable_pi_iff.2 fun i => hX _)] at h1
  refine Eq.trans (congrArg (fun F => μ.map F) (funext fun ω => ?_)) (h1.trans
    (congrArg (fun F => μ.map F) (funext fun ω => ?_)))
  · refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_)
    · change X i ω = X (Equiv.swap a b ⟨i, hi i⟩) ω
      rw [Equiv.swap_apply_of_ne_of_ne (fun h2 => ?_) fun h2 => ?_]
      · exact absurd (congrArg Fin.val h2) (by rw [ha]; exact i.2.ne)
      · exact absurd (congrArg Fin.val h2) (by rw [hb]; exact (i.2.trans n.lt_succ_self).ne)
    · change X n ω = X (Equiv.swap a b b) ω
      rw [Equiv.swap_apply_right, ha]
    · change X (n + 1) ω = X (Equiv.swap a b a) ω
      rw [Equiv.swap_apply_left, hb]
  · refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change X b ω = X (n + 1) ω
      rw [hb]
    · change X a ω = X n ω
      rw [ha]

variable [IsProbabilityMeasure μ]

 
theorem condExp_swap (h : IsExchangeable μ X) (hX : ∀ n, Measurable (X n)) (n : ℕ)
    {F : E × E → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ z, |F z| ≤ B) :
    μ[fun ω => F (X n ω, X (n + 1) ω) | observedFiltration X hX n] =ᵐ[μ]
      μ[fun ω => F (X (n + 1) ω, X n ω) | observedFiltration X hX n] := by
  have hm := (observedFiltration X hX).le n
  have hZ := measurable_firstObservations hX n
  have hi {i j : ℕ} : Integrable (fun ω => F (X i ω, X j ω)) μ :=
    Integrable.of_bound (hF.comp ((hX i).prodMk (hX j))).aestronglyMeasurable B
      (ae_of_all _ fun ω => hB _)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hi
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
  rintro _ ⟨S, hS, rfl⟩ _
  have hF' : Measurable fun z : (Fin n → E) × E × E => F z.2 := hF.comp measurable_snd
  have h1 (i j : ℕ) : ∫ ω in firstObservations X n ⁻¹' S, F (X i ω, X j ω) ∂μ =
      ∫ z in S ×ˢ Set.univ, F z.2 ∂(μ.map fun ω => (firstObservations X n ω, X i ω, X j ω)) := by
    rw [setIntegral_map (hS.prod MeasurableSet.univ) hF'.aestronglyMeasurable
      (hZ.prodMk ((hX i).prodMk (hX j))).aemeasurable]
    congr 2
    ext ω
    simp
  rw [setIntegral_condExp hm hi ⟨S, hS, rfl⟩, h1, h1, swap_law h hX n]

end Swap

section Identities

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace E] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → E} {θ : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]
  {R : Kernel E E} {A B C : Set E}

 
def zeroSet (R : Kernel E E) : Set E := {x | R x Set.univ = 0}

theorem measurableSet_zeroSet (R : Kernel E E) : MeasurableSet (zeroSet R) :=
  R.measurable_coe MeasurableSet.univ (measurableSet_singleton 0)

theorem kernel_real_of_mem_zeroSet {x : E} (hx : x ∈ zeroSet R) (A : Set E) :
    (R x).real A = 0 := by
  have h1 : R x A = 0 := measure_mono_null (Set.subset_univ A) hx
  rw [measureReal_def, h1, ENNReal.toReal_zero]

theorem IsCanonical.mass_of_notMem (hc : IsCanonical R) {x : E} (hx : x ∉ zeroSet R) :
    (R x).real Set.univ = 1 := by
  rw [measureReal_def, (hc x).resolve_left hx, ENNReal.toReal_one]

 
theorem IsCanonical.mass_eq_sub (hc : IsCanonical R) (x : E) :
    (R x).real Set.univ = 1 - (zeroSet R).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ zeroSet R
  · rw [kernel_real_of_mem_zeroSet hx, Set.indicator_of_mem hx, sub_self]
  · rw [hc.mass_of_notMem hx, Set.indicator_of_notMem hx, sub_zero]

omit [MeasurableSpace E] in
theorem abs_indicator_one_le (A : Set E) (x : E) : |A.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

 
theorem IsMeasureValuedUrn.condExp_next (h : IsMeasureValuedUrn μ X θ ν R)
    (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (n : ℕ)
    {g : E → ℝ} (hg : Measurable g) {b : ℝ} (hb : ∀ y, |g y| ≤ b) :
    μ[fun ω => g (X n ω) | observedFiltration X hX n] =ᵐ[μ]
      fun ω => ∫ y, g y ∂(urnLaw θ ν R (firstObservations X n ω)) :=
  h.condExp_draw hR hθ hX n (hg.comp measurable_snd) fun z => hb z.2

theorem IsMeasureValuedUrn.condExp_indicator (h : IsMeasureValuedUrn μ X θ ν R)
    (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (n : ℕ)
    (hA : MeasurableSet A) :
    μ[fun ω => A.indicator (fun _ => (1 : ℝ)) (X n ω) | observedFiltration X hX n] =ᵐ[μ]
      predictive θ ν R X A n :=
  (h.condExp_next hR hθ hX n (measurable_const.indicator hA) (abs_indicator_one_le A)).trans
    (ae_of_all _ fun _ => integral_indicator_one hA)

omit [IsProbabilityMeasure ν] in
 
theorem urnLaw_zero (hθ : 0 < θ) (x : Fin 0 → E) : urnLaw θ ν R x = ν := by
  rw [urnLaw, urnMass, univ_eq_empty, sum_empty, sum_empty, add_zero, add_zero, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hθ.le), inv_mul_cancel₀ hθ.ne', ENNReal.ofReal_one, one_smul]

omit [IsProbabilityMeasure ν] in
theorem urnMass_zero (x : Fin 0 → E) : urnMass θ R x = θ := by
  rw [urnMass, univ_eq_empty, sum_empty, add_zero]

 
theorem IsMeasureValuedUrn.map_eq (h : IsMeasureValuedUrn μ X θ ν R)
    (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n))
    (hex : IsExchangeable μ X) (n : ℕ) : μ.map (X n) = ν := by
  have h0 : μ.map (X n) = μ.map (X 0) := by
    have h1 := congrArg (Measure.map Prod.snd) (hex.same_law hX 0 n)
    have hZ := measurable_firstObservations hX 0
    rw [Measure.map_map measurable_snd (hZ.prodMk (hX _)),
      Measure.map_map measurable_snd (hZ.prodMk (hX _))] at h1
    rw [zero_add] at h1
    exact h1
  rw [h0]
  refine Measure.ext fun A hA => ?_
  have h1 := h.condExp_indicator hR hθ hX 0 hA
  have h2 : ∫ ω, A.indicator (fun _ => (1 : ℝ)) (X 0 ω) ∂μ = ν.real A := by
    rw [← integral_condExp ((observedFiltration X hX).le 0), integral_congr_ae h1]
    simp only [predictive, urnLaw_zero hθ, integral_const, probReal_univ, one_smul]
  have h3 : ∫ ω, A.indicator (fun _ => (1 : ℝ)) (X 0 ω) ∂μ = (μ.map (X 0)).real A := by
    rw [← integral_map (hX 0).aemeasurable (measurable_const.indicator hA).aestronglyMeasurable]
    exact integral_indicator_one hA
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).2 inferInstance
  exact (measureReal_eq_measureReal_iff).1 (h3.symm.trans h2)

 
theorem IsMeasureValuedUrn.condExp_predictive (h : IsMeasureValuedUrn μ X θ ν R)
    (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n))
    (hex : IsExchangeable μ X) (hA : MeasurableSet A) (n : ℕ) :
    μ[predictive θ ν R X A (n + 1) | observedFiltration X hX n] =ᵐ[μ]
      predictive θ ν R X A n := by
  have hf : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hi (n : ℕ) : Integrable (fun ω => A.indicator (fun _ => (1 : ℝ)) (X n ω)) μ :=
    Integrable.of_bound (hf.comp (hX n)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => abs_indicator_one_le A _)
  have h1 := ((hex.isAdaptedCid hX _ hf).martingale hi).condExp_ae_eq n.le_succ
  exact (condExp_congr_ae (h.condExp_indicator hR hθ hX (n + 1) hA).symm).trans
    (h1.trans (h.condExp_indicator hR hθ hX n hA))

 
theorem integrable_of_abs_le {F : Type*} [MeasurableSpace F] {ρ : Measure F} [IsFiniteMeasure ρ]
    {g : F → ℝ} (hg : Measurable g) {b : ℝ} (hb : ∀ y, |g y| ≤ b) : Integrable g ρ :=
  Integrable.of_bound hg.aestronglyMeasurable b (ae_of_all _ hb)

theorem abs_kernel_real_le (hc : IsCanonical R) (A : Set E) (x : E) : |(R x).real A| ≤ 1 := by
  rw [abs_of_nonneg measureReal_nonneg]
  exact hc.real_le_one x A



theorem IsMeasureValuedUrn.ae_integral_kernel_mass (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hA : MeasurableSet A) (n : ℕ) : ∀ᵐ ω ∂μ,
      ∫ y, (R y).real A ∂(urnLaw θ ν R (firstObservations X n ω)) = predictive θ ν R X A n ω *
        ∫ y, (R y).real Set.univ ∂(urnLaw θ ν R (firstObservations X n ω)) := by
  have hR := hc.isFiniteMeasure
  have hrA := measurable_kernel_real R hA
  have hrE := measurable_kernel_real R MeasurableSet.univ
  have hPm : Measurable fun z : Fin n → E => (urnLaw θ ν R z).real A :=
    measurable_kernel_real' (urnKernel θ ν R n) hA
  have hP0 (z : Fin n → E) : 0 ≤ (urnLaw θ ν R z).real A := measureReal_nonneg
  have hP1 (z : Fin n → E) : (urnLaw θ ν R z).real A ≤ 1 := by
    have := isProbabilityMeasure_urnLaw (ν := ν) hR hθ z
    exact measureReal_le_one
  have h1 := h.condExp_draw hR hθ hX n
    (G := fun z => ((R z.2).real Set.univ * (urnLaw θ ν R z.1).real A - (R z.2).real A) /
      (urnMass θ R z.1 + 1))
    ((((hrE.comp measurable_snd).mul (hPm.comp measurable_fst)).sub
      (hrA.comp measurable_snd)).div (((measurable_urnMass θ R n).comp measurable_fst).add_const 1))
    (B := 1) fun z => by
      have h2 := urnMass_pos (R := R) hθ z.1
      have h3 := hc.mass_le_one z.2
      have h4 := hc.real_le_one z.2 A
      have h5 : 0 ≤ (R z.2).real Set.univ := measureReal_nonneg
      have h6 : 0 ≤ (R z.2).real A := measureReal_nonneg
      rw [abs_div, abs_of_pos (by linarith : 0 < urnMass θ R z.1 + 1), div_le_one (by linarith)]
      have h7 := (mul_le_mul h3 (hP1 z.1) (hP0 z.1) zero_le_one).trans (one_mul (1 : ℝ)).le
      have h8 := mul_nonneg h5 (hP0 z.1)
      rw [abs_le]
      constructor <;> linarith
  have hPn (k : ℕ) : Integrable (predictive θ ν R X A k) μ :=
    integrable_of_abs_le ((measurable_predictive θ ν R hX hA k).mono
      ((observedFiltration X hX).le k) le_rfl) (b := 1) fun ω => by
        rw [abs_of_nonneg (predictive_nonneg A k ω)]
        exact predictive_le_one hR hθ A k ω
  have h2 : μ[fun ω => predictive θ ν R X A n ω - predictive θ ν R X A (n + 1) ω |
      observedFiltration X hX n] =ᵐ[μ] 0 := by
    refine (condExp_sub (hPn n) (hPn (n + 1)) _).trans ?_
    rw [condExp_of_stronglyMeasurable ((observedFiltration X hX).le n)
      (measurable_predictive θ ν R hX hA n).stronglyMeasurable (hPn n)]
    filter_upwards [h.condExp_predictive hR hθ hX hex hA n] with ω hω
    rw [Pi.sub_apply, hω, sub_self, Pi.zero_apply]
  have h3 := (condExp_congr_ae (ae_of_all _ fun ω => (drop_eq (X := X) (ν := ν) hc hθ A n
    ω).symm)).trans h2
  filter_upwards [h1.symm.trans h3] with ω hω
  have := isProbabilityMeasure_urnLaw (ν := ν) hR hθ (firstObservations X n ω)
  have h4 := urnMass_pos (R := R) hθ (firstObservations X n ω)
  rw [integral_div, integral_sub ((integrable_of_abs_le hrE (abs_kernel_real_le hc _)).mul_const _)
    (integrable_of_abs_le hrA (abs_kernel_real_le hc _)), integral_mul_const, Pi.zero_apply,
    div_eq_zero_iff, or_iff_left (by linarith)] at hω
  rw [predictive]
  linarith

 
noncomputable def nextValue (θ : ℝ) (ν : Measure E) (R : Kernel E E) (C : Set E) {n : ℕ}
    (z : Fin n → E) (y : E) : ℝ :=
  ((urnLaw θ ν R z).real C * urnMass θ R z + (R y).real C) /
    (urnMass θ R z + (R y).real Set.univ)

theorem predictive_succ_eq (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (C : Set E) (n : ℕ)
    (ω : Ω) : predictive θ ν R X C (n + 1) ω =
      nextValue θ ν R C (firstObservations X n ω) (X n ω) :=
  predictive_succ hR hθ C n ω

theorem abs_nextValue_le (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (C : Set E) {n : ℕ}
    (z : Fin n → E) (y : E) : |nextValue θ ν R C z y| ≤ 1 := by
  have := isProbabilityMeasure_urnLaw (ν := ν) hR hθ z
  have h1 := urnMass_pos (R := R) hθ z
  have h2 : (0 : ℝ) ≤ (R y).real C := measureReal_nonneg
  have h3 : (R y).real C ≤ (R y).real Set.univ := measureReal_mono (Set.subset_univ C)
  have h4 : (0 : ℝ) ≤ (urnLaw θ ν R z).real C := measureReal_nonneg
  have h5 : (urnLaw θ ν R z).real C * urnMass θ R z ≤ urnMass θ R z :=
    mul_le_of_le_one_left h1.le measureReal_le_one
  have h6 := mul_nonneg h4 h1.le
  rw [nextValue, abs_div, abs_of_nonneg (by linarith), abs_of_pos (by linarith),
    div_le_one (by linarith)]
  linarith

omit [IsProbabilityMeasure ν] in
theorem measurable_nextValue (θ : ℝ) (ν : Measure E) (R : Kernel E E) (hC : MeasurableSet C)
    (n : ℕ) : Measurable fun z : (Fin n → E) × E => nextValue θ ν R C z.1 z.2 :=
  ((((measurable_kernel_real' (urnKernel θ ν R n) hC).comp measurable_fst).mul
    ((measurable_urnMass θ R n).comp measurable_fst)).add
      ((measurable_kernel_real R hC).comp measurable_snd)).div
        (((measurable_urnMass θ R n).comp measurable_fst).add
          ((measurable_kernel_real R MeasurableSet.univ).comp measurable_snd))

 
theorem IsMeasureValuedUrn.condExp_two_draws (h : IsMeasureValuedUrn μ X θ ν R)
    (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n))
    (hB : MeasurableSet B) (hC : MeasurableSet C) (n : ℕ) :
    μ[fun ω => B.indicator (fun _ => (1 : ℝ)) (X n ω) *
      C.indicator (fun _ => (1 : ℝ)) (X (n + 1) ω) | observedFiltration X hX n] =ᵐ[μ]
        fun ω => ∫ y, B.indicator (fun _ => (1 : ℝ)) y *
          nextValue θ ν R C (firstObservations X n ω) y
            ∂(urnLaw θ ν R (firstObservations X n ω)) := by
  have hBm : Measurable (B.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hB
  have hCm : Measurable (C.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hC
  have hprod {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (one_mul (1 : ℝ)).le
  have h1 := h.condExp_draw hR hθ hX (n + 1)
    (G := fun z => B.indicator (fun _ => (1 : ℝ)) (z.1 (Fin.last n)) *
      C.indicator (fun _ => (1 : ℝ)) z.2)
    ((hBm.comp ((measurable_pi_apply (Fin.last n)).comp measurable_fst)).mul
      (hCm.comp measurable_snd)) (B := 1) fun z =>
        hprod (abs_indicator_one_le B _) (abs_indicator_one_le C _)
  have h2 := h.condExp_draw hR hθ hX n
    (G := fun z => B.indicator (fun _ => (1 : ℝ)) z.2 * nextValue θ ν R C z.1 z.2)
    ((hBm.comp measurable_snd).mul (measurable_nextValue θ ν R hC n)) (B := 1) fun z =>
      hprod (abs_indicator_one_le B _) (abs_nextValue_le hR hθ C _ _)
  refine (condExp_condExp_of_le ((observedFiltration X hX).mono n.le_succ)
    ((observedFiltration X hX).le (n + 1))).symm.trans ((condExp_congr_ae ?_).trans h2)
  refine h1.trans (ae_of_all _ fun ω => ?_)
  simp only [integral_const_mul]
  rw [← predictive_succ_eq hR hθ C n ω]
  exact congrArg _ (integral_indicator_one hC)

 
theorem IsMeasureValuedUrn.ae_swap (h : IsMeasureValuedUrn μ X θ ν R)
    (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n))
    (hex : IsExchangeable μ X) (hB : MeasurableSet B) (hC : MeasurableSet C) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∫ y, B.indicator (fun _ => (1 : ℝ)) y *
        nextValue θ ν R C (firstObservations X n ω) y ∂(urnLaw θ ν R (firstObservations X n ω)) =
      ∫ y, C.indicator (fun _ => (1 : ℝ)) y *
        nextValue θ ν R B (firstObservations X n ω) y
          ∂(urnLaw θ ν R (firstObservations X n ω)) := by
  have hBm : Measurable (B.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hB
  have hCm : Measurable (C.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hC
  have h1 := condExp_swap hex hX n (F := fun z => B.indicator (fun _ => (1 : ℝ)) z.1 *
    C.indicator (fun _ => (1 : ℝ)) z.2) ((hBm.comp measurable_fst).mul (hCm.comp measurable_snd))
    (B := 1) fun z => by
      rw [abs_mul]
      exact (mul_le_mul (abs_indicator_one_le B _) (abs_indicator_one_le C _) (abs_nonneg _)
        zero_le_one).trans (one_mul (1 : ℝ)).le
  have h2 := h.condExp_two_draws hR hθ hX hB hC n
  have h3 := h.condExp_two_draws hR hθ hX hC hB n
  have h4 : (fun ω => B.indicator (fun _ => (1 : ℝ)) (X (n + 1) ω) *
      C.indicator (fun _ => (1 : ℝ)) (X n ω)) = fun ω =>
        C.indicator (fun _ => (1 : ℝ)) (X n ω) * B.indicator (fun _ => (1 : ℝ)) (X (n + 1) ω) :=
    funext fun ω => mul_comm _ _
  rw [h4] at h1
  exact h2.symm.trans (h1.trans h3)



theorem IsMeasureValuedUrn.ae_kernel_null (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hB : MeasurableSet B) (hBZ : B ⊆ zeroSet R) :
    ∀ᵐ x ∂ν, (R x).real B = (R x).real Set.univ * ν.real B := by
  have hR := hc.isFiniteMeasure
  have hrB := measurable_kernel_real R hB
  have hrE := measurable_kernel_real R MeasurableSet.univ
  have hiB : Integrable (fun x => (R x).real B) ν :=
    integrable_of_abs_le hrB (abs_kernel_real_le hc B)
  have hiE : Integrable (fun x => (R x).real Set.univ * ν.real B) ν :=
    (integrable_of_abs_le hrE (abs_kernel_real_le hc _)).mul_const _
  have key {C : Set E} (hC : MeasurableSet C) (hCZ : Disjoint C (zeroSet R)) :
      ∫ y in C, (R y).real B ∂ν = ν.real B * ν.real C := by
    obtain ⟨ω, hω⟩ := (h.ae_swap hR hθ hX hex hB hC 0).exists
    rw [urnLaw_zero hθ] at hω
    have e1 (y : E) : B.indicator (fun _ => (1 : ℝ)) y *
        nextValue θ ν R C (firstObservations X 0 ω) y =
          B.indicator (fun _ => (1 : ℝ)) y * ν.real C := by
      by_cases hy : y ∈ B
      · rw [nextValue, urnLaw_zero hθ, urnMass_zero, kernel_real_of_mem_zeroSet (hBZ hy),
          kernel_real_of_mem_zeroSet (hBZ hy), add_zero, add_zero, mul_div_cancel_right₀ _ hθ.ne']
      · rw [Set.indicator_of_notMem hy, zero_mul, zero_mul]
    have e2 (y : E) : C.indicator (fun _ => (1 : ℝ)) y *
        nextValue θ ν R B (firstObservations X 0 ω) y =
          (C.indicator (fun _ => (1 : ℝ)) y * (ν.real B * θ) +
            C.indicator (fun y => (R y).real B) y) / (θ + 1) := by
      by_cases hy : y ∈ C
      · rw [nextValue, urnLaw_zero hθ, urnMass_zero,
          hc.mass_of_notMem (Set.disjoint_left.1 hCZ hy), Set.indicator_of_mem hy,
          Set.indicator_of_mem hy, one_mul, one_mul]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul, zero_mul, add_zero,
          zero_div]
    have hi1 (A : Set E) (hA : MeasurableSet A) :
        Integrable (A.indicator fun _ => (1 : ℝ)) ν :=
      (integrable_const _).indicator hA
    have hm1 (A : Set E) (hA : MeasurableSet A) :
        ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂ν = ν.real A := integral_indicator_one hA
    simp only [e1, e2] at hω
    rw [integral_mul_const, hm1 B hB, integral_div, integral_add ((hi1 C hC).mul_const _)
      (hiB.indicator hC), integral_mul_const, hm1 C hC, integral_indicator hC,
      eq_div_iff (by linarith)] at hω
    linarith
  refine hiB.ae_eq_of_forall_setIntegral_eq _ _ hiE fun C hC _ => ?_
  have hZ := measurableSet_zeroSet R
  have hs {g : E → ℝ} (hg : Integrable g ν) (hg0 : ∀ x ∈ zeroSet R, g x = 0) :
      ∫ y in C, g y ∂ν = ∫ y in C \ zeroSet R, g y ∂ν := by
    rw [← integral_inter_add_sdiff (s := C) (t := zeroSet R) hZ hg.integrableOn,
      setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x ∈ C ∩ zeroSet R) => hg0 x hx.2, zero_add]
  rw [hs hiB fun x hx => kernel_real_of_mem_zeroSet hx B,
    hs hiE fun x hx => by rw [kernel_real_of_mem_zeroSet hx, zero_mul],
    key (hC.diff hZ) Set.disjoint_sdiff_left]
  rw [setIntegral_congr_fun (g := fun _ => ν.real B) (hC.diff hZ) fun x hx => by
    change (R x).real Set.univ * ν.real B = ν.real B
    rw [hc.mass_of_notMem hx.2, one_mul], setIntegral_const, smul_eq_mul, mul_comm]

 
noncomputable def activeMass (ν : Measure E) (R : Kernel E E) : ℝ := ν.real (zeroSet R)ᶜ

theorem activeMass_eq (ν : Measure E) [IsProbabilityMeasure ν] (R : Kernel E E) :
    activeMass ν R = 1 - ν.real (zeroSet R) :=
  probReal_compl_eq_one_sub (measurableSet_zeroSet R)

theorem activeMass_nonneg (ν : Measure E) (R : Kernel E E) : 0 ≤ activeMass ν R :=
  measureReal_nonneg

theorem activeMass_le_one (ν : Measure E) [IsProbabilityMeasure ν] (R : Kernel E E) :
    activeMass ν R ≤ 1 := measureReal_le_one

 
theorem IsMeasureValuedUrn.ae_all_observations (h : IsMeasureValuedUrn μ X θ ν R)
    (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n))
    (hex : IsExchangeable μ X) {q : E → Prop} (hq : ∀ᵐ x ∂ν, q x) : ∀ᵐ ω ∂μ, ∀ i, q (X i ω) :=
  ae_all_iff.2 fun i => ae_of_ae_map (hX i).aemeasurable (by rwa [h.map_eq hR hθ hX hex i])



theorem IsMeasureValuedUrn.ae_predictive_null (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hB : MeasurableSet B) (hBZ : B ⊆ zeroSet R) :
    ∀ᵐ ω ∂μ, ∀ n, predictive θ ν R X B n ω = ν.real B := by
  have hR := hc.isFiniteMeasure
  filter_upwards [h.ae_all_observations hR hθ hX hex
    (h.ae_kernel_null hc hθ hX hex hB hBZ)] with ω hω n
  have h2 := urnMass_pos (R := R) hθ (firstObservations X n ω)
  rw [urnMass_firstObservations] at h2
  rw [predictive_eq hR hθ, sum_congr rfl fun i _ => hω i, ← sum_mul, ← add_mul, mul_comm _
    (ν.real B), mul_div_assoc, div_self h2.ne', mul_one]

 
theorem IsMeasureValuedUrn.ae_integral_mass (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X) :
    ∀ᵐ ω ∂μ, ∀ n, ∫ y, (R y).real Set.univ ∂(urnLaw θ ν R (firstObservations X n ω)) =
      activeMass ν R := by
  have hZ := measurableSet_zeroSet R
  filter_upwards [h.ae_predictive_null hc hθ hX hex hZ subset_rfl] with ω hω n
  have := isProbabilityMeasure_urnLaw (ν := ν) hc.isFiniteMeasure hθ (firstObservations X n ω)
  have h1 : ∫ y, (zeroSet R).indicator (fun _ => (1 : ℝ)) y
      ∂(urnLaw θ ν R (firstObservations X n ω)) = ν.real (zeroSet R) :=
    (integral_indicator_one hZ).trans (hω n)
  simp only [hc.mass_eq_sub]
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator hZ), h1, integral_const,
    probReal_univ, one_smul, activeMass_eq]

 
theorem IsMeasureValuedUrn.ae_integral_kernel (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hA : MeasurableSet A) : ∀ᵐ ω ∂μ, ∀ n,
      ∫ y, (R y).real A ∂(urnLaw θ ν R (firstObservations X n ω)) =
        activeMass ν R * predictive θ ν R X A n ω := by
  filter_upwards [h.ae_integral_mass hc hθ hX hex,
    ae_all_iff.2 fun n => h.ae_integral_kernel_mass hc hθ hX hex hA n] with ω h1 h2 n
  rw [h2 n, h1 n, mul_comm]

 
theorem IsMeasureValuedUrn.ae_kernel_comp (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hA : MeasurableSet A) :
    ∀ᵐ x ∂ν, ∫ y, (R y).real A ∂(R x) = activeMass ν R * (R x).real A := by
  have hR := hc.isFiniteMeasure
  have hrA := measurable_kernel_real R hA
  have hm : MeasurableSet {x | ∫ y, (R y).real A ∂(R x) = activeMass ν R * (R x).real A} := by
    have := hc.isFiniteKernel
    exact measurableSet_eq_fun hrA.stronglyMeasurable.integral_kernel.measurable
      (hrA.const_mul _)
  have h1 : ∀ᵐ ω ∂μ, ∫ y, (R y).real A ∂(R (X 0 ω)) = activeMass ν R * (R (X 0 ω)).real A := by
    filter_upwards [h.ae_integral_kernel hc hθ hX hex hA] with ω hω
    have h2 := urnMass_pos (R := R) hθ (firstObservations X 1 ω)
    have e0 := hω 0
    have e1 := hω 1
    rw [urnLaw_zero hθ, predictive, urnLaw_zero hθ] at e0
    rw [integral_urnLaw hR hθ _ hrA (abs_kernel_real_le hc A), predictive, urnLaw_real hR hθ,
      Fin.sum_univ_one, Fin.sum_univ_one, e0, mul_div_assoc', div_left_inj₀ h2.ne'] at e1
    change θ * (activeMass ν R * ν.real A) + ∫ y, (R y).real A ∂(R (X 0 ω)) =
      activeMass ν R * (θ * ν.real A + (R (X 0 ω)).real A) at e1
    linarith
  have h2 := (ae_map_iff (hX 0).aemeasurable hm).2 h1
  rwa [h.map_eq hR hθ hX hex 0] at h2

 
theorem integral_indicator_mul_next (hc : IsCanonical R) {κ : Measure E} [IsProbabilityMeasure κ]
    (c m : ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) (hBZ : Disjoint B (zeroSet R)) :
    ∫ y, B.indicator (fun _ => (1 : ℝ)) y *
      ((c * m + (R y).real C) / (m + (R y).real Set.univ)) ∂κ =
        (κ.real B * (c * m) + ∫ y in B, (R y).real C ∂κ) / (m + 1) := by
  have e1 (y : E) : B.indicator (fun _ => (1 : ℝ)) y *
      ((c * m + (R y).real C) / (m + (R y).real Set.univ)) =
        (B.indicator (fun _ => (1 : ℝ)) y * (c * m) +
          B.indicator (fun y => (R y).real C) y) / (m + 1) := by
    by_cases hy : y ∈ B
    · rw [hc.mass_of_notMem (Set.disjoint_left.1 hBZ hy), Set.indicator_of_mem hy,
        Set.indicator_of_mem hy, one_mul, one_mul]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul, zero_mul, add_zero,
        zero_div]
  have hi : Integrable (fun y => (R y).real C) κ :=
    integrable_of_abs_le (measurable_kernel_real R hC) (abs_kernel_real_le hc C)
  have h0 : Integrable (B.indicator fun _ => (1 : ℝ)) κ := (integrable_const _).indicator hB
  have h1 : ∫ y, B.indicator (fun _ => (1 : ℝ)) y ∂κ = κ.real B := integral_indicator_one hB
  simp only [e1]
  rw [integral_div, integral_add (h0.mul_const _) (hi.indicator hB), integral_mul_const, h1,
    integral_indicator hB]



theorem IsMeasureValuedUrn.ae_symmetric (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hBZ : Disjoint B (zeroSet R))
    (hCZ : Disjoint C (zeroSet R)) (n : ℕ) : ∀ᵐ ω ∂μ,
      ∫ y in B, (R y).real C ∂(urnLaw θ ν R (firstObservations X n ω)) =
        ∫ y in C, (R y).real B ∂(urnLaw θ ν R (firstObservations X n ω)) := by
  have hR := hc.isFiniteMeasure
  filter_upwards [h.ae_swap hR hθ hX hex hB hC n] with ω hω
  have := isProbabilityMeasure_urnLaw (ν := ν) hR hθ (firstObservations X n ω)
  have hm := urnMass_pos (R := R) hθ (firstObservations X n ω)
  have h1 := (integral_indicator_mul_next hc _ _ hB hC hBZ).symm.trans
    (hω.trans (integral_indicator_mul_next hc _ _ hC hB hCZ))
  rw [div_left_inj₀ (by linarith)] at h1
  have h2 := mul_left_comm ((urnLaw θ ν R (firstObservations X n ω)).real B)
    ((urnLaw θ ν R (firstObservations X n ω)).real C) (urnMass θ R (firstObservations X n ω))
  linarith



theorem condExp_congr_of_setIntegral (hX : ∀ n, Measurable (X n)) (n : ℕ) {F G : Ω → ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ) (h : ∀ S : Set (Fin n → E), MeasurableSet S →
      ∫ ω in firstObservations X n ⁻¹' S, F ω ∂μ = ∫ ω in firstObservations X n ⁻¹' S, G ω ∂μ) :
    μ[F | observedFiltration X hX n] =ᵐ[μ] μ[G | observedFiltration X hX n] := by
  have hm := (observedFiltration X hX).le n
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hG
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
  rintro _ ⟨S, hS, rfl⟩ _
  rw [setIntegral_condExp hm hF ⟨S, hS, rfl⟩, h S hS]

end Identities

section Symmetric

variable {E : Type*} [MeasurableSpace E] {R : Kernel E E} {ρ : Measure E} [IsFiniteMeasure ρ]



theorem integral_swap_of_symmetric [IsFiniteKernel R] {S : Set E} (hS : MeasurableSet S)
    (h : ∀ B C, MeasurableSet B → MeasurableSet C → B ⊆ S → C ⊆ S →
      ∫ y in B, (R y).real C ∂ρ = ∫ y in C, (R y).real B ∂ρ) {g : E × E → ℝ} (hg : Measurable g)
    (h0 : ∀ z, z ∉ S ×ˢ S → g z = 0) :
    ∫ z, g z.swap ∂(ρ ⊗ₘ R) = ∫ z, g z ∂(ρ ⊗ₘ R) := by
  have h' (B C : Set E) (hB : MeasurableSet B) (hC : MeasurableSet C) (hBS : B ⊆ S) (hCS : C ⊆ S) :
      ∫⁻ y in B, R y C ∂ρ = ∫⁻ y in C, R y B ∂ρ := by
    have h1 {B C : Set E} (hC : MeasurableSet C) :
        ∫⁻ y in B, R y C ∂ρ = ENNReal.ofReal (∫ y in B, (R y).real C ∂ρ) := by
      have hi : Integrable (fun y => (R y).real C) (ρ.restrict B) :=
        Integrable.of_bound (measurable_kernel_real R hC).aestronglyMeasurable
          (Kernel.bound R).toReal (ae_of_all _ fun y => by
            rw [Real.norm_of_nonneg measureReal_nonneg]
            exact ENNReal.toReal_mono (Kernel.bound_ne_top R) (Kernel.measure_le_bound R y C))
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => measureReal_nonneg)]
      exact lintegral_congr fun y => (ofReal_measureReal (measure_ne_top _ _)).symm
    rw [h1 hC, h1 hB, h B C hB hC hBS hCS]
  obtain ⟨η, hη⟩ : ∃ η, η = (ρ ⊗ₘ R).restrict (S ×ˢ S) := ⟨_, rfl⟩
  have hηf : IsFiniteMeasure η := by rw [hη]; infer_instance
  have hswap : η.map Prod.swap = η := by
    refine Measure.ext_prod fun {B C} hB hC => ?_
    rw [Measure.map_apply measurable_swap (hB.prod hC), Set.preimage_swap_prod, hη,
      Measure.restrict_apply (hC.prod hB), Measure.restrict_apply (hB.prod hC),
      Set.prod_inter_prod, Set.prod_inter_prod,
      Measure.compProd_apply_prod (hC.inter hS) (hB.inter hS),
      Measure.compProd_apply_prod (hB.inter hS) (hC.inter hS)]
    exact h' _ _ (hC.inter hS) (hB.inter hS) Set.inter_subset_right Set.inter_subset_right
  have h1 {f : E × E → ℝ} (hf : ∀ z, z ∉ S ×ˢ S → f z = 0) :
      ∫ z, f z ∂(ρ ⊗ₘ R) = ∫ z, f z ∂η := by
    rw [hη, setIntegral_eq_integral_of_forall_compl_eq_zero hf]
  rw [h1 h0, h1 (f := fun z => g z.swap) fun z hz => h0 _ fun h2 => hz ⟨h2.2, h2.1⟩]
  conv_rhs => rw [← hswap]
  rw [integral_map measurable_swap.aemeasurable hg.aestronglyMeasurable]




theorem integral_sq_of_symmetric (hc : IsCanonical R) {p : ℝ} {A : Set E} (hA : MeasurableSet A)
    (hAZ : Disjoint A (zeroSet R)) (h : ∀ B C, MeasurableSet B → MeasurableSet C →
      B ⊆ (zeroSet R)ᶜ → C ⊆ (zeroSet R)ᶜ →
        ∫ y in B, (R y).real C ∂ρ = ∫ y in C, (R y).real B ∂ρ)
    (hp : ∀ᵐ y ∂ρ, ∫ z, (R z).real A ∂(R y) = p * (R y).real A) :
    ∫ y, (R y).real A ^ 2 ∂ρ = p * ∫ y in A, (R y).real A ∂ρ := by
  have := hc.isFiniteKernel
  have hr := measurable_kernel_real R hA
  have hAm : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hg : Measurable fun z : E × E => (R z.1).real A * A.indicator (fun _ => (1 : ℝ)) z.2 :=
    (hr.comp measurable_fst).mul (hAm.comp measurable_snd)
  have hgb (z : E × E) : |(R z.1).real A * A.indicator (fun _ => (1 : ℝ)) z.2| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_kernel_real_le hc A _) (abs_indicator_one_le A _) (abs_nonneg _)
      zero_le_one).trans (one_mul (1 : ℝ)).le
  have h1 := integral_swap_of_symmetric (measurableSet_zeroSet R).compl h hg fun z hz => by
    by_cases h2 : z.1 ∈ zeroSet R
    · rw [kernel_real_of_mem_zeroSet h2, zero_mul]
    · have h3 : z.2 ∉ A := fun h3 => hz ⟨h2, Set.disjoint_left.1 hAZ h3⟩
      rw [Set.indicator_of_notMem h3, mul_zero]
  have hi : Integrable (fun z : E × E => (R z.swap.1).real A *
      A.indicator (fun _ => (1 : ℝ)) z.swap.2) (ρ ⊗ₘ R) :=
    integrable_of_abs_le (hg.comp measurable_swap) fun z => hgb z.swap
  rw [Measure.integral_compProd hi, Measure.integral_compProd (integrable_of_abs_le hg hgb)] at h1
  simp only [Prod.fst_swap, Prod.snd_swap, integral_const_mul, integral_mul_const] at h1
  have h2 (y : E) : ∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂(R y) = (R y).real A :=
    integral_indicator_one hA
  simp only [h2] at h1
  simp only [sq]
  rw [← h1, ← integral_const_mul, ← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [hp] with y hy
  by_cases hyA : y ∈ A
  · rw [Set.indicator_of_mem hyA, Set.indicator_of_mem hyA, hy, mul_one]
  · rw [Set.indicator_of_notMem hyA, Set.indicator_of_notMem hyA, mul_zero]

end Symmetric

section Square

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace E] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → E} {θ : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]
  {R : Kernel E E} {A : Set E}

 
theorem IsMeasureValuedUrn.ae_integral_congr (h : IsMeasureValuedUrn μ X θ ν R)
    (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n))
    (hex : IsExchangeable μ X) {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g) {b c : ℝ}
    (hb : ∀ y, |f y| ≤ b) (hc : ∀ y, |g y| ≤ c) (hfg : ∀ᵐ x ∂ν, f x = g x) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∫ y, f y ∂(urnLaw θ ν R (firstObservations X n ω)) =
      ∫ y, g y ∂(urnLaw θ ν R (firstObservations X n ω)) := by
  refine (h.condExp_next hR hθ hX n hf hb).symm.trans ((condExp_congr_ae ?_).trans
    (h.condExp_next hR hθ hX n hg hc))
  exact (h.ae_all_observations hR hθ hX hex hfg).mono fun ω hω => hω n



theorem IsMeasureValuedUrn.ae_integral_sq_outside (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hA : MeasurableSet A) (hAZ : Disjoint A (zeroSet R)) (n : ℕ) : ∀ᵐ ω ∂μ,
      ∫ y, (R y).real A ^ 2 ∂(urnLaw θ ν R (firstObservations X n ω)) = activeMass ν R *
        ∫ y in A, (R y).real A ∂(urnLaw θ ν R (firstObservations X n ω)) := by
  have hR := hc.isFiniteMeasure
  have hZ := measurable_firstObservations hX n
  have hm := (observedFiltration X hX).le n
  have hb {B C : Set E} (y : E) : |B.indicator (fun y => (R y).real C) y| ≤ 1 := by
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      exact abs_kernel_real_le hc C y
    · rw [Set.indicator_of_notMem hy, abs_zero]
      exact zero_le_one
  have hms {B C : Set E} (hB : MeasurableSet B) (hC : MeasurableSet C) :
      Measurable (B.indicator fun y => (R y).real C) := (measurable_kernel_real R hC).indicator hB
  have hsq (y : E) : |(R y).real A ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_kernel_real_le hc A y)
  have hsqm : Measurable fun y => (R y).real A ^ 2 := (measurable_kernel_real R hA).pow_const 2
  have hi {g : E → ℝ} (hg : Measurable g) {b : ℝ} (hgb : ∀ y, |g y| ≤ b) :
      Integrable (fun ω => g (X n ω)) μ := integrable_of_abs_le (hg.comp (hX n)) fun ω => hgb _
  have key : μ[fun ω => (R (X n ω)).real A ^ 2 | observedFiltration X hX n] =ᵐ[μ]
      μ[fun ω => activeMass ν R * A.indicator (fun y => (R y).real A) (X n ω) |
        observedFiltration X hX n] := by
    refine condExp_congr_of_setIntegral hX n (hi hsqm hsq) ((hi (hms hA hA) hb).const_mul _)
      fun S hS => ?_
    have hS' := hZ hS
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (μ.restrict (firstObservations X n ⁻¹' S)).map (X n) := ⟨_, rfl⟩
    have hρf : IsFiniteMeasure ρ := by
      rw [hρ]
      infer_instance
    have hint {g : E → ℝ} (hg : Measurable g) :
        ∫ ω in firstObservations X n ⁻¹' S, g (X n ω) ∂μ = ∫ y, g y ∂ρ := by
      rw [hρ, integral_map (hX n).aemeasurable hg.aestronglyMeasurable]
    have hac : ρ ≪ ν := by
      rw [← h.map_eq hR hθ hX hex n, hρ]
      exact Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self (hX n))
    have hsym (B C : Set E) (hB : MeasurableSet B) (hC : MeasurableSet C)
        (hBS : B ⊆ (zeroSet R)ᶜ) (hCS : C ⊆ (zeroSet R)ᶜ) :
        ∫ y in B, (R y).real C ∂ρ = ∫ y in C, (R y).real B ∂ρ := by
      have h1 := h.ae_symmetric hc hθ hX hex hB hC (Set.disjoint_left.2 hBS)
        (Set.disjoint_left.2 hCS) n
      have h2 {B C : Set E} (hB : MeasurableSet B) (hC : MeasurableSet C) :
          ∫ y in B, (R y).real C ∂ρ = ∫ ω in firstObservations X n ⁻¹' S,
            ∫ y in B, (R y).real C ∂(urnLaw θ ν R (firstObservations X n ω)) ∂μ := by
        rw [← integral_indicator hB, ← hint (hms hB hC),
          ← setIntegral_condExp hm (hi (hms hB hC) hb) ⟨S, hS, rfl⟩]
        refine setIntegral_congr_ae hS' ?_
        filter_upwards [h.condExp_next hR hθ hX n (hms hB hC) hb] with ω hω _
        rw [hω, integral_indicator hB]
      rw [h2 hB hC, h2 hC hB]
      exact setIntegral_congr_ae hS' (h1.mono fun ω hω _ => hω)
    rw [hint hsqm, integral_sq_of_symmetric hc hA hAZ hsym
      (hac.ae_le (h.ae_kernel_comp hc hθ hX hex hA)), integral_const_mul, hint (hms hA hA),
      integral_indicator hA]
  have h3 := h.condExp_next hR hθ hX n ((hms hA hA).const_mul (activeMass ν R))
    (b := |activeMass ν R| * 1) fun y => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)
  filter_upwards [(h.condExp_next hR hθ hX n hsqm hsq).symm.trans (key.trans h3)] with ω hω
  rw [hω, integral_const_mul, integral_indicator hA]

omit [IsProbabilityMeasure μ] in
theorem predictive_eq_add_of_diff (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (A : Set E)
    {B : Set E} (hB : MeasurableSet B) (n : ℕ) (ω : Ω) : predictive θ ν R X A n ω =
      predictive θ ν R X (A \ B) n ω + predictive θ ν R X (A ∩ B) n ω := by
  have := isProbabilityMeasure_urnLaw (ν := ν) hR hθ (firstObservations X n ω)
  exact (measureReal_sdiff_add_inter hB).symm



theorem IsMeasureValuedUrn.ae_integral_kernel_sq (h : IsMeasureValuedUrn μ X θ ν R)
    (hc : IsCanonical R) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (hex : IsExchangeable μ X)
    (hA : MeasurableSet A) (n : ℕ) : ∀ᵐ ω ∂μ,
      ∫ y, (R y).real A ^ 2 ∂(urnLaw θ ν R (firstObservations X n ω)) = activeMass ν R *
        (∫ y in A, (R y).real A ∂(urnLaw θ ν R (firstObservations X n ω)) +
          predictive θ ν R X A n ω * ν.real (A ∩ zeroSet R)) := by
  have hR := hc.isFiniteMeasure
  have hZ := measurableSet_zeroSet R
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = A \ zeroSet R := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = A ∩ zeroSet R := ⟨_, rfl⟩
  have h1m : MeasurableSet A₁ := hA₁ ▸ hA.diff hZ
  have h0m : MeasurableSet A₀ := hA₀ ▸ hA.inter hZ
  have hd : Disjoint A₁ (zeroSet R) := hA₁ ▸ Set.disjoint_sdiff_left
  have h0Z : A₀ ⊆ zeroSet R := hA₀ ▸ Set.inter_subset_right
  have hr1 := measurable_kernel_real R h1m
  have hrE := measurable_kernel_real R MeasurableSet.univ
  have hsplit (y : E) : (R y).real A = (R y).real A₁ + (R y).real A₀ := by
    rw [hA₁, hA₀]
    exact (measureReal_sdiff_add_inter hZ).symm
  obtain ⟨c, hcν⟩ : ∃ c, c = ν.real A₀ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hcν ▸ measureReal_nonneg
  have hc1 : c ≤ 1 := hcν ▸ measureReal_le_one
  have h0 := h.ae_kernel_null hc hθ hX hex h0m h0Z
  rw [← hcν] at h0
  have hsqb (y : E) : |(R y).real A ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_kernel_real_le hc A y)
  have hr1b := abs_kernel_real_le hc A₁
  have hrEb := abs_kernel_real_le hc Set.univ
  have hsum {a b x y : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x + y| ≤ a + b :=
    (abs_add_le x y).trans (add_le_add hx hy)
  have hmul {x a : ℝ} (hx : |x| ≤ 1) : |a * x| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) hx
  have hind (y : E) : |A₁.indicator (fun y => (R y).real A₁) y| ≤ 1 := by
    by_cases hy : y ∈ A₁
    · rw [Set.indicator_of_mem hy]
      exact hr1b y
    · rw [Set.indicator_of_notMem hy, abs_zero]
      exact zero_le_one
  have hindA (y : E) : |A.indicator (fun y => (R y).real A) y| ≤ 1 := by
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      exact abs_kernel_real_le hc A y
    · rw [Set.indicator_of_notMem hy, abs_zero]
      exact zero_le_one
  have h1sq (y : E) : |(R y).real A₁ ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hr1b y)
  have e1 : ∀ᵐ y ∂ν, (R y).real A ^ 2 =
      (R y).real A₁ ^ 2 + 2 * c * (R y).real A₁ + c ^ 2 * (R y).real Set.univ := by
    filter_upwards [h0] with y hy
    have h2 := hc.mass_mul y A₁
    have h3 := hc.mass_mul_self y
    rw [hsplit, hy]
    linear_combination 2 * c * h2 + c ^ 2 * h3
  have e2 : ∀ᵐ y ∂ν, A.indicator (fun y => (R y).real A) y =
      A₁.indicator (fun y => (R y).real A₁) y + c * A₁.indicator (fun _ => (1 : ℝ)) y := by
    filter_upwards [h0] with y hy
    by_cases hyZ : y ∈ zeroSet R
    · have h2 : y ∉ A₁ := fun h2 => Set.disjoint_left.1 hd h2 hyZ
      rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2, mul_zero, add_zero]
      by_cases hyA : y ∈ A
      · rw [Set.indicator_of_mem hyA, kernel_real_of_mem_zeroSet hyZ]
      · rw [Set.indicator_of_notMem hyA]
    · by_cases hyA : y ∈ A
      · have h2 : y ∈ A₁ := hA₁ ▸ ⟨hyA, hyZ⟩
        rw [Set.indicator_of_mem hyA, Set.indicator_of_mem h2, Set.indicator_of_mem h2, hsplit, hy,
          hc.mass_of_notMem hyZ, one_mul, mul_one]
      · have h2 : y ∉ A₁ := fun h2 => hyA (hA₁ ▸ h2 : y ∈ A \ zeroSet R).1
        rw [Set.indicator_of_notMem hyA, Set.indicator_of_notMem h2, Set.indicator_of_notMem h2,
          mul_zero, add_zero]
  have hm1 : Measurable (A₁.indicator fun y => (R y).real A₁) := hr1.indicator h1m
  have hm2 : Measurable (A₁.indicator fun _ => (1 : ℝ)) := measurable_const.indicator h1m
  have f1 := h.ae_integral_congr hR hθ hX hex (g := fun y => (R y).real A₁ ^ 2 +
      2 * c * (R y).real A₁ + c ^ 2 * (R y).real Set.univ)
    ((measurable_kernel_real R hA).pow_const 2)
    (((hr1.pow_const 2).add (hr1.const_mul (2 * c))).add (hrE.const_mul (c ^ 2))) hsqb
    (fun y => hsum (hsum (h1sq y) (hmul (hr1b y))) (hmul (hrEb y))) e1 n
  have f2 := h.ae_integral_congr hR hθ hX hex (g := fun y =>
      A₁.indicator (fun y => (R y).real A₁) y + c * A₁.indicator (fun _ => (1 : ℝ)) y)
    ((measurable_kernel_real R hA).indicator hA)
    (hm1.add (hm2.const_mul c)) hindA
    (fun y => hsum (hind y) (hmul (abs_indicator_one_le A₁ y))) e2 n
  filter_upwards [f1, f2, h.ae_integral_sq_outside hc hθ hX hex h1m hd n,
    h.ae_integral_kernel hc hθ hX hex h1m, h.ae_integral_mass hc hθ hX hex,
    h.ae_predictive_null hc hθ hX hex h0m h0Z] with ω g1 g2 g3 g4 g5 g6
  have := isProbabilityMeasure_urnLaw (ν := ν) hR hθ (firstObservations X n ω)
  have g7 := predictive_eq_add_of_diff (X := X) (ν := ν) hR hθ A hZ n ω
  rw [← hA₁, ← hA₀, g6 n, ← hcν] at g7
  have i1 := integrable_of_abs_le (ρ := urnLaw θ ν R (firstObservations X n ω)) hr1 hr1b
  have i2 := integrable_of_abs_le (ρ := urnLaw θ ν R (firstObservations X n ω))
    (hr1.pow_const 2) h1sq
  have i3 := integrable_of_abs_le (ρ := urnLaw θ ν R (firstObservations X n ω)) hrE hrEb
  have i4 := integrable_of_abs_le (ρ := urnLaw θ ν R (firstObservations X n ω)) hm1 hind
  have i5 := integrable_of_abs_le (ρ := urnLaw θ ν R (firstObservations X n ω)) hm2
    (abs_indicator_one_le A₁)
  have g8 : ∫ y, A₁.indicator (fun _ => (1 : ℝ)) y ∂(urnLaw θ ν R (firstObservations X n ω)) =
      predictive θ ν R X A₁ n ω := integral_indicator_one h1m
  have i6 : Integrable (fun y => (R y).real A₁ ^ 2 + 2 * c * (R y).real A₁)
      (urnLaw θ ν R (firstObservations X n ω)) := i2.add (i1.const_mul _)
  rw [integral_add i6 (i3.const_mul _), integral_add i2 (i1.const_mul _),
    integral_const_mul, integral_const_mul, g3, g4 n, g5 n] at g1
  rw [integral_add i4 (i5.const_mul c), integral_const_mul, g8, integral_indicator h1m,
    integral_indicator hA] at g2
  rw [g1, g2, g7, ← hA₀, ← hcν]
  ring

end Square

end CovarianceLoss.MeasureValuedUrn
