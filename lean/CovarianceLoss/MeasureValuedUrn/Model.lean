import CovarianceLoss.ExternalLimit.ConditionalKernel
import CovarianceLoss.GaussianInterval.ExchangeableData
import CovarianceLoss.GaussianInterval.PolishPrediction



















namespace CovarianceLoss.MeasureValuedUrn

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

section Kernel

variable {E : Type*} [MeasurableSpace E]

 
noncomputable def urnMass (θ : ℝ) (R : Kernel E E) {n : ℕ} (x : Fin n → E) : ℝ :=
  θ + ∑ i, (R (x i)).real Set.univ

 
noncomputable def urnLaw (θ : ℝ) (ν : Measure E) (R : Kernel E E) {n : ℕ} (x : Fin n → E) :
    Measure E :=
  ENNReal.ofReal (urnMass θ R x)⁻¹ • (ENNReal.ofReal θ • ν + ∑ i, R (x i))

theorem measurable_kernel_real' {F : Type*} [MeasurableSpace F] (R : Kernel F E) {A : Set E}
    (hA : MeasurableSet A) : Measurable fun x => (R x).real A :=
  (R.measurable_coe hA).ennreal_toReal

theorem measurable_kernel_real (R : Kernel E E) {A : Set E} (hA : MeasurableSet A) :
    Measurable fun x => (R x).real A := measurable_kernel_real' R hA

theorem measurable_urnMass (θ : ℝ) (R : Kernel E E) (n : ℕ) :
    Measurable (urnMass θ R : (Fin n → E) → ℝ) := by
  have h1 (i : Fin n) : Measurable fun x : Fin n → E => (R (x i)).real Set.univ :=
    (measurable_kernel_real R MeasurableSet.univ).comp (measurable_pi_apply i)
  exact measurable_const.add (Finset.measurable_fun_sum univ fun i _ => h1 i)

 
noncomputable def urnKernel (θ : ℝ) (ν : Measure E) (R : Kernel E E) (n : ℕ) :
    Kernel (Fin n → E) E where
  toFun := urnLaw θ ν R
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [urnLaw, smul_apply, add_apply, sum_apply, smul_eq_mul]
    exact ((measurable_urnMass θ R n).inv.ennreal_ofReal).mul (measurable_const.add
      (Finset.measurable_fun_sum _ fun i _ => (R.measurable_coe hA).comp (measurable_pi_apply i)))

theorem urnKernel_apply (θ : ℝ) (ν : Measure E) (R : Kernel E E) (n : ℕ) (x : Fin n → E) :
    urnKernel θ ν R n x = urnLaw θ ν R x := rfl

variable {θ : ℝ} {ν : Measure E} {R : Kernel E E} {n : ℕ}

theorem urnMass_pos (hθ : 0 < θ) (x : Fin n → E) : 0 < urnMass θ R x :=
  add_pos_of_pos_of_nonneg hθ (sum_nonneg fun _ _ => measureReal_nonneg)

theorem urnLaw_real [IsFiniteMeasure ν] (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ)
    (x : Fin n → E) (A : Set E) : (urnLaw θ ν R x).real A =
      (θ * ν.real A + ∑ i, (R (x i)).real A) / urnMass θ R x := by
  have h1 : ∀ i ∈ univ, R (x i) A ≠ ∞ := fun i _ => measure_ne_top _ _
  rw [measureReal_def, urnLaw, smul_apply, add_apply, smul_apply, sum_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.sum_ne_top.2 h1), ENNReal.toReal_mul, ENNReal.toReal_sum h1,
    ENNReal.toReal_ofReal hθ.le, ENNReal.toReal_ofReal (inv_nonneg.2 (urnMass_pos hθ x).le),
    div_eq_inv_mul]
  rfl

theorem isProbabilityMeasure_urnLaw [IsProbabilityMeasure ν] (hR : ∀ x, IsFiniteMeasure (R x))
    (hθ : 0 < θ) (x : Fin n → E) : IsProbabilityMeasure (urnLaw θ ν R x) := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal θ • ν) := ν.smul_finite ENNReal.ofReal_ne_top
  have h2 : IsFiniteMeasure (urnLaw θ ν R x) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have h3 := urnLaw_real (ν := ν) hR hθ x Set.univ
  rw [measureReal_def ν, measure_univ, ENNReal.toReal_one, mul_one, ← urnMass,
    div_self (urnMass_pos hθ x).ne'] at h3
  exact ⟨by rw [← ofReal_measureReal, h3, ENNReal.ofReal_one]⟩

theorem isMarkovKernel_urnKernel [IsProbabilityMeasure ν] (hR : ∀ x, IsFiniteMeasure (R x))
    (hθ : 0 < θ) (n : ℕ) : IsMarkovKernel (urnKernel θ ν R n) :=
  ⟨fun x => isProbabilityMeasure_urnLaw hR hθ x⟩

theorem integral_urnLaw [IsFiniteMeasure ν] (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ)
    (x : Fin n → E) {g : E → ℝ} {B : ℝ} (hg : Measurable g) (hB : ∀ y, |g y| ≤ B) :
    ∫ y, g y ∂(urnLaw θ ν R x) =
      (θ * ∫ y, g y ∂ν + ∑ i, ∫ y, g y ∂(R (x i))) / urnMass θ R x := by
  have h1 (ρ : Measure E) [IsFiniteMeasure ρ] : Integrable g ρ :=
    Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ hB)
  have h0 : IsFiniteMeasure (ENNReal.ofReal θ • ν) := ν.smul_finite ENNReal.ofReal_ne_top
  have h2 : Integrable g (ENNReal.ofReal θ • ν) := h1 _
  rw [urnLaw, integral_smul_measure, integral_add_measure h2
    (integrable_finsetSum_measure.2 fun i _ => h1 _), integral_smul_measure,
    integral_finsetSum_measure fun i _ => h1 _, ENNReal.toReal_ofReal hθ.le,
    ENNReal.toReal_ofReal (inv_nonneg.2 (urnMass_pos hθ x).le), smul_eq_mul, smul_eq_mul,
    div_eq_inv_mul]

 
def IsCanonical (R : Kernel E E) : Prop := ∀ x, R x Set.univ = 0 ∨ R x Set.univ = 1

namespace IsCanonical

theorem isFiniteMeasure (h : IsCanonical R) (x : E) : IsFiniteMeasure (R x) :=
  ⟨by rcases h x with h1 | h1 <;> simp [h1]⟩

theorem isFiniteKernel (h : IsCanonical R) : IsFiniteKernel R :=
  ⟨1, ENNReal.one_lt_top, fun x => by rcases h x with h1 | h1 <;> simp [h1]⟩

theorem mass_eq (h : IsCanonical R) (x : E) :
    (R x).real Set.univ = 0 ∨ (R x).real Set.univ = 1 := by
  rcases h x with h1 | h1 <;> simp [measureReal_def, h1]

theorem real_le_mass (h : IsCanonical R) (x : E) (A : Set E) :
    (R x).real A ≤ (R x).real Set.univ := by
  have := h.isFiniteMeasure x
  exact measureReal_mono (Set.subset_univ A)

theorem mass_le_one (h : IsCanonical R) (x : E) : (R x).real Set.univ ≤ 1 := by
  rcases h.mass_eq x with h1 | h1 <;> simp [h1]

theorem real_le_one (h : IsCanonical R) (x : E) (A : Set E) : (R x).real A ≤ 1 :=
  (h.real_le_mass x A).trans (h.mass_le_one x)

theorem mass_mul_self (h : IsCanonical R) (x : E) :
    (R x).real Set.univ * (R x).real Set.univ = (R x).real Set.univ := by
  rcases h.mass_eq x with h1 | h1 <;> simp [h1]

theorem mass_mul (h : IsCanonical R) (x : E) (A : Set E) :
    (R x).real Set.univ * (R x).real A = (R x).real A := by
  rcases h.mass_eq x with h1 | h1
  · have h2 : (R x).real A = 0 := le_antisymm ((h.real_le_mass x A).trans h1.le) measureReal_nonneg
    rw [h1, h2, zero_mul]
  · rw [h1, one_mul]

end IsCanonical

end Kernel

section Sequence

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace E] {μ : Measure Ω}
  {X : ℕ → Ω → E} {θ : ℝ} {ν : Measure E} {R : Kernel E E}




def IsMeasureValuedUrn (μ : Measure Ω) (X : ℕ → Ω → E) (θ : ℝ) (ν : Measure E) (R : Kernel E E) :
    Prop :=
  ∀ n, HasCondDistrib (X n) (firstObservations X n) (urnKernel θ ν R n) μ

 
noncomputable def predictive (θ : ℝ) (ν : Measure E) (R : Kernel E E) (X : ℕ → Ω → E) (A : Set E)
    (n : ℕ) (ω : Ω) : ℝ :=
  (urnLaw θ ν R (firstObservations X n ω)).real A

theorem urnMass_firstObservations (n : ℕ) (ω : Ω) : urnMass θ R (firstObservations X n ω) =
    θ + ∑ i ∈ range n, (R (X i ω)).real Set.univ := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => (R (X i ω)).real Set.univ) n]
  rfl

theorem predictive_eq [IsFiniteMeasure ν] (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ)
    (A : Set E) (n : ℕ) (ω : Ω) : predictive θ ν R X A n ω =
      (θ * ν.real A + ∑ i ∈ range n, (R (X i ω)).real A) /
        (θ + ∑ i ∈ range n, (R (X i ω)).real Set.univ) := by
  rw [predictive, urnLaw_real hR hθ, urnMass_firstObservations,
    ← Fin.sum_univ_eq_sum_range (fun i => (R (X i ω)).real A) n]
  rfl

 
theorem observedFiltration_apply (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    observedFiltration X hX n = MeasurableSpace.comap (firstObservations X n) inferInstance := rfl

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]



theorem IsMeasureValuedUrn.condExp_draw (h : IsMeasureValuedUrn μ X θ ν R)
    (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (hX : ∀ n, Measurable (X n)) (n : ℕ)
    {G : (Fin n → E) × E → ℝ} (hG : Measurable G) {B : ℝ} (hB : ∀ z, |G z| ≤ B) :
    μ[fun ω => G (firstObservations X n ω, X n ω) | observedFiltration X hX n] =ᵐ[μ]
      fun ω => ∫ y, G (firstObservations X n ω, y) ∂(urnLaw θ ν R (firstObservations X n ω)) := by
  have := isMarkovKernel_urnKernel (ν := ν) hR hθ n
  have hZ := measurable_firstObservations hX n
  exact ExternalLimit.condExp_comp_of_hasCondDistrib (h n) hZ hG.stronglyMeasurable
    (Integrable.of_bound (hG.comp (hZ.prodMk (hX n))).aestronglyMeasurable B
      (ae_of_all _ fun ω => hB _))




theorem isMeasureValuedUrn_iff (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ)
    (hX : ∀ n, Measurable (X n)) : IsMeasureValuedUrn μ X θ ν R ↔ ∀ n A, MeasurableSet A →
      μ[(X n ⁻¹' A).indicator fun _ => (1 : ℝ) | observedFiltration X hX n] =ᵐ[μ] fun ω =>
        (θ * ν.real A + ∑ i ∈ range n, (R (X i ω)).real A) /
          (θ + ∑ i ∈ range n, (R (X i ω)).real Set.univ) := by
  simp only [← predictive_eq hR hθ]
  constructor
  · intro h n A hA
    have h1 := h.condExp_draw hR hθ hX n (G := fun z => A.indicator (fun _ => (1 : ℝ)) z.2)
      ((measurable_const.indicator hA).comp measurable_snd) (B := 1) fun z => by
        by_cases hz : z.2 ∈ A <;> simp [hz]
    refine EventuallyEq.trans (Eventually.of_forall fun ω => rfl) (h1.trans
      (ae_of_all _ fun ω => ?_))
    exact integral_indicator_one hA
  · intro h n
    have := isMarkovKernel_urnKernel (ν := ν) hR hθ n
    exact ExternalLimit.hasCondDistrib_of_condExp_indicator ((observedFiltration X hX).le n)
      (comap_measurable _) (hX n) fun A hA => h n A hA

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
 
theorem urnMass_succ (n : ℕ) (ω : Ω) : urnMass θ R (firstObservations X (n + 1) ω) =
    urnMass θ R (firstObservations X n ω) + (R (X n ω)).real Set.univ := by
  rw [urnMass_firstObservations, urnMass_firstObservations, sum_range_succ, add_assoc]

omit [IsProbabilityMeasure μ] in
 
theorem predictive_succ (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (A : Set E) (n : ℕ)
    (ω : Ω) : predictive θ ν R X A (n + 1) ω =
      (predictive θ ν R X A n ω * urnMass θ R (firstObservations X n ω) + (R (X n ω)).real A) /
        (urnMass θ R (firstObservations X n ω) + (R (X n ω)).real Set.univ) := by
  have h1 := (urnMass_pos (R := R) hθ (firstObservations X n ω)).ne'
  have h2 : predictive θ ν R X A n ω * urnMass θ R (firstObservations X n ω) =
      θ * ν.real A + ∑ i ∈ range n, (R (X i ω)).real A := by
    rw [predictive_eq hR hθ, ← urnMass_firstObservations, div_mul_cancel₀ _ h1]
  rw [predictive_eq hR hθ, ← urnMass_firstObservations, urnMass_succ, h2, sum_range_succ, add_assoc]

omit [IsProbabilityMeasure μ] in



theorem drop_eq (hc : IsCanonical R) (hθ : 0 < θ) (A : Set E) (n : ℕ) (ω : Ω) :
    predictive θ ν R X A n ω - predictive θ ν R X A (n + 1) ω =
      ((R (X n ω)).real Set.univ * predictive θ ν R X A n ω - (R (X n ω)).real A) /
        (urnMass θ R (firstObservations X n ω) + 1) := by
  have h1 := urnMass_pos (R := R) hθ (firstObservations X n ω)
  rw [predictive_succ hc.isFiniteMeasure hθ]
  rcases hc.mass_eq (X n ω) with h2 | h2
  · have h3 : (R (X n ω)).real A = 0 :=
      le_antisymm ((hc.real_le_mass _ A).trans h2.le) measureReal_nonneg
    rw [h2, h3, add_zero, add_zero, mul_div_cancel_right₀ _ h1.ne', sub_self, zero_mul, sub_zero,
      zero_div]
  · rw [h2]
    field_simp
    ring

omit [IsProbabilityMeasure μ] in
theorem measurable_predictive (θ : ℝ) (ν : Measure E) (R : Kernel E E) (hX : ∀ n, Measurable (X n))
    {A : Set E} (hA : MeasurableSet A) (n : ℕ) :
    Measurable[observedFiltration X hX n] (predictive θ ν R X A n) :=
  (measurable_kernel_real' (urnKernel θ ν R n) hA).comp (comap_measurable _)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem predictive_nonneg (A : Set E) (n : ℕ) (ω : Ω) : 0 ≤ predictive θ ν R X A n ω :=
  measureReal_nonneg

omit [IsProbabilityMeasure μ] in
theorem predictive_le_one (hR : ∀ x, IsFiniteMeasure (R x)) (hθ : 0 < θ) (A : Set E) (n : ℕ)
    (ω : Ω) : predictive θ ν R X A n ω ≤ 1 := by
  have := isProbabilityMeasure_urnLaw (ν := ν) hR hθ (firstObservations X n ω)
  exact measureReal_le_one

end Sequence

end CovarianceLoss.MeasureValuedUrn
