import CovarianceLoss.Ferguson.DirichletProcess
import CovarianceLoss.FeatureKernel
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Moments.Covariance



























open MeasureTheory ProbabilityTheory Set Function
open CovarianceLoss.Dirichlet CovarianceLoss.GaussianInterval
open scoped ENNReal

namespace CovarianceLoss.Ferguson

variable {E : Type*} [MeasurableSpace E] {α : Measure E} {μ : Measure (ProbabilityMeasure E)}

 
theorem integral_comp_label {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (m : Measure E) [IsFiniteMeasure m] {c : E → J}
    (hc : Measurable c) (g : J → ℝ) : ∫ x, g (c x) ∂m = ∑ j, g j * m.real (c ⁻¹' {j}) := by
  have h1 : Measurable g := measurable_of_countable g
  have h2 : ∫ y, g (c y) ∂m = ∫ j, g j ∂(m.map c) :=
    (integral_map hc.aemeasurable h1.aestronglyMeasurable).symm
  rw [h2, integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, map_measureReal_apply hc (measurableSet_singleton j), mul_comm]

 
theorem ofReal_real (m : Measure E) [IsFiniteMeasure m] (A : Set E) :
    ENNReal.ofReal (m.real A) = m A :=
  ENNReal.ofReal_toReal (measure_ne_top m A)

 
theorem covariance_eq_sub_of_integrable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {X Y : Ω → ℝ} (hX : Integrable X ρ) (hY : Integrable Y ρ)
    (hXY : Integrable (fun ω => X ω * Y ω) ρ) :
    cov[X, Y; ρ] = ∫ ω, X ω * Y ω ∂ρ - (∫ ω, X ω ∂ρ) * ∫ ω, Y ω ∂ρ := by
  have h1 : ∀ ω, (X ω - ∫ x, X x ∂ρ) * (Y ω - ∫ x, Y x ∂ρ) =
      X ω * Y ω - (∫ x, X x ∂ρ) * Y ω - X ω * (∫ x, Y x ∂ρ) +
        (∫ x, X x ∂ρ) * ∫ x, Y x ∂ρ := fun ω => by ring
  have hc1 : Integrable (fun ω => (∫ x, X x ∂ρ) * Y ω) ρ := hY.const_mul _
  have hc2 : Integrable (fun ω => X ω * ∫ x, Y x ∂ρ) ρ := hX.mul_const _
  have hc3 : Integrable (fun _ : Ω => (∫ x, X x ∂ρ) * ∫ x, Y x ∂ρ) ρ := integrable_const _
  have hi1 : Integrable (fun ω => X ω * Y ω - (∫ x, X x ∂ρ) * Y ω) ρ := hXY.sub hc1
  have hi2 : Integrable (fun ω => X ω * Y ω - (∫ x, X x ∂ρ) * Y ω - X ω * ∫ x, Y x ∂ρ) ρ :=
    hi1.sub hc2
  have e1 := integral_sub hXY hc1
  have e2 := integral_sub hi1 hc2
  have e3 := integral_add hi2 hc3
  rw [integral_const, probReal_univ, one_smul] at e3
  rw [integral_const_mul] at e1
  rw [integral_mul_const] at e2
  rw [covariance]
  simp only [h1]
  rw [e3, e2, e1]
  ring

section Moments

variable [IsFiniteMeasure α] [NeZero α]



theorem IsDirichletProcess.integral_label_mul_label {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (h : IsDirichletProcess α μ) {c : E → J} (hc : Measurable c)
    (u v : J → ℝ) :
    ∫ P : ProbabilityMeasure E,
        (∫ x, u (c x) ∂(P : Measure E)) * ∫ x, v (c x) ∂(P : Measure E) ∂μ =
      ((∫ x, u (c x) ∂α) * (∫ x, v (c x) ∂α) + ∫ x, u (c x) * v (c x) ∂α) /
        (α.real univ * (α.real univ + 1)) := by
  classical
  have hβ0 : ∀ j, 0 ≤ α.real (c ⁻¹' {j}) := fun j => measureReal_nonneg
  have hβs : ∑ j, α.real (c ⁻¹' {j}) = α.real univ := by
    have h1 := integral_comp_label α hc fun _ => (1 : ℝ)
    rw [integral_const, smul_eq_mul, mul_one] at h1
    simp only [one_mul] at h1
    exact h1.symm
  have hm : Measurable fun w : J → ℝ => (∑ i, u i * w i) * ∑ j, v j * w j :=
    (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _).mul
      (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).const_mul _)
  have h1 := integral_sum_mul_sum_gammaNormalizedLaw hβ0 (by rw [hβs]; exact real_univ_pos α) u v
  rw [← h.map_cellVector hc,
    integral_map (measurable_cellVector hc).aemeasurable hm.aestronglyMeasurable, hβs] at h1
  have hP : ∀ (P : ProbabilityMeasure E) (g : J → ℝ),
      ∑ j, g j * cellVector c P j = ∫ x, g (c x) ∂(P : Measure E) :=
    fun P g => (integral_comp_label (P : Measure E) hc g).symm
  have h3 : ∑ i, u i * v i * α.real (c ⁻¹' {i}) = ∫ x, u (c x) * v (c x) ∂α :=
    (integral_comp_label α hc fun j => u j * v j).symm
  simp only [hP] at h1
  rw [← integral_comp_label α hc u, ← integral_comp_label α hc v, h3] at h1
  exact h1

variable {A B : Set E}



theorem IsDirichletProcess.integral_real_mul_real (h : IsDirichletProcess α μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ P : ProbabilityMeasure E, (P : Measure E).real A * (P : Measure E).real B ∂μ =
      (α.real A * α.real B + α.real (A ∩ B)) / (α.real univ * (α.real univ + 1)) := by
  classical
  let c : E → Prop × Prop := fun x => (x ∈ A, x ∈ B)
  have hc : Measurable c := (measurable_mem.2 hA).prodMk (measurable_mem.2 hB)
  let u : Prop × Prop → ℝ := fun p => if p.1 then 1 else 0
  let v : Prop × Prop → ℝ := fun p => if p.2 then 1 else 0
  have hu : (fun x => u (c x)) = A.indicator 1 := by
    funext x
    by_cases hx : x ∈ A <;> simp [u, c, hx]
  have hv : (fun x => v (c x)) = B.indicator 1 := by
    funext x
    by_cases hx : x ∈ B <;> simp [v, c, hx]
  have huv : (fun x => u (c x) * v (c x)) = (A ∩ B).indicator 1 := by
    funext x
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [u, v, c, hx, hy]
  have h1 := h.integral_label_mul_label hc u v
  simp only [hu, hv, huv, integral_indicator_one hA, integral_indicator_one hB,
    integral_indicator_one (hA.inter hB)] at h1
  exact h1

 
theorem IsDirichletProcess.lintegral_apply (h : IsDirichletProcess α μ) (hA : MeasurableSet A) :
    ∫⁻ P : ProbabilityMeasure E, (P : Measure E) A ∂μ = (α univ)⁻¹ * α A := by
  have := h.isProbabilityMeasure
  have hi : Integrable (fun P : ProbabilityMeasure E => (P : Measure E).real A) μ :=
    Integrable.of_bound (measurable_cell hA).aestronglyMeasurable 1 (ae_of_all _ fun P => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have h1 := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun P => measureReal_nonneg)
  have h2 : ∀ P : ProbabilityMeasure E,
      ENNReal.ofReal ((P : Measure E).real A) = (P : Measure E) A :=
    fun P => ofReal_real _ A
  simp only [h2] at h1
  rw [← h1, h.integral_real hA, ENNReal.ofReal_div_of_pos (real_univ_pos α), ofReal_real,
    ofReal_real, ENNReal.div_eq_inv_mul]

 
theorem IsDirichletProcess.lintegral_apply_mul_apply (h : IsDirichletProcess α μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ P : ProbabilityMeasure E, (P : Measure E) A * (P : Measure E) B ∂μ =
      (α univ * (α univ + 1))⁻¹ * (α A * α B + α (A ∩ B)) := by
  have := h.isProbabilityMeasure
  have ha := real_univ_pos α
  have hn : ∀ P : ProbabilityMeasure E, 0 ≤ (P : Measure E).real A * (P : Measure E).real B :=
    fun P => mul_nonneg measureReal_nonneg measureReal_nonneg
  have hi : Integrable
      (fun P : ProbabilityMeasure E => (P : Measure E).real A * (P : Measure E).real B) μ :=
    Integrable.of_bound ((measurable_cell hA).mul (measurable_cell hB)).aestronglyMeasurable 1
      (ae_of_all _ fun P => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hn P)]
        exact (mul_le_mul measureReal_le_one measureReal_le_one measureReal_nonneg
          zero_le_one).trans_eq (one_mul 1))
  have h1 := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)
  have h2 : ∀ P : ProbabilityMeasure E,
      ENNReal.ofReal ((P : Measure E).real A * (P : Measure E).real B) =
        (P : Measure E) A * (P : Measure E) B := fun P => by
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_real, ofReal_real]
  simp only [h2] at h1
  rw [← h1, h.integral_real_mul_real hA hB,
    ENNReal.ofReal_div_of_pos (mul_pos ha (by linarith)),
    ENNReal.ofReal_add (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg,
    ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_mul ha.le,
    ENNReal.ofReal_add ha.le zero_le_one, ENNReal.ofReal_one, ofReal_real, ofReal_real,
    ofReal_real, ofReal_real, ENNReal.div_eq_inv_mul]

 
theorem IsDirichletProcess.evaluation_comp (h : IsDirichletProcess α μ) :
    evaluation E ∘ₘ μ = (α univ)⁻¹ • α := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), smul_apply, smul_eq_mul]
  exact h.lintegral_apply hA



theorem IsDirichletProcess.evaluation_prod_comp (h : IsDirichletProcess α μ) :
    (evaluation E ×ₖ evaluation E) ∘ₘ μ =
      (α univ * (α univ + 1))⁻¹ • (α.prod α + α.map fun x => (x, x)) := by
  have := h.isProbabilityMeasure
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hd : (fun x : E => (x, x)) ⁻¹' A ×ˢ B = A ∩ B := Set.ext fun x => Iff.rfl
  have hdm : Measurable fun x : E => (x, x) := measurable_id.prodMk measurable_id
  have hk : ∀ P : ProbabilityMeasure E,
      (evaluation E ×ₖ evaluation E) P (A ×ˢ B) = (P : Measure E) A * (P : Measure E) B := by
    intro P
    rw [Kernel.prod_apply, Measure.prod_prod]
    rfl
  rw [Measure.bind_apply (hA.prod hB) (Kernel.aemeasurable _), smul_apply, smul_eq_mul,
    add_apply, Measure.prod_prod, Measure.map_apply hdm (hA.prod hB), hd]
  simp only [hk]
  exact h.lintegral_apply_mul_apply hA hB



theorem IsDirichletProcess.lintegral_lintegral (h : IsDirichletProcess α μ) {Z : E → ℝ≥0∞}
    (hZ : AEMeasurable Z α) :
    ∫⁻ P : ProbabilityMeasure E, ∫⁻ x, Z x ∂(P : Measure E) ∂μ = (α univ)⁻¹ * ∫⁻ x, Z x ∂α := by
  have h1 := Measure.lintegral_bind (m := μ) (μ := evaluation E) (f := Z) (Kernel.aemeasurable _)
    (by rw [h.evaluation_comp]; exact hZ.smul_measure _)
  rw [h.evaluation_comp, lintegral_smul_measure, smul_eq_mul] at h1
  exact h1.symm



theorem IsDirichletProcess.lintegral_lintegral_mul_lintegral (h : IsDirichletProcess α μ)
    {Z₁ Z₂ : E → ℝ≥0∞} (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂) :
    ∫⁻ P : ProbabilityMeasure E,
        (∫⁻ x, Z₁ x ∂(P : Measure E)) * ∫⁻ x, Z₂ x ∂(P : Measure E) ∂μ =
      (α univ * (α univ + 1))⁻¹ *
        ((∫⁻ x, Z₁ x ∂α) * (∫⁻ x, Z₂ x ∂α) + ∫⁻ x, Z₁ x * Z₂ x ∂α) := by
  have hF : Measurable fun z : E × E => Z₁ z.1 * Z₂ z.2 :=
    (hZ₁.comp measurable_fst).mul (hZ₂.comp measurable_snd)
  have hdm : Measurable fun x : E => (x, x) := measurable_id.prodMk measurable_id
  have h1 := Measure.lintegral_bind (m := μ) (μ := evaluation E ×ₖ evaluation E)
    (Kernel.aemeasurable _) hF.aemeasurable
  have hk : ∀ P : ProbabilityMeasure E,
      ∫⁻ z, Z₁ z.1 * Z₂ z.2 ∂(evaluation E ×ₖ evaluation E) P =
        (∫⁻ x, Z₁ x ∂(P : Measure E)) * ∫⁻ x, Z₂ x ∂(P : Measure E) := by
    intro P
    rw [Kernel.prod_apply]
    exact lintegral_prod_mul hZ₁.aemeasurable hZ₂.aemeasurable
  simp only [hk] at h1
  rw [← h1, h.evaluation_prod_comp, lintegral_smul_measure, lintegral_add_measure,
    lintegral_prod_mul hZ₁.aemeasurable hZ₂.aemeasurable, lintegral_map hF hdm, smul_eq_mul]

 
theorem inv_univ_ne_top (α : Measure E) [NeZero α] : (α univ)⁻¹ ≠ ∞ :=
  ENNReal.inv_ne_top.2 (Measure.measure_univ_ne_zero.2 (NeZero.ne α))

 
theorem IsDirichletProcess.integrable_comp (h : IsDirichletProcess α μ) {Z : E → ℝ}
    (hZ : Integrable Z α) : Integrable Z (evaluation E ∘ₘ μ) := by
  rw [h.evaluation_comp]
  exact hZ.smul_measure (inv_univ_ne_top α)



theorem IsDirichletProcess.ae_integrable (h : IsDirichletProcess α μ) {Z : E → ℝ}
    (hZ : Integrable Z α) : ∀ᵐ P : ProbabilityMeasure E ∂μ, Integrable Z (P : Measure E) :=
  ((Measure.integrable_comp_iff (h.integrable_comp hZ).aestronglyMeasurable).1
    (h.integrable_comp hZ)).1

 
theorem IsDirichletProcess.integrable_integral (h : IsDirichletProcess α μ) {Z : E → ℝ}
    (hZ : Integrable Z α) :
    Integrable (fun P : ProbabilityMeasure E => ∫ x, Z x ∂(P : Measure E)) μ :=
  HilbertCoupling.integrable_feature_mean (M := evaluation E) (h.integrable_comp hZ)



theorem IsDirichletProcess.integral_integral (h : IsDirichletProcess α μ) {Z : E → ℝ}
    (hZ : Integrable Z α) :
    ∫ P : ProbabilityMeasure E, ∫ x, Z x ∂(P : Measure E) ∂μ =
      (α.real univ)⁻¹ * ∫ x, Z x ∂α := by
  have h1 := HilbertCoupling.setIntegral_feature_mean (μ := μ) (M := evaluation E) (Φ := Z)
    (h.integrable_comp hZ) univ
  rw [Measure.restrict_univ, h.evaluation_comp, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul] at h1
  exact h1

variable {Z₁ Z₂ : E → ℝ}



theorem IsDirichletProcess.integrable_prod_comp (h : IsDirichletProcess α μ)
    (hm₁ : Measurable Z₁) (hm₂ : Measurable Z₂) (h₁ : Integrable Z₁ α) (h₂ : Integrable Z₂ α)
    (h₁₂ : Integrable (fun x => Z₁ x * Z₂ x) α) :
    Integrable (fun z : E × E => Z₁ z.1 * Z₂ z.2) ((evaluation E ×ₖ evaluation E) ∘ₘ μ) := by
  have hF : Measurable fun z : E × E => Z₁ z.1 * Z₂ z.2 :=
    (hm₁.comp measurable_fst).mul (hm₂.comp measurable_snd)
  have hd : Measurable fun x : E => (x, x) := measurable_id.prodMk measurable_id
  rw [h.evaluation_prod_comp]
  refine Integrable.smul_measure ((h₁.mul_prod h₂).add_measure ?_) (ENNReal.inv_ne_top.2
    (mul_ne_zero (Measure.measure_univ_ne_zero.2 (NeZero.ne α))
      (lt_of_lt_of_le zero_lt_one le_add_self).ne'))
  exact (integrable_map_measure hF.aestronglyMeasurable hd.aemeasurable).2 h₁₂

 
theorem integral_evaluation_prod (Z₁ Z₂ : E → ℝ) (P : ProbabilityMeasure E) :
    ∫ z, Z₁ z.1 * Z₂ z.2 ∂(evaluation E ×ₖ evaluation E) P =
      (∫ x, Z₁ x ∂(P : Measure E)) * ∫ x, Z₂ x ∂(P : Measure E) := by
  rw [Kernel.prod_apply]
  exact integral_prod_mul Z₁ Z₂



theorem IsDirichletProcess.integrable_integral_mul_integral (h : IsDirichletProcess α μ)
    (hm₁ : Measurable Z₁) (hm₂ : Measurable Z₂) (h₁ : Integrable Z₁ α) (h₂ : Integrable Z₂ α)
    (h₁₂ : Integrable (fun x => Z₁ x * Z₂ x) α) :
    Integrable (fun P : ProbabilityMeasure E =>
      (∫ x, Z₁ x ∂(P : Measure E)) * ∫ x, Z₂ x ∂(P : Measure E)) μ := by
  have h1 := HilbertCoupling.integrable_feature_mean (h.integrable_prod_comp hm₁ hm₂ h₁ h₂ h₁₂)
  simp only [integral_evaluation_prod] at h1
  exact h1

 
theorem IsDirichletProcess.integral_integral_mul_integral' (h : IsDirichletProcess α μ)
    (hm₁ : Measurable Z₁) (hm₂ : Measurable Z₂) (h₁ : Integrable Z₁ α) (h₂ : Integrable Z₂ α)
    (h₁₂ : Integrable (fun x => Z₁ x * Z₂ x) α) :
    ∫ P : ProbabilityMeasure E,
        (∫ x, Z₁ x ∂(P : Measure E)) * ∫ x, Z₂ x ∂(P : Measure E) ∂μ =
      ((∫ x, Z₁ x ∂α) * (∫ x, Z₂ x ∂α) + ∫ x, Z₁ x * Z₂ x ∂α) /
        (α.real univ * (α.real univ + 1)) := by
  have hF : Measurable fun z : E × E => Z₁ z.1 * Z₂ z.2 :=
    (hm₁.comp measurable_fst).mul (hm₂.comp measurable_snd)
  have hd : Measurable fun x : E => (x, x) := measurable_id.prodMk measurable_id
  have h1 := HilbertCoupling.setIntegral_feature_mean (μ := μ)
    (M := evaluation E ×ₖ evaluation E) (h.integrable_prod_comp hm₁ hm₂ h₁ h₂ h₁₂) univ
  rw [Measure.restrict_univ] at h1
  simp only [integral_evaluation_prod] at h1
  rw [h.evaluation_prod_comp, integral_smul_measure,
    integral_add_measure (h₁.mul_prod h₂)
      ((integrable_map_measure hF.aestronglyMeasurable hd.aemeasurable).2 h₁₂),
    integral_prod_mul, integral_map hd.aemeasurable hF.aestronglyMeasurable, smul_eq_mul] at h1
  rw [h1, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_add (measure_ne_top _ _) ENNReal.one_ne_top, ENNReal.toReal_one,
    ← measureReal_def, inv_mul_eq_div]




theorem IsDirichletProcess.integral_integral_mul_integral (h : IsDirichletProcess α μ)
    (hm₁ : Measurable Z₁) (hm₂ : Measurable Z₂) (h₁ : Integrable Z₁ α) (h₂ : Integrable Z₂ α)
    (h₁₂ : Integrable (fun x => Z₁ x * Z₂ x) α) :
    ∫ P : ProbabilityMeasure E,
        (∫ x, Z₁ x ∂(P : Measure E)) * ∫ x, Z₂ x ∂(P : Measure E) ∂μ =
      ((α.real univ)⁻¹ * ∫ x, Z₁ x * Z₂ x ∂α -
          ((α.real univ)⁻¹ * ∫ x, Z₁ x ∂α) * ((α.real univ)⁻¹ * ∫ x, Z₂ x ∂α)) /
          (α.real univ + 1) +
        ((α.real univ)⁻¹ * ∫ x, Z₁ x ∂α) * ((α.real univ)⁻¹ * ∫ x, Z₂ x ∂α) := by
  have ha := real_univ_pos α
  rw [h.integral_integral_mul_integral' hm₁ hm₂ h₁ h₂ h₁₂]
  field_simp
  ring



theorem IsDirichletProcess.covariance_integral (h : IsDirichletProcess α μ)
    (hm₁ : Measurable Z₁) (hm₂ : Measurable Z₂) (h₁ : Integrable Z₁ α) (h₂ : Integrable Z₂ α)
    (h₁₂ : Integrable (fun x => Z₁ x * Z₂ x) α) :
    cov[fun P : ProbabilityMeasure E => ∫ x, Z₁ x ∂(P : Measure E),
        fun P : ProbabilityMeasure E => ∫ x, Z₂ x ∂(P : Measure E); μ] =
      cov[Z₁, Z₂; (α univ)⁻¹ • α] / (α.real univ + 1) := by
  have := h.isProbabilityMeasure
  have ha := real_univ_pos α
  have hc := inv_univ_ne_top α
  rw [covariance_eq_sub_of_integrable (h.integrable_integral h₁) (h.integrable_integral h₂)
      (h.integrable_integral_mul_integral hm₁ hm₂ h₁ h₂ h₁₂),
    covariance_eq_sub_of_integrable (h₁.smul_measure hc) (h₂.smul_measure hc)
      (h₁₂.smul_measure hc),
    h.integral_integral_mul_integral' hm₁ hm₂ h₁ h₂ h₁₂, h.integral_integral h₁,
    h.integral_integral h₂, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_inv, ← measureReal_def]
  simp only [smul_eq_mul]
  field_simp
  ring



theorem IsDirichletProcess.variance_integral (h : IsDirichletProcess α μ) {Z : E → ℝ}
    (hm : Measurable Z) (hZ : MemLp Z 2 α) :
    Var[fun P : ProbabilityMeasure E => ∫ x, Z x ∂(P : Measure E); μ] =
      Var[Z; (α univ)⁻¹ • α] / (α.real univ + 1) := by
  have h2 : Integrable (fun x => Z x * Z x) α := by
    have h3 := hZ.integrable_sq
    simp only [pow_two] at h3
    exact h3
  have hmP : Measurable fun P : ProbabilityMeasure E => ∫ x, Z x ∂(P : Measure E) :=
    (hm.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable
  rw [← covariance_self hmP.aemeasurable, ← covariance_self hm.aemeasurable]
  exact h.covariance_integral hm hm (hZ.integrable one_le_two) (hZ.integrable one_le_two) h2

end Moments

end CovarianceLoss.Ferguson
