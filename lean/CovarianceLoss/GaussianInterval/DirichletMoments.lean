import CovarianceLoss.Dirichlet.GammaFinite
import CovarianceLoss.GaussianInterval.GammaLaw
import CovarianceLoss.StickMarginals









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.Dirichlet
open scoped ENNReal NNReal Topology

section Vector

variable {J : Type*} [Fintype J]

theorem isProbabilityMeasure_gammaVectorMeasure {α : J → ℝ} (hα : ∀ j, 0 ≤ α j) :
    IsProbabilityMeasure (gammaVectorMeasure α) := by
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  rw [gammaVectorMeasure]
  infer_instance

theorem isProbabilityMeasure_gammaNormalizedLaw {α : J → ℝ} (hα : ∀ j, 0 ≤ α j) :
    IsProbabilityMeasure (gammaNormalizedLaw α) := by
  have := isProbabilityMeasure_gammaVectorMeasure hα
  rw [gammaNormalizedLaw]
  infer_instance

theorem integral_prod_pow_gammaVectorMeasure {α : J → ℝ} (hα : ∀ j, 0 ≤ α j) (m : J → ℕ) :
    ∫ x, ∏ j, x j ^ m j ∂(gammaVectorMeasure α) = ∏ j, (ascPochhammer ℝ (m j)).eval (α j) := by
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  rw [gammaVectorMeasure, integral_fintype_prod_eq_prod fun j (x : ℝ) => x ^ m j]
  exact Finset.prod_congr rfl fun j _ => integral_pow_gammaMeasure0 (hα j) _

 
theorem ae_abs_gammaNormalizedLaw_le {α : J → ℝ} (hα : ∀ j, 0 ≤ α j) :
    ∀ᵐ w ∂(gammaNormalizedLaw α), ∀ j, |w j| ≤ 1 := by
  refine ae_all_iff.2 fun j => ?_
  have hj : MeasurableSet {w : J → ℝ | |w j| ≤ 1} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply j)) measurable_const
  rw [gammaNormalizedLaw, ae_map_iff measurable_gammaNormalized.aemeasurable hj]
  filter_upwards [ae_all_iff.2 (ae_gammaVector_nonneg hα)] with x hx
  have h1 : x j ≤ gammaTotal x := Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ j)
  have h2 : 0 ≤ gammaTotal x := (hx j).trans h1
  rw [gammaNormalized, abs_of_nonneg (div_nonneg (hx j) h2)]
  exact div_le_one_of_le₀ h1 h2

end Vector

section Aggregation

variable {J : Type*} [Fintype J]

 
theorem map_gammaNormalizedLaw_comp_symm {I : Type*} [Fintype I] (e : I ≃ J) {α : J → ℝ}
    (hα : ∀ j, 0 ≤ α j) :
    (gammaVectorMeasure (α ∘ e)).map (fun w j => w (e.symm j)) = gammaVectorMeasure α ∧
      (gammaNormalizedLaw (α ∘ e)).map (fun w j => w (e.symm j)) = gammaNormalizedLaw α := by
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  have h1 := (measurePreserving_piCongrLeft (fun j => gammaMeasure0 (α j) 1) e).map_eq
  have h2 : ⇑(MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e) = fun w j => w (e.symm j) := by
    funext w j
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_eq_cast ..
  have h3 : Measurable fun (w : I → ℝ) (j : J) => w (e.symm j) := by fun_prop
  rw [h2] at h1
  refine ⟨h1, ?_⟩
  rw [gammaNormalizedLaw, gammaNormalizedLaw, gammaVectorMeasure, gammaVectorMeasure, ← h1,
    Measure.map_map h3 measurable_gammaNormalized, Measure.map_map measurable_gammaNormalized h3]
  congr 1
  funext w j
  simp only [Function.comp_apply, gammaNormalized, gammaTotal]
  rw [e.symm.sum_comp w]



theorem gammaAggregation {α : J → ℝ} (hα : ∀ j, 0 ≤ α j) : FiniteGammaAggregation α := by
  set e := (Fintype.equivFin J).symm with he
  have hβ (i) : 0 ≤ (α ∘ e) i := hα (e i)
  have := isProbabilityMeasure_gammaMeasure0 (a := gammaTotal α)
    (Finset.sum_nonneg fun j _ => hα j) one_pos
  have := isProbabilityMeasure_gammaNormalizedLaw hβ
  have h3 : Measurable fun (w : Fin (Fintype.card J) → ℝ) (j : J) => w (e.symm j) := by fun_prop
  obtain ⟨h1, h2⟩ := map_gammaNormalizedLaw_comp_symm e hα
  have h4 : gammaTotal (α ∘ e) = gammaTotal α := e.sum_comp α
  have h5 := finiteGammaAggregation (α ∘ e) hβ
  unfold FiniteGammaAggregation at h5 ⊢
  rw [h4] at h5
  rw [← h1, ← h2, Measure.map_map measurable_gammaJoint h3]
  have h6 : gammaJoint ∘ (fun (w : Fin (Fintype.card J) → ℝ) (j : J) => w (e.symm j)) =
      Prod.map id (fun (w : Fin (Fintype.card J) → ℝ) (j : J) => w (e.symm j)) ∘ gammaJoint := by
    funext w
    have h7 : ∑ j, w (e.symm j) = ∑ i, w i := e.symm.sum_comp w
    refine Prod.ext h7 (funext fun j => ?_)
    change w (e.symm j) / ∑ j, w (e.symm j) = w (e.symm j) / ∑ i, w i
    rw [h7]
  rw [h6, ← Measure.map_map (measurable_id.prodMap h3) measurable_gammaJoint, h5,
    ← Measure.map_prod_map _ _ measurable_id h3, Measure.map_id]

 
theorem integral_prod_pow_gammaNormalizedLaw {α : J → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hs : 0 < ∑ j, α j) (m : J → ℕ) :
    ∫ w, ∏ j, w j ^ m j ∂(gammaNormalizedLaw α) =
      (∏ j, (ascPochhammer ℝ (m j)).eval (α j)) /
        (ascPochhammer ℝ (∑ j, m j)).eval (∑ j, α j) := by
  have hT : 0 < (ascPochhammer ℝ (∑ j, m j)).eval (∑ j, α j) := ascPochhammer_pos _ _ hs
  have h1 := gammaAggregation hα
  have := isProbabilityMeasure_gammaVectorMeasure hα
  have := isProbabilityMeasure_gammaNormalizedLaw hα
  have := isProbabilityMeasure_gammaMeasure0 (a := gammaTotal α) hs.le one_pos
  have hmeas : Measurable fun p : ℝ × (J → ℝ) => p.1 ^ (∑ j, m j) * ∏ j, p.2 j ^ m j := by
    fun_prop
  have h2 : ∫ p, p.1 ^ (∑ j, m j) * ∏ j, p.2 j ^ m j ∂((gammaVectorMeasure α).map gammaJoint) =
      ∏ j, (ascPochhammer ℝ (m j)).eval (α j) := by
    rw [integral_map measurable_gammaJoint.aemeasurable hmeas.aestronglyMeasurable,
      ← integral_prod_pow_gammaVectorMeasure hα]
    refine integral_congr_ae ?_
    filter_upwards [ae_gammaTotal_pos hα hs] with x hx
    simp only [gammaJoint, gammaNormalized]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← mul_pow, mul_div_cancel₀ _ hx.ne']
  rw [h1, integral_prod_mul (fun T : ℝ => T ^ (∑ j, m j)) fun w : J → ℝ => ∏ j, w j ^ m j,
    integral_pow_gammaMeasure0 (a := gammaTotal α) hs.le] at h2
  rw [eq_div_iff hT.ne', mul_comm]
  exact h2

end Aggregation

section Uniqueness

variable {J : Type*} [Fintype J]

theorem integrable_prod_pow {μ : Measure (J → ℝ)} [IsFiniteMeasure μ] {B : ℝ}
    (hμ : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) (m : J → ℕ) : Integrable (fun x => ∏ j, x j ^ m j) μ := by
  have hm : Measurable fun x : J → ℝ => ∏ j, x j ^ m j := by fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (∏ j, B ^ m j) ?_
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx j) _

 
theorem exists_pow_eq_sum_monomials (L : StrongDual ℝ (J → ℝ)) (n : ℕ) :
    ∃ (S : Finset (J →₀ ℕ)) (b : (J →₀ ℕ) → ℝ), ∀ x : J → ℝ,
      L x ^ n = ∑ d ∈ S, b d * ∏ j, x j ^ d j := by
  classical
  refine ⟨((∑ j, MvPolynomial.C (L (Pi.single j 1)) * MvPolynomial.X j) ^ n).support,
    fun d => ((∑ j, MvPolynomial.C (L (Pi.single j 1)) * MvPolynomial.X j) ^ n).coeff d,
    fun x => ?_⟩
  rw [← MvPolynomial.eval_eq', map_pow, map_sum]
  congr 1
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show Pi.single j (x j) = x j • (Pi.single j (1 : ℝ) : J → ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

 
theorem bounded_pi_measure_ext {μ ν : Measure (J → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B : ℝ} (hB : 0 ≤ B) (hμ : ∀ᵐ x ∂μ, ∀ j, |x j| ≤ B) (hν : ∀ᵐ x ∂ν, ∀ j, |x j| ≤ B)
    (hm : ∀ m : J → ℕ, ∫ x, ∏ j, x j ^ m j ∂μ = ∫ x, ∏ j, x j ^ m j ∂ν) : μ = ν := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  refine congrArg (fun ρ => charFun ρ 1) ?_
  have hL : Measurable L := L.continuous.measurable
  have hbound {ρ : Measure (J → ℝ)} (hρ : ∀ᵐ x ∂ρ, ∀ j, |x j| ≤ B) :
      ∀ᵐ y ∂(ρ.map L), ‖y‖ ≤ ‖L‖ * B := by
    rw [ae_map_iff hL.aemeasurable (measurableSet_le measurable_norm measurable_const)]
    filter_upwards [hρ] with x hx
    exact (L.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hB).2 hx) (norm_nonneg L))
  refine bounded_measure_ext (hbound hμ) (hbound hν) fun n => ?_
  obtain ⟨S, b, h1⟩ := exists_pow_eq_sum_monomials L n
  have h2 : Measurable fun y : ℝ => y ^ n := by fun_prop
  rw [integral_map hL.aemeasurable h2.aestronglyMeasurable,
    integral_map hL.aemeasurable h2.aestronglyMeasurable]
  have h3 {ρ : Measure (J → ℝ)} [IsFiniteMeasure ρ] (hρ : ∀ᵐ x ∂ρ, ∀ j, |x j| ≤ B) :
      ∫ x, L x ^ n ∂ρ = ∑ d ∈ S, b d * ∫ x, ∏ j, x j ^ d j ∂ρ := by
    simp only [h1]
    rw [integral_finsetSum S (f := fun d (x : J → ℝ) => b d * ∏ j, x j ^ d j)
      fun d _ => (integrable_prod_pow hρ d).const_mul (b d)]
    exact Finset.sum_congr rfl fun d _ => integral_const_mul _ _
  rw [h3 hμ, h3 hν]
  exact Finset.sum_congr rfl fun d _ => by rw [hm d]

end Uniqueness

end CovarianceLoss.GaussianInterval
