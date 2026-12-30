import CovarianceLoss.FixedKernel.Exchangeability
import CovarianceLoss.MetropolisSequences.ConditionalImages































namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory
open CovarianceLoss.GaussianInterval CovarianceLoss.MetropolisSequences
open scoped ENNReal

universe u

section Urn

variable {E : Type u} [MeasurableSpace E] {μ₀ : Measure E} {R : Kernel E E} {n : ℕ}

 
noncomputable def normalize (μ : Measure E) : Measure E := (μ Set.univ)⁻¹ • μ

theorem normalize_apply (μ : Measure E) (A : Set E) :
    normalize μ A = (μ Set.univ)⁻¹ * μ A := by
  rw [normalize, smul_apply, smul_eq_mul]

theorem normalize_univ_le (μ : Measure E) : normalize μ Set.univ ≤ 1 := by
  rw [normalize_apply]
  by_cases h0 : μ Set.univ = 0
  · rw [h0, mul_zero]
    exact zero_le_one
  by_cases h1 : μ Set.univ = ∞
  · rw [h1, ENNReal.inv_top, zero_mul]
    exact zero_le_one
  · exact (ENNReal.inv_mul_cancel h0 h1).le

 
theorem isProbabilityMeasure_normalize {μ : Measure E} [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    IsProbabilityMeasure (normalize μ) :=
  ⟨by rw [normalize_apply, ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.2 hμ)
    (measure_ne_top _ _)]⟩

theorem measurable_normalize : Measurable (normalize : Measure E → Measure E) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [normalize_apply]
  exact (Measure.measurable_coe MeasurableSet.univ).inv.mul (Measure.measurable_coe hA)

 
noncomputable def composition (μ₀ : Measure E) (R : Kernel E E) {n : ℕ} (x : Fin n → E) :
    Measure E :=
  μ₀ + ∑ i, R (x i)

theorem composition_zero (x : Fin 0 → E) : composition μ₀ R x = μ₀ := by
  rw [composition, Finset.univ_eq_empty, Finset.sum_empty, add_zero]

 
theorem composition_snoc (x : Fin n → E) (y : E) :
    composition μ₀ R (Fin.snoc (α := fun _ => E) x y) = composition μ₀ R x + R y := by
  rw [composition, composition, Fin.sum_univ_castSucc, add_assoc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem measurable_composition (μ₀ : Measure E) (R : Kernel E E) (n : ℕ) :
    Measurable (composition μ₀ R : (Fin n → E) → Measure E) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [composition, add_apply, sum_apply]
  exact measurable_const.add (Finset.measurable_sum _ fun i _ =>
    (R.measurable_coe hA).comp (measurable_pi_apply i))



theorem composition_apply_univ (hR : ∀ x, R x Set.univ = 1) (x : Fin n → E) :
    composition μ₀ R x Set.univ = μ₀ Set.univ + n := by
  simp only [composition, add_apply, sum_apply, hR, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

 
noncomputable def urnPredictive (μ₀ : Measure E) (R : Kernel E E) (n : ℕ) :
    Kernel (Fin n → E) E where
  toFun x := normalize (composition μ₀ R x)
  measurable' := measurable_normalize.comp (measurable_composition μ₀ R n)

theorem urnPredictive_apply (x : Fin n → E) :
    urnPredictive μ₀ R n x = normalize (composition μ₀ R x) :=
  rfl

instance : IsFiniteKernel (urnPredictive μ₀ R n) :=
  ⟨⟨1, ENNReal.one_lt_top, fun _ => normalize_univ_le _⟩⟩

 
noncomputable def normalizeKernel (E : Type u) [MeasurableSpace E] : Kernel (Measure E) E where
  toFun := normalize
  measurable' := measurable_normalize

instance : IsFiniteKernel (normalizeKernel E) :=
  ⟨⟨1, ENNReal.one_lt_top, fun μ => normalize_univ_le μ⟩⟩

theorem measurable_add_kernel (R : Kernel E E) :
    Measurable fun p : Measure E × E => p.1 + R p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [add_apply]
  exact ((Measure.measurable_coe hA).comp measurable_fst).add
    ((R.measurable_coe hA).comp measurable_snd)



noncomputable def urnTransition (R : Kernel E E) : Kernel (Measure E) (Measure E) :=
  imageKernel (normalizeKernel E) fun p => p.1 + R p.2

instance (R : Kernel E E) : IsFiniteKernel (urnTransition R) := by
  unfold urnTransition imageKernel
  infer_instance

theorem urnTransition_apply (R : Kernel E E) (μ : Measure E) :
    urnTransition R μ = (normalize μ).map fun x => μ + R x :=
  imageKernel_apply (measurable_add_kernel R) μ

 
noncomputable def compositionPath (μ₀ : Measure E) (R : Kernel E E) (n : ℕ) (ω : ℕ → E) :
    Fin (n + 1) → Measure E :=
  fun i => composition μ₀ R (samplePrefix i ω)

variable {P : Measure (ℕ → E)} [SFinite P]




theorem hasCondDistrib_composition
    (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (urnPredictive μ₀ R n) P) (n : ℕ) :
    HasCondDistrib (fun ω => composition μ₀ R (samplePrefix (n + 1) ω)) (samplePrefix n)
      ((urnTransition R).comap (composition μ₀ R) (measurable_composition μ₀ R n)) P := by
  have hg : Measurable fun p : (Fin n → E) × E => composition μ₀ R p.1 + R p.2 :=
    (measurable_add_kernel R).comp
      (((measurable_composition μ₀ R n).comp measurable_fst).prodMk measurable_snd)
  have h1 := hasCondDistrib_image (h n) hg
  have h2 : (fun ω : ℕ → E => composition μ₀ R (samplePrefix n ω) + R (ω n)) =
      fun ω => composition μ₀ R (samplePrefix (n + 1) ω) := by
    funext ω
    rw [samplePrefix_succ, composition_snoc]
  have h3 : imageKernel (urnPredictive μ₀ R n)
      (fun p : (Fin n → E) × E => composition μ₀ R p.1 + R p.2) =
      (urnTransition R).comap (composition μ₀ R) (measurable_composition μ₀ R n) := by
    ext x : 1
    rw [imageKernel_apply hg, Kernel.comap_apply, urnTransition_apply, urnPredictive_apply]
  rw [h2, h3] at h1
  exact h1





theorem hasCondDistrib_compositionPath
    (h : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (urnPredictive μ₀ R n) P) (n : ℕ) :
    HasCondDistrib (fun ω => composition μ₀ R (samplePrefix (n + 1) ω)) (compositionPath μ₀ R n)
      ((urnTransition R).comap (fun m : Fin (n + 1) → Measure E => m (Fin.last n))
        (measurable_pi_apply _)) P := by
  let F : (Fin n → E) → Fin (n + 1) → Measure E := fun x i =>
    composition μ₀ R fun j : Fin i => x ⟨j, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ i.2)⟩
  have hF : Measurable F := measurable_pi_iff.2 fun i =>
    (measurable_composition μ₀ R i).comp (measurable_pi_iff.2 fun j => measurable_pi_apply _)
  have h1 := hasCondDistrib_composition h n
  have h2 : (urnTransition R).comap (composition μ₀ R) (measurable_composition μ₀ R n) =
      ((urnTransition R).comap (fun m : Fin (n + 1) → Measure E => m (Fin.last n))
        (measurable_pi_apply _)).comap F hF := by
    ext x : 1
    rfl
  rw [h2] at h1
  exact h1.comp_right

end Urn

section FixedKernel

variable {E : Type u} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} {n : ℕ}



theorem composition_fixedKernel_univ (ha : 0 < a) (x : Fin n → E) :
    composition (ENNReal.ofReal a • q) K x Set.univ = ENNReal.ofReal (a + n) := by
  rw [composition_apply_univ (fun y => measure_univ) x, smul_apply, measure_univ, smul_eq_mul,
    mul_one, ENNReal.ofReal_add ha.le (Nat.cast_nonneg n), ENNReal.ofReal_natCast]



theorem cellOpinion_eq_urnPredictive (ha : 0 < a) (n : ℕ) :
    cellOpinion q K a n = urnPredictive (ENNReal.ofReal a • q) K n := by
  ext x : 1
  have hn : (0 : ℝ) < a + n := by positivity
  rw [urnPredictive_apply, normalize, composition_fixedKernel_univ ha, cellOpinion_apply,
    composition, smul_add, smul_smul, ← ENNReal.ofReal_inv_of_pos hn,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hn.le), Finset.smul_sum, inv_mul_eq_div]

variable {P : Measure (ℕ → E)}




theorem isUrnLaw_iff (ha : 0 < a) : IsUrnLaw q K a P ↔ ∀ n, HasCondDistrib (fun ω => ω n)
    (samplePrefix n) (urnPredictive (ENNReal.ofReal a • q) K n) P := by
  refine forall_congr' fun n => ?_
  rw [cellOpinion_eq_urnPredictive ha]



theorem IsUrnLaw.hasCondDistrib_compositionPath [SFinite P] (h : IsUrnLaw q K a P) (ha : 0 < a)
    (n : ℕ) :
    HasCondDistrib (fun ω => composition (ENNReal.ofReal a • q) K (samplePrefix (n + 1) ω))
      (compositionPath (ENNReal.ofReal a • q) K n)
      ((urnTransition K).comap (fun m : Fin (n + 1) → Measure E => m (Fin.last n))
        (measurable_pi_apply _)) P :=
  FixedKernel.hasCondDistrib_compositionPath ((isUrnLaw_iff ha).1 h) n

end FixedKernel

end CovarianceLoss.FixedKernel
