import CovarianceLoss.Intervention.PolicyRule
import CovarianceLoss.SpectralCollapse.GaussianCopula





















namespace CovarianceLoss.ModelClass

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open CovarianceLoss.SpectralCollapse
open scoped ENNReal

section Rows

variable {X : Type*} [MeasurableSpace X] (Q : Kernel X ℝ) [IsMarkovKernel Q]

 
def atomless : Set X := {h | (Q ×ₖ Q) h (diagonal ℝ) = 0}

omit [IsMarkovKernel Q] in
theorem measurableSet_atomless : MeasurableSet (atomless Q) :=
  (Q ×ₖ Q).measurable_coe measurableSet_diagonal (measurableSet_singleton 0)

theorem prod_diagonal (h : X) : (Q ×ₖ Q) h (diagonal ℝ) = ∫⁻ y, Q h {y} ∂Q h := by
  rw [Kernel.prod_apply, Measure.prod_apply measurableSet_diagonal]
  refine lintegral_congr fun y => congrArg (Q h) ?_
  ext z
  simp [eq_comm]

 
theorem mem_atomless (h : X) : h ∈ atomless Q ↔ Continuous (cdf (Q h)) := by
  have hm : Measurable fun y => Q h {y} := by
    have h1 := measurable_measure_prodMk_left (ν := Q h) (measurableSet_diagonal (α := ℝ))
    have h2 : (fun y => Q h {y}) = fun y => Q h (Prod.mk y ⁻¹' diagonal ℝ) := by
      funext y
      refine congrArg (Q h) ?_
      ext z
      simp [eq_comm]
    rwa [h2]
  constructor
  · intro hh
    have h2 : ∀ᵐ y ∂Q h, Q h {y} = 0 := by
      have h3 : ∫⁻ y, Q h {y} ∂Q h = 0 := (prod_diagonal Q h).symm.trans hh
      exact (lintegral_eq_zero_iff hm).1 h3
    have : NullSingletonClass (Q h) := by
      refine ⟨fun z => ?_⟩
      by_contra hz
      exact hz (measure_mono_null (singleton_subset_iff.2 hz) (ae_iff.1 h2))
    exact continuous_cdf_of_nullSingletonClass _
  · intro hc
    change (Q ×ₖ Q) h (diagonal ℝ) = 0
    rw [prod_diagonal]
    simp only [measure_singleton_eq_zero hc, lintegral_zero]

 
theorem measurable_cdf_kernel : Measurable fun z : X × ℝ => cdf (Q z.1) z.2 := by
  have h1 : MeasurableSet {w : (X × ℝ) × ℝ | w.2 ≤ w.1.2} :=
    measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)
  have h2 := (Kernel.measurable_kernel_prodMk_left (κ := Q.comap Prod.fst measurable_fst)
    h1).ennreal_toReal
  have h3 : (fun z : X × ℝ => cdf (Q z.1) z.2) = fun z => (Q z.1 (Iic z.2)).toReal := by
    funext z
    rw [cdf_eq_real]
    rfl
  rw [h3]
  exact h2

theorem measurable_rowDensity (ρ : ℝ) :
    Measurable (Function.uncurry fun (z : X × ℝ) (y : ℝ) =>
      ENNReal.ofReal (copulaDensity ρ (cdf (Q z.1) z.2) (cdf (Q z.1) y))) := by
  have h1 : Measurable fun w : (X × ℝ) × ℝ => normalQuantile (cdf (Q w.1.1) w.1.2) :=
    measurable_normalQuantile.comp ((measurable_cdf_kernel Q).comp measurable_fst)
  have h2 : Measurable fun w : (X × ℝ) × ℝ => normalQuantile (cdf (Q w.1.1) w.2) :=
    measurable_normalQuantile.comp ((measurable_cdf_kernel Q).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact ((continuous_scoreDensity ρ).measurable.comp (h1.prodMk h2)).ennreal_ofReal

theorem measurableSet_interior :
    MeasurableSet {z : X × ℝ | z.1 ∈ atomless Q ∧ cdf (Q z.1) z.2 ∈ Ioo (0 : ℝ) 1} :=
  (measurable_fst (measurableSet_atomless Q)).inter (measurable_cdf_kernel Q measurableSet_Ioo)

open scoped Classical in


noncomputable def copulaRows (ρ : ℝ) : Kernel (X × ℝ) ℝ :=
  Kernel.piecewise (measurableSet_interior Q)
    ((Q.comap Prod.fst measurable_fst).withDensity fun z y =>
      ENNReal.ofReal (copulaDensity ρ (cdf (Q z.1) z.2) (cdf (Q z.1) y)))
    (Q.comap Prod.fst measurable_fst)

variable {Q}

 
theorem copulaRows_apply (ρ : ℝ) {h : X} (hh : Continuous (cdf (Q h))) (x : ℝ) :
    copulaRows Q ρ (h, x) = copulaKernel ρ (Q h) x := by
  classical
  rw [copulaRows, Kernel.piecewise_apply]
  by_cases hx : cdf (Q h) x ∈ Ioo (0 : ℝ) 1
  · rw [ite_eq_left (show (h, x) ∈ {z : X × ℝ | z.1 ∈ atomless Q ∧ cdf (Q z.1) z.2 ∈ Ioo (0 : ℝ) 1}
        from ⟨(mem_atomless Q h).2 hh, hx⟩),
      Kernel.withDensity_apply _ (measurable_rowDensity Q ρ), copulaKernel_interior ρ hx]
    rfl
  · rw [ite_eq_right (show (h, x) ∉ {z : X × ℝ | z.1 ∈ atomless Q ∧ cdf (Q z.1) z.2 ∈ Ioo (0 : ℝ) 1}
        from fun hc => hx hc.2), copulaKernel_boundary ρ hx]
    rfl

 
theorem copulaRows_refresh (ρ : ℝ) {h : X} (hh : ¬Continuous (cdf (Q h))) (x : ℝ) :
    copulaRows Q ρ (h, x) = Q h := by
  classical
  rw [copulaRows, Kernel.piecewise_apply,
    ite_eq_right (show (h, x) ∉ {z : X × ℝ | z.1 ∈ atomless Q ∧ cdf (Q z.1) z.2 ∈ Ioo (0 : ℝ) 1}
      from fun hc => hh ((mem_atomless Q h).1 hc.1))]
  rfl

theorem isMarkovKernel_copulaRows {ρ : ℝ} (hρ : |ρ| < 1) : IsMarkovKernel (copulaRows Q ρ) := by
  refine ⟨fun z => ?_⟩
  obtain ⟨h, x⟩ := z
  by_cases hh : Continuous (cdf (Q h))
  · rw [copulaRows_apply ρ hh]
    exact (isMarkovKernel_copulaKernel hh hρ).isProbabilityMeasure x
  · rw [copulaRows_refresh ρ hh]
    infer_instance

theorem copulaRows_sectR (ρ : ℝ) {h : X} (hh : Continuous (cdf (Q h))) :
    (copulaRows Q ρ).sectR h = copulaKernel ρ (Q h) := by
  ext x : 1
  rw [Kernel.sectR_apply, copulaRows_apply ρ hh]

theorem copulaRows_invariant {ρ : ℝ} (hρ : |ρ| < 1) (h : X) :
    (copulaRows Q ρ).sectR h ∘ₘ Q h = Q h := by
  by_cases hh : Continuous (cdf (Q h))
  · rw [copulaRows_sectR ρ hh]
    exact copulaKernel_invariant hh hρ
  · have h1 : (copulaRows Q ρ).sectR h = Kernel.const ℝ (Q h) := by
      ext x : 1
      rw [Kernel.sectR_apply, copulaRows_refresh ρ hh, Kernel.const_apply]
    rw [h1, Measure.const_comp, measure_univ, one_smul]

end Rows

section Rule

variable {ρ : ℝ} (hρ : |ρ| < 1)

open scoped Classical in


noncomputable def copulaPolicy : Policy ℝ where
  kernel _ Q := if _ : IsMarkovKernel Q then copulaRows Q ρ else Q.comap Prod.fst measurable_fst
  markov n Q hQ := by
    rw [dite_eq_left hQ]
    exact isMarkovKernel_copulaRows hρ
  invariant n Q hQ x := by
    rw [dite_eq_left hQ]
    exact copulaRows_invariant hρ x

theorem copulaPolicy_kernel (n : ℕ) (Q : Kernel (Fin n → ℝ) ℝ) [hQ : IsMarkovKernel Q] :
    (copulaPolicy hρ).kernel n Q = copulaRows Q ρ := by
  classical
  exact dite_eq_left hQ

variable (Q₀ : Measure ℝ) [IsProbabilityMeasure Q₀] {a : ℝ} (ha : 0 ≤ a)



noncomputable def copulaRule : HarmonicRule ℝ a := (copulaPolicy hρ).rule Q₀ ha

theorem copulaRule_opinion_zero (x : Fin 0 → ℝ) : (copulaRule hρ Q₀ ha).opinion 0 x = Q₀ :=
  rfl

theorem copulaRule_smoothing (n : ℕ) :
    (copulaRule hρ Q₀ ha).smoothing n = copulaRows ((copulaRule hρ Q₀ ha).opinion n) ρ := by
  have := (copulaPolicy hρ).isMarkovKernel_opinion Q₀ ha n
  exact copulaPolicy_kernel hρ n ((copulaPolicy hρ).opinion Q₀ a n)

variable {Q₀}



theorem continuous_cdf_opinion (hQ₀ : Continuous (cdf Q₀)) :
    ∀ n (x : Fin n → ℝ), Continuous (cdf ((copulaRule hρ Q₀ ha).opinion n x))
  | 0, x => hQ₀
  | n + 1, x => by
    have h0 := continuous_cdf_opinion hQ₀ n (Fin.init x)
    have h1 := (copulaRule hρ Q₀ ha).update n (Fin.init x) (x (Fin.last n))
    rw [Fin.snoc_init_self, copulaRule_smoothing, copulaRows_apply ρ h0] at h1
    have h2 : IsProbabilityMeasure
        (ENNReal.ofReal (1 - (a + n + 1)⁻¹) • (copulaRule hρ Q₀ ha).opinion n (Fin.init x) +
          ENNReal.ofReal (a + n + 1)⁻¹ •
            copulaKernel ρ ((copulaRule hρ Q₀ ha).opinion n (Fin.init x)) (x (Fin.last n))) := by
      rw [← h1]
      infer_instance
    rw [h1]
    exact continuous_cdf_copula_update h0 ρ _ _ _



theorem copulaRule_smoothing_apply (hQ₀ : Continuous (cdf Q₀)) (n : ℕ) (x : Fin n → ℝ) (y : ℝ) :
    (copulaRule hρ Q₀ ha).smoothing n (x, y) =
      copulaKernel ρ ((copulaRule hρ Q₀ ha).opinion n x) y := by
  rw [copulaRule_smoothing, copulaRows_apply ρ (continuous_cdf_opinion hρ ha hQ₀ n x)]

theorem copulaRule_sectR (hQ₀ : Continuous (cdf Q₀)) (n : ℕ) (x : Fin n → ℝ) :
    ((copulaRule hρ Q₀ ha).smoothing n).sectR x =
      copulaKernel ρ ((copulaRule hρ Q₀ ha).opinion n x) := by
  ext y : 1
  rw [Kernel.sectR_apply, copulaRule_smoothing_apply hρ ha hQ₀]



theorem copulaRule_update (hQ₀ : Continuous (cdf Q₀)) (n : ℕ) (x : Fin n → ℝ) (y : ℝ) :
    (copulaRule hρ Q₀ ha).opinion (n + 1) (Fin.snoc (α := fun _ => ℝ) x y) =
      ENNReal.ofReal (1 - (a + n + 1)⁻¹) • (copulaRule hρ Q₀ ha).opinion n x +
        ENNReal.ofReal (a + n + 1)⁻¹ • copulaKernel ρ ((copulaRule hρ Q₀ ha).opinion n x) y := by
  rw [(copulaRule hρ Q₀ ha).update, copulaRule_smoothing_apply hρ ha hQ₀]




theorem copulaRule_cdf_update (hQ₀ : Continuous (cdf Q₀)) (n : ℕ) (h : Fin n → ℝ) {x y : ℝ}
    (hx : cdf ((copulaRule hρ Q₀ ha).opinion n h) x ∈ Ioo (0 : ℝ) 1)
    (hy : cdf ((copulaRule hρ Q₀ ha).opinion n h) y ∈ Ioo (0 : ℝ) 1) :
    cdf ((copulaRule hρ Q₀ ha).opinion (n + 1) (Fin.snoc (α := fun _ => ℝ) h x)) y =
      (1 - (a + n + 1)⁻¹) * cdf ((copulaRule hρ Q₀ ha).opinion n h) y +
        (a + n + 1)⁻¹ * stdCDF ((normalScore ((copulaRule hρ Q₀ ha).opinion n h) y -
          ρ * normalScore ((copulaRule hρ Q₀ ha).opinion n h) x) / √(1 - ρ ^ 2)) := by
  obtain ⟨h0, h1⟩ := Policy.gain_mem ha n
  have h2 := copulaKernel_Iic (continuous_cdf_opinion hρ ha hQ₀ n h) hρ hx hy
  rw [cdf_eq_real, cdf_eq_real, copulaRule_update hρ ha hQ₀, measureReal_def, add_apply, smul_apply,
    smul_apply, h2, smul_eq_mul, smul_eq_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 h1),
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (stdCDF_pos _).le, measureReal_def]

 
theorem copulaRule_zero (hQ₀ : Continuous (cdf Q₀)) :
    ∀ n (x : Fin n → ℝ), (copulaRule (ρ := 0) (by simp) Q₀ ha).opinion n x = Q₀
  | 0, x => rfl
  | n + 1, x => by
    have h1 := copulaRule_update (ρ := 0) (by simp) ha hQ₀ n (Fin.init x) (x (Fin.last n))
    obtain ⟨h2, h3⟩ := Policy.gain_mem ha n
    rw [Fin.snoc_init_self, copulaKernel_zero, copulaRule_zero hQ₀ n, ← add_smul,
      ofReal_one_sub_add h2 h3, one_smul] at h1
    exact h1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : ℝ → H}



theorem copulaRule_loss_pos (hQ₀ : Continuous (cdf Q₀)) (n : ℕ) (x : Fin n → ℝ)
    (hΦ : MemLp Φ 2 ((copulaRule hρ Q₀ ha).opinion n x))
    (hV : 0 < featureVariance ((copulaRule hρ Q₀ ha).opinion n x) Φ) :
    0 < kernelLoss ((copulaRule hρ Q₀ ha).opinion n x)
      (((copulaRule hρ Q₀ ha).smoothing n).sectR x) Φ := by
  rw [copulaRule_sectR hρ ha hQ₀]
  exact copula_loss_pos (continuous_cdf_opinion hρ ha hQ₀ n x) hρ hΦ hV

end Rule

end CovarianceLoss.ModelClass
