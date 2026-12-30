import CovarianceLoss.GeneralGains.DirectingMean
import CovarianceLoss.GeneralGains.ForecastLimit
import CovarianceLoss.GeneralGains.GainSums
import CovarianceLoss.GeneralGains.RegularConditional


















namespace CovarianceLoss.GeneralGains

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.FixedKernel CovarianceLoss.StationaryPrediction
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E]




structure IsKernelRule (P : Measure (ℕ → E)) (Q : ∀ n, Kernel (Fin n → E) E) (α : Kernel E E)
    (q : ℕ → ℝ) : Prop where
  predicts : ∀ n, HasCondDistrib (fun ω => ω n) (samplePrefix n) (Q n) P
  update : ∀ n, ∀ᵐ ω ∂P, Q (n + 1) (samplePrefix (n + 1) ω) =
    ENNReal.ofReal (q n) • Q n (samplePrefix n ω) + ENNReal.ofReal (1 - q n) • α (ω n)
  regular : IsRegularConditional (P.map fun ω => ω 0) α

 
noncomputable def lastDrawKernel (α : Kernel E E) (n : ℕ) : Kernel ((Fin n → E) × E) E :=
  α.comap Prod.snd measurable_snd

theorem lastDrawKernel_apply (α : Kernel E E) (n : ℕ) (p : (Fin n → E) × E) :
    lastDrawKernel α n p = α p.2 := rfl

instance (α : Kernel E E) [IsMarkovKernel α] (n : ℕ) : IsMarkovKernel (lastDrawKernel α n) :=
  ⟨fun p => by rw [lastDrawKernel_apply]; infer_instance⟩

 
noncomputable def limitCovariance {ι : Type*} (α : Kernel E E) (m : Measure E) (φ : ι → E → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ y, cellMean α (φ i) y * cellMean α (φ j) y ∂m -
    (∫ y, φ i y ∂m) * ∫ y, φ j y ∂m

 
noncomputable def predictiveErrors {ι : Type*} (Q : ∀ n, Kernel (Fin n → E) E)
    (M : Kernel (ℕ → E) E) (d : ℕ → ℝ) (φ : ι → E → ℝ) (n : ℕ) (ω : ℕ → E) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => d n * (forecast Q (φ i) n ω - ∫ y, φ i y ∂M ω)

variable {P : Measure (ℕ → E)} {Q : ∀ n, Kernel (Fin n → E) E} {α : Kernel E E}
  {M : Kernel (ℕ → E) E} {q d : ℕ → ℝ} {f g : E → ℝ} {C c : ℝ}

theorem predictiveErrors_eq {ι : Type*} (φ : ι → E → ℝ) (n : ℕ) (ω : ℕ → E) :
    predictiveErrors Q M d φ n ω =
      scaledErrors Q (fun n => -d n) φ (fun i ω => ∫ y, φ i y ∂M ω) n ω := by
  rw [predictiveErrors, scaledErrors]
  congr 1
  funext i
  ring

theorem IsScale.neg {γ b : ℕ → ℝ} (h : IsScale γ b c) : IsScale γ (fun n => -b n) c := by
  refine ⟨h.summable, ?_, ?_⟩
  · simpa only [neg_sq] using h.variance
  · simpa only [abs_neg] using h.negligible

namespace IsKernelRule

variable [IsProbabilityMeasure P] [∀ n, IsMarkovKernel (Q n)] [IsMarkovKernel α]

omit [IsMarkovKernel α] in
 
theorem map_draw_apply (h : IsKernelRule P Q α q) (n : ℕ) {A : Set E} (hA : MeasurableSet A) :
    P.map (fun ω => ω n) A = ∫⁻ ω, Q n (samplePrefix n ω) A ∂P := by
  have h1 := lintegral_next (h.predicts n) (f := fun _ y => A.indicator 1 y)
    ((measurable_one.indicator hA).comp measurable_snd)
  simp only [lintegral_indicator_one hA] at h1
  rw [← h1, Measure.map_apply (measurable_pi_apply n) hA,
    ← lintegral_indicator_one (measurable_pi_apply n hA)]
  rfl

variable [StandardBorelSpace E]

 
theorem map_eq_and_invariant (h : IsKernelRule P Q α q) (h0 : ∀ n, 0 ≤ q n) (h1 : ∀ n, q n ≤ 1)
    (n : ℕ) : P.map (fun ω => ω n) = P.map (fun ω => ω 0) ∧
      ∀ᵐ ω ∂P, α ∘ₘ Q n (samplePrefix n ω) = Q n (samplePrefix n ω) := by
  have hν : IsProbabilityMeasure (P.map fun ω : ℕ → E => ω 0) := inferInstance
  obtain ⟨h2, h3⟩ := isRegularConditional_iff.1 h.regular
  induction n with
  | zero =>
    refine ⟨rfl, ae_of_all _ fun ω => ?_⟩
    have h4 : Q 0 (samplePrefix 0 ω) = P.map fun ω => ω 0 := by
      refine Measure.ext fun A hA => ?_
      have h5 (ω' : ℕ → E) : samplePrefix 0 ω' = samplePrefix 0 ω := Subsingleton.elim _ _
      simp only [h.map_draw_apply 0 hA, h5, lintegral_const, measure_univ, mul_one]
    rw [h4, h2]
  | succ n ih =>
    have h4 : ∀ᵐ ω ∂P, α ∘ₘ α (ω n) = α (ω n) := by
      have h5 : ∀ᵐ x ∂(P.map fun ω => ω n), α ∘ₘ α x = α x := by rwa [ih.1]
      exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h5
    refine ⟨Measure.ext fun A hA => ?_, ?_⟩
    · have h5 : ∫⁻ ω, Q (n + 1) (samplePrefix (n + 1) ω) A ∂P =
          ∫⁻ ω, (ENNReal.ofReal (q n) * Q n (samplePrefix n ω) A +
            ENNReal.ofReal (1 - q n) * α (ω n) A) ∂P :=
        lintegral_congr_ae <| (h.update n).mono fun ω hω => by
          simp only [hω, add_apply, smul_apply, smul_eq_mul]
      have h6 : ∫⁻ ω, α (ω n) A ∂P = P.map (fun ω => ω 0) A := by
        have h7 := lintegral_map (μ := P) (α.measurable_coe hA) (measurable_pi_apply n)
        rw [ih.1, ← Measure.bind_apply hA α.aemeasurable, h2] at h7
        exact h7.symm
      have h8 : Measurable fun ω : ℕ → E => Q n (samplePrefix n ω) A :=
        ((Q n).measurable_coe hA).comp (measurable_samplePrefix n)
      have h9 : Measurable fun ω : ℕ → E => α (ω n) A :=
        (α.measurable_coe hA).comp (measurable_pi_apply n)
      rw [h.map_draw_apply (n + 1) hA, h5, lintegral_add_left (h8.const_mul _),
        lintegral_const_mul _ h8, lintegral_const_mul _ h9, ← h.map_draw_apply n hA, ih.1, h6,
        ← add_mul, ← ENNReal.ofReal_add (h0 n) (sub_nonneg.2 (h1 n)), add_sub_cancel,
        ENNReal.ofReal_one, one_mul]
    · filter_upwards [h.update n, ih.2, h4] with ω h5 h6 h7
      rw [h5, Measure.comp_add, Measure.comp_smul, Measure.comp_smul, h6, h7]

 
theorem gainRecursion (h : IsKernelRule P Q α q) (h0 : ∀ n, 0 ≤ q n) (h1 : ∀ n, q n ≤ 1) :
    GainRecursion P Q (lastDrawKernel α) fun n => 1 - q n where
  nonneg n := sub_nonneg.2 (h1 n)
  le_one n := sub_le_self _ (h0 n)
  predicts := h.predicts
  update n := (h.update n).mono fun ω hω => by
    rw [hω, sub_sub_cancel, lastDrawKernel_apply]
  invariant n := (h.map_eq_and_invariant h0 h1 n).2.mono fun ω hω => by
    have h2 : (lastDrawKernel α n).sectR (samplePrefix n ω) = α := by
      ext x : 1
      rw [Kernel.sectR_apply, lastDrawKernel_apply]
    rw [h2, hω]

 
theorem exists_isDirectingMeasure [Nonempty E] (h : IsKernelRule P Q α q) (h0 : ∀ n, 0 ≤ q n)
    (h1 : ∀ n, q n ≤ 1) :
    ∃ M : Kernel (ℕ → E) E, IsMarkovKernel M ∧ IsDirectingMeasure P Q M :=
  Intervention.exists_directing_measure h.predicts (h.gainRecursion h0 h1).isCid

variable [IsMarkovKernel M]

 
theorem ae_tendsto_rowCovariance (h : IsKernelRule P Q α q) (h0 : ∀ n, 0 ≤ q n)
    (h1 : ∀ n, q n ≤ 1) (hM : IsDirectingMeasure P Q M) (hf : Measurable f) (hC : ∀ y, |f y| ≤ C)
    (hg : Measurable g) (hC' : ∀ y, |g y| ≤ C) : ∀ᵐ ω ∂P, Tendsto (fun n =>
      rowCovariance Q (lastDrawKernel α) f g n ω) atTop
        (𝓝 (∫ y, cellMean α f y * cellMean α g y ∂M ω - (∫ y, f y ∂M ω) * ∫ y, g y ∂M ω)) := by
  have hm {f : E → ℝ} (hf : Measurable f) : Measurable (cellMean α f) := measurable_cellMean hf
  have hb {f : E → ℝ} (hC : ∀ y, |f y| ≤ C) (y : E) : |cellMean α f y| ≤ C := abs_cellMean_le hC y
  have hC2 (y : E) : |cellMean α f y * cellMean α g y| ≤ C * C := by
    rw [abs_mul]
    exact mul_le_mul (hb hC y) (hb hC' y) (abs_nonneg _) ((abs_nonneg _).trans (hb hC y))
  have hmean {f : E → ℝ} (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) : ∀ᵐ ω ∂P, ∀ n,
      ∫ y, cellMean α f y ∂Q n (samplePrefix n ω) = forecast Q f n ω :=
    ae_all_iff.2 fun n => (h.gainRecursion h0 h1).ae_integral_rowMean hf hC n
  filter_upwards [ae_tendsto_forecast hM ((hm hf).mul (hm hg)) hC2, ae_tendsto_forecast hM hf hC,
    ae_tendsto_forecast hM hg hC', hmean hf hC, hmean hg hC'] with ω h2 h3 h4 h5 h6
  refine (h2.sub (h3.mul h4)).congr fun n => ?_
  have hL {f : E → ℝ} (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) :
      MemLp (cellMean α f) 2 (Q n (samplePrefix n ω)) :=
    .of_bound (hm hf).aestronglyMeasurable C (ae_of_all _ (hb hC))
  have h7 := covariance_eq_sub (hL hf hC) (hL hg hC')
  rw [covariance, h5 n, h6 n] at h7
  exact h7.symm

end IsKernelRule

end CovarianceLoss.GeneralGains
