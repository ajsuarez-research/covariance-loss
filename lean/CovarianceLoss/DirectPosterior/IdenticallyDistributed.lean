import CovarianceLoss.DirectPosterior.SquareMartingale
import CovarianceLoss.GaussianInterval.HarmonicContinuation





















namespace CovarianceLoss.DirectPosterior

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal

section Integral

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

 
theorem enorm_integral_sq_le (p : Measure E) [IsProbabilityMeasure p] {Φ : E → F}
    (hΦ : AEStronglyMeasurable Φ p) : ‖∫ e, Φ e ∂p‖ₑ ^ 2 ≤ ∫⁻ e, ‖Φ e‖ₑ ^ 2 ∂p := by
  have h1 : ‖∫ e, Φ e ∂p‖ₑ ≤ eLpNorm Φ 2 p := by
    refine (eNorm_integral_le_lintegral_eNorm Φ).trans ?_
    rw [← eLpNorm_one_eq_lintegral_eNorm hΦ]
    exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have h2 : eLpNorm Φ 2 p ^ 2 = ∫⁻ e, ‖Φ e‖ₑ ^ 2 ∂p := by
    have h3 := eLpNorm_nnreal_pow_eq_lintegral (f := Φ) (μ := p) (p := 2) two_ne_zero hΦ
    simpa using h3
  exact (pow_le_pow_left h1 2).trans h2.le

 
theorem integral_mixture {A : Type*} [MeasurableSpace A] {p : Measure A} [SFinite p]
    {κ : Kernel A E} [IsSFiniteKernel κ] {Φ : E → F} (hi : Integrable Φ (κ ∘ₘ p)) :
    ∫ e, Φ e ∂(κ ∘ₘ p) = ∫ a, ∫ e, Φ e ∂κ a ∂p := by
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi, Kernel.const_apply]

variable {Ω Y : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [mY : MeasurableSpace Y] [StandardBorelSpace E] [Nonempty E] [CompleteSpace F]

 
theorem condExp_of_condDistrib {Z : Ω → Y} {W : Ω → E} {κ : Kernel Y E} [IsMarkovKernel κ]
    (hZ : Measurable Z) (hW : Measurable W) (h : HasCondDistrib W Z κ μ) {g : Y × E → F}
    (hg : StronglyMeasurable g) (hi : Integrable (fun ω => g (Z ω, W ω)) μ) :
    μ[fun ω => g (Z ω, W ω) | mY.comap Z] =ᵐ[μ] fun ω => ∫ e, g (Z ω, e) ∂κ (Z ω) := by
  have h1 := condExp_prod_ae_eq_integral_condDistrib hZ hW.aemeasurable hg hi
  have h2 := ae_of_ae_map hZ.aemeasurable
    ((hasCondDistrib_iff_condDistrib_ae_eq hZ.aemeasurable hW.aemeasurable).mp h)
  filter_upwards [h1, h2] with ω h3 h4
  rw [h3, h4]

end Integral

universe u

variable {X E : Type u} [MeasurableSpace X] [MeasurableSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

 
noncomputable def nextOpinion (q : (k : ℕ) → Kernel (History X E k) E) (k : ℕ)
    (z : History X E k) : Kernel E E :=
  (q (k + 1)).comap (fun y => append (z, y)) (measurable_append.comp measurable_prodMk_left)

instance nextOpinion_markov (q : (k : ℕ) → Kernel (History X E k) E) [∀ k, IsMarkovKernel (q k)]
    (k : ℕ) (z : History X E k) : IsMarkovKernel (nextOpinion q k z) := by
  unfold nextOpinion
  infer_instance



def IsCid (q : (k : ℕ) → Kernel (History X E k) E) : Prop :=
  ∀ k z, nextOpinion q k z ∘ₘ q k z = q k z

 
noncomputable def pathOpinion (q : (k : ℕ) → Kernel (History X E k) E) [∀ k, IsMarkovKernel (q k)]
    (x : X) (k : ℕ) (y : ℕ → E) : ProbabilityMeasure E :=
  ⟨q k (withStart x k y), inferInstance⟩

 
noncomputable def featureMean (q : (k : ℕ) → Kernel (History X E k) E) (Φ : E → F) (x : X) (k : ℕ)
    (y : ℕ → E) : F :=
  ∫ e, Φ e ∂q k (withStart x k y)

omit [MeasurableSpace X] [MeasurableSpace E] in
theorem withStart_zero_eq (x : X) (y : ℕ → E) : withStart x 0 y = start x :=
  Prod.ext rfl (Subsingleton.elim _ _)

variable {q : (k : ℕ) → Kernel (History X E k) E}

theorem stronglyMeasurable_featureMean {Φ : E → F} (hΦ : StronglyMeasurable Φ) (x : X) (k : ℕ) :
    StronglyMeasurable[futureFiltration E x k] (featureMean q Φ x k) :=
  (hΦ.integral_kernel (κ := q k)).comp_measurable
    (show Measurable[futureFiltration E x k] (withStart x k : (ℕ → E) → _) from
      Measurable.of_comap_le le_rfl)

variable [∀ k, IsMarkovKernel (q k)]

 
theorem isCid_of_harmonicSteps {r : (k : ℕ) → Kernel (History X E k × E) E} {s : ℝ} (hs : 0 ≤ s)
    (h : HarmonicSteps q r s) : IsCid q := by
  intro k z
  have h1 : 1 ≤ s + k + 1 := le_add_of_nonneg_left (by positivity)
  have h2 : (s + k + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h3 : 0 ≤ (s + k + 1)⁻¹ := by positivity
  ext A hA
  have h4 : ∫⁻ y, r k (z, y) A ∂q k z = q k z A := by
    have h5 := congrArg (fun p : Measure E => p A) (h.invariant k z)
    simp only [Measure.bind_apply hA (Kernel.aemeasurable _), Kernel.sectR_apply] at h5
    exact h5
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp only [nextOpinion, Kernel.comap_apply, h.update, add_apply, smul_apply,
    smul_eq_mul]
  have h6 : Measurable fun y => r k (z, y) A :=
    (Kernel.measurable_coe (r k) hA).comp measurable_prodMk_left
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ h6, h4, ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.2 h2) h3,
    sub_add_cancel, ENNReal.ofReal_one, one_mul]

namespace IsCid

omit [∀ k, IsMarkovKernel (q k)] in
theorem lintegral_next (h : IsCid q) {f : E → ℝ≥0∞} (hf : Measurable f) (k : ℕ)
    (z : History X E k) :
    ∫⁻ y, ∫⁻ e, f e ∂q (k + 1) (append (z, y)) ∂q k z = ∫⁻ e, f e ∂q k z := by
  conv_rhs => rw [← h k z, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  rfl

 
theorem lintegral_opinion (h : IsCid q) (x : X) {f : E → ℝ≥0∞} (hf : Measurable f) (k : ℕ) :
    ∫⁻ y, ∫⁻ e, f e ∂q k (withStart x k y) ∂continuation q x = ∫⁻ e, f e ∂q 0 (start x) := by
  induction k with
  | zero => simp [withStart_zero_eq]
  | succ k ih =>
    rw [← ih]
    simp only [withStart_succ]
    rw [test_conditional (continuation_draw q x k)
      (f := fun p => ∫⁻ e, f e ∂q (k + 1) (append p)) (hf.lintegral_kernel.comp measurable_append)]
    exact lintegral_congr fun y => h.lintegral_next hf k _

omit [NormedSpace ℝ F] in
theorem ae_integrable (h : IsCid q) (x : X) {Φ : E → F} (hΦ : StronglyMeasurable Φ)
    (hi : Integrable Φ (q 0 (start x))) (k : ℕ) :
    ∀ᵐ y ∂continuation q x, Integrable Φ (q k (withStart x k y)) := by
  have h1 := h.lintegral_opinion x hΦ.eNorm k
  have h2 := ae_lt_top (hΦ.eNorm.lintegral_kernel.comp (measurable_withStart x k))
    (h1.trans_lt hi.2).ne
  filter_upwards [h2] with y hy
  exact ⟨hΦ.aestronglyMeasurable, hy⟩

theorem integrable_featureMean (h : IsCid q) (x : X) {Φ : E → F} (hΦ : StronglyMeasurable Φ)
    (hi : Integrable Φ (q 0 (start x))) (k : ℕ) :
    Integrable (featureMean q Φ x k) (continuation q x) := by
  refine ⟨((stronglyMeasurable_featureMean hΦ x k).mono
    ((futureFiltration E x).le k)).aestronglyMeasurable, ?_⟩
  refine (lintegral_mono fun y => eNorm_integral_le_lintegral_eNorm Φ).trans_lt ?_
  rw [h.lintegral_opinion x hΦ.eNorm k]
  exact hi.2

section Martingale

variable [StandardBorelSpace E] [Nonempty E] [CompleteSpace F]

 
theorem martingale_featureMean (h : IsCid q) (x : X) {Φ : E → F} (hΦ : StronglyMeasurable Φ)
    (hi : Integrable Φ (q 0 (start x))) :
    Martingale (featureMean q Φ x) (futureFiltration E x) (continuation q x) := by
  refine martingale_nat (stronglyMeasurable_featureMean hΦ x) (h.integrable_featureMean x hΦ hi)
    fun k => ?_
  have h1 : (fun y : ℕ → E => ∫ e, Φ e ∂q (k + 1) (append (withStart x k y, y k))) =
      featureMean q Φ x (k + 1) := by
    funext y
    rw [featureMean, withStart_succ]
  have h2 := condExp_of_condDistrib (measurable_withStart x k) (measurable_pi_apply k)
    (continuation_draw q x k) (g := fun p => ∫ e, Φ e ∂q (k + 1) (append p))
    ((hΦ.integral_kernel (κ := q (k + 1))).comp_measurable measurable_append)
    (by rw [h1]; exact h.integrable_featureMean x hΦ hi (k + 1))
  rw [h1] at h2
  filter_upwards [h2, h.ae_integrable x hΦ hi k] with y hy hy'
  have h3 := integral_mixture (κ := nextOpinion q k (withStart x k y))
    (p := q k (withStart x k y)) (Φ := Φ) (by rwa [h k _])
  rw [h k _] at h3
  exact h3.trans hy.symm

 
theorem martingale_measureReal (h : IsCid q) (x : X) {A : Set E} (hA : MeasurableSet A) :
    Martingale (fun k y => (pathOpinion q x k y : Measure E).real A) (futureFiltration E x)
      (continuation q x) := by
  have h1 := h.martingale_featureMean x (Φ := A.indicator fun _ => (1 : ℝ))
    (stronglyMeasurable_const.indicator hA) ((integrable_const 1).indicator hA)
  have h2 : featureMean q (A.indicator fun _ => (1 : ℝ)) x =
      fun k y => (pathOpinion q x k y : Measure E).real A := by
    funext k y
    rw [featureMean, integral_indicator_const _ hA, smul_eq_mul, mul_one]
    rfl
  rwa [h2] at h1

end Martingale

section Limit

variable [StandardBorelSpace E] [Nonempty E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : E → H}

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
 
theorem lintegral_featureMean_sq_le (h : IsCid q) (x : X) (hΦ : StronglyMeasurable Φ) (k : ℕ) :
    ∫⁻ y, ‖featureMean q Φ x k y‖ₑ ^ 2 ∂continuation q x ≤ ∫⁻ e, ‖Φ e‖ₑ ^ 2 ∂q 0 (start x) := by
  rw [← h.lintegral_opinion x (hΦ.eNorm.pow_const 2) k]
  exact lintegral_mono fun y => enorm_integral_sq_le _ hΦ.aestronglyMeasurable

 
theorem exists_feature_limit [TopologicalSpace.SeparableSpace H] (h : IsCid q) (x : X)
    (hΦ : StronglyMeasurable Φ) (h2 : MemLp Φ 2 (q 0 (start x))) :
    ∃ Θ : (ℕ → E) → H, StronglyMeasurable[⨆ k, futureFiltration E x k] Θ ∧
      MemLp Θ 2 (continuation q x) ∧
      (∀ k, featureMean q Φ x k =ᵐ[continuation q x]
        (continuation q x)[Θ | futureFiltration E x k]) ∧
      (∀ᵐ y ∂continuation q x, Tendsto (fun k => featureMean q Φ x k y) atTop (𝓝 (Θ y))) ∧
      Tendsto (fun k => ∫ y, ‖featureMean q Φ x k y - Θ y‖ ^ 2 ∂continuation q x) atTop (𝓝 0) := by
  have h3 : ∫⁻ e, ‖Φ e‖ₑ ^ 2 ∂q 0 (start x) < ∞ := by
    have h4 := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
    have h5 := h4.2
    refine lt_of_eq_of_lt (lintegral_congr fun e => ?_) h5
    rw [eNorm_pow, eNorm_norm]
  have h6 (k : ℕ) : MemLp (featureMean q Φ x k) 2 (continuation q x) := by
    have h7 := ((stronglyMeasurable_featureMean (q := q) hΦ x k).mono
      ((futureFiltration E x).le k)).aestronglyMeasurable (μ := continuation q x)
    refine (memLp_two_iff_integrable_sq_norm h7).2 ⟨(h7.norm.pow 2), ?_⟩
    refine lt_of_eq_of_lt (lintegral_congr fun y => ?_)
      ((h.lintegral_featureMean_sq_le x hΦ k).trans_lt h3)
    rw [eNorm_pow, eNorm_norm]
  refine exists_limit_of_bounded_sq (h.martingale_featureMean x hΦ (h2.integrable one_le_two)) h6
    (C := (∫⁻ e, ‖Φ e‖ₑ ^ 2 ∂q 0 (start x)).toReal) fun k => ?_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity)
    ((h6 k).integrable_norm_pow two_ne_zero).1]
  refine ENNReal.toReal_mono h3.ne ((lintegral_mono fun y => ?_).trans
    (h.lintegral_featureMean_sq_le x hΦ k))
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]



theorem exists_bounded_feature_limit [TopologicalSpace.SeparableSpace H] (h : IsCid q) (x : X)
    (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB : ∀ e, ‖Φ e‖ ≤ B) :
    ∃ Θ : (ℕ → E) → H, StronglyMeasurable[⨆ k, futureFiltration E x k] Θ ∧
      (∀ᵐ y ∂continuation q x, ‖Θ y‖ ≤ B) ∧
      (∀ᵐ y ∂continuation q x, Tendsto (fun k => featureMean q Φ x k y) atTop (𝓝 (Θ y))) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
        Tendsto (fun k => eLpNorm (featureMean q Φ x k - Θ) p (continuation q x)) atTop (𝓝 0) := by
  obtain ⟨Θ, hm, _, hcl, hlim, _⟩ := h.exists_feature_limit x hΦ
    (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB))
  have h1 (k : ℕ) (y : ℕ → E) : ‖featureMean q Φ x k y‖ ≤ B := by
    have h2 := norm_integral_le_of_norm_le_const (μ := q k (withStart x k y)) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h2
  have h3 : ∀ᵐ y ∂continuation q x, ‖Θ y‖ ≤ B := by
    filter_upwards [hlim] with y hy
    exact le_of_tendsto hy.norm (Eventually.of_forall fun k => h1 k y)
  have htop : ⨆ k, futureFiltration E x k ≤ MeasurableSpace.pi :=
    iSup_le (futureFiltration E x).le
  refine ⟨Θ, hm, h3, hlim, fun p hp hfin => ?_⟩
  have h4 : MemLp Θ p (continuation q x) :=
    MemLp.of_bound (hm.mono htop).aestronglyMeasurable B h3
  have h5 := tendsto_Lp_condExp (futureFiltration E x) hp hfin h4
  refine h5.congr fun k => eLpNorm_congr_ae ?_
  rw [condExp_of_stronglyMeasurable htop hm (h4.integrable hp)]
  exact (hcl k).symm.sub EventuallyEq.rfl

end Limit

end IsCid

end CovarianceLoss.DirectPosterior
