import CovarianceLoss.ContinuationPrefix
import CovarianceLoss.GaussianInterval.StoppedTest
import CovarianceLoss.Interior.Centering
import CovarianceLoss.Interior.WindowMoments
import CovarianceLoss.SpectralCollapse.CredibleBall














namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.Interior
open scoped ENNReal Topology InnerProductSpace

universe u

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {B : ℝ}

 
noncomputable def meanFeature (Φ : E → H) (m : ℕ) (z : Fin m → E) : H := ∫ y, Φ y ∂R.opinion m z

theorem stronglyMeasurable_meanFeature (hΦ : StronglyMeasurable Φ) (m : ℕ) :
    StronglyMeasurable (R.meanFeature Φ m) :=
  hΦ.integral_kernel (κ := R.opinion m)

theorem norm_meanFeature_le (hB : ∀ y, ‖Φ y‖ ≤ B) (m : ℕ) (z : Fin m → E) :
    ‖R.meanFeature Φ m z‖ ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := R.opinion m z) (ae_of_all _ hB)
  rwa [probReal_univ, mul_one] at h

section Step

variable (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)

include ha hΦ hB

 
theorem meanFeature_snoc_sub (m : ℕ) (z : Fin m → E) (y : E) :
    R.meanFeature Φ (m + 1) (Fin.snoc (α := fun _ => E) z y) - R.meanFeature Φ m z =
      (a + m + 1)⁻¹ • (∫ w, Φ w ∂(R.smoothing m).sectR z y - R.meanFeature Φ m z) := by
  have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable Φ q :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 : (1 : ℝ) ≤ a + m + 1 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  rw [Kernel.sectR_apply]
  exact harmonic_feature_step (Φ := Φ) (by positivity) (inv_le_one_of_one_le₀ h1)
    (R.update m z y) (hi _) (hi _)

 
theorem norm_meanFeature_snoc_sub_le (m : ℕ) (z : Fin m → E) (y : E) :
    ‖R.meanFeature Φ (m + 1) (Fin.snoc (α := fun _ => E) z y) - R.meanFeature Φ m z‖ ≤
      2 * B / (a + m + 1) := by
  have h1 : ‖∫ w, Φ w ∂(R.smoothing m).sectR z y‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := (R.smoothing m).sectR z y)
      (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  rw [R.meanFeature_snoc_sub ha hΦ hB, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by positivity)
  linarith [R.norm_meanFeature_le hB m z]

variable [CompleteSpace H]

 
theorem integral_meanFeature_snoc_sub (m : ℕ) (z : Fin m → E) :
    ∫ y, (R.meanFeature Φ (m + 1) (Fin.snoc (α := fun _ => E) z y) - R.meanFeature Φ m z)
      ∂R.opinion m z = 0 := by
  have hi (q : Measure E) [IsProbabilityMeasure q] : Integrable Φ q :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have hK : Integrable (fun y => ∫ w, Φ w ∂(R.smoothing m).sectR z y) (R.opinion m z) :=
    Integrable.of_bound (hΦ.integral_kernel (κ := (R.smoothing m).sectR z)).aestronglyMeasurable B
      (ae_of_all _ fun y => by
        have h := norm_integral_le_of_norm_le_const (μ := (R.smoothing m).sectR z y)
          (ae_of_all _ hB)
        rwa [probReal_univ, mul_one] at h)
  simp only [R.meanFeature_snoc_sub ha hΦ hB]
  rw [integral_smul, integral_sub hK (integrable_const _),
    invariant_average (R.invariant m z) (hi _), integral_const, probReal_univ, one_smul,
    meanFeature, sub_self, smul_zero]

 
theorem integral_sq_meanFeature_snoc_sub_le (m : ℕ) (z : Fin m → E) :
    ∫ y, ‖R.meanFeature Φ (m + 1) (Fin.snoc (α := fun _ => E) z y) - R.meanFeature Φ m z‖ ^ 2
      ∂R.opinion m z ≤ featureVariance (R.opinion m z) Φ / (a + m + 1) ^ 2 := by
  have hi : MemLp Φ 2 (R.opinion m z) :=
    MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  simp only [R.meanFeature_snoc_sub ha hΦ hB]
  refine (invariant_step_variance (R.invariant m z) hi (a + m + 1)).le.trans ?_
  exact div_le_div_of_nonneg_right (sub_le_self _ (invariant_variance (R.invariant m z) hi).2.2.2.1)
    (by positivity)



theorem integral_featureVariance_snoc (m : ℕ) (z : Fin m → E) :
    ∫ y, featureVariance (R.opinion (m + 1) (Fin.snoc (α := fun _ => E) z y)) Φ ∂R.opinion m z =
      featureVariance (R.opinion m z) Φ - ∫ y, ‖R.meanFeature Φ (m + 1)
        (Fin.snoc (α := fun _ => E) z y) - R.meanFeature Φ m z‖ ^ 2 ∂R.opinion m z := by
  set q := R.opinion m z with hq
  set D : E → H := fun y =>
    R.meanFeature Φ (m + 1) (Fin.snoc (α := fun _ => E) z y) - R.meanFeature Φ m z with hD
  have hsn : Measurable fun y : E => (Fin.snoc (α := fun _ => E) z y : Fin (m + 1) → E) :=
    (measurable_snoc m).comp measurable_prodMk_left
  have hDm : StronglyMeasurable D :=
    ((R.stronglyMeasurable_meanFeature hΦ (m + 1)).comp_measurable hsn).sub
      stronglyMeasurable_const
  have hDb (y : E) : ‖D y‖ ≤ 2 * B / (a + m + 1) := R.norm_meanFeature_snoc_sub_le ha hΦ hB m z y
  have hDi : Integrable D q := Integrable.of_bound hDm.aestronglyMeasurable _ (ae_of_all _ hDb)
  have hD2 : Integrable (fun y => ‖D y‖ ^ 2) q :=
    (MemLp.of_bound (p := 2) hDm.aestronglyMeasurable _ (ae_of_all _ hDb)).norm.integrable_sq
  have hN : StronglyMeasurable fun y => ‖Φ y‖ ^ 2 := hΦ.norm.pow 2
  have hNb (y : E) : ‖‖Φ y‖ ^ 2‖ ≤ B ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB y) 2
  have h1 := R.integral_meanFeature_snoc_sub ha hN hNb m z
  have h2 := R.integral_meanFeature_snoc_sub ha hΦ hB m z
  have hNi : Integrable (fun y => R.meanFeature (fun w => ‖Φ w‖ ^ 2) (m + 1)
      (Fin.snoc (α := fun _ => E) z y) - R.meanFeature (fun w => ‖Φ w‖ ^ 2) m z) q :=
    Integrable.of_bound (((R.stronglyMeasurable_meanFeature hN (m + 1)).comp_measurable hsn).sub
      stronglyMeasurable_const).aestronglyMeasurable _
      (ae_of_all _ fun y => R.norm_meanFeature_snoc_sub_le ha hN hNb m z y)
  have h3 (y : E) : featureVariance (R.opinion (m + 1) (Fin.snoc (α := fun _ => E) z y)) Φ =
      featureVariance q Φ + (R.meanFeature (fun w => ‖Φ w‖ ^ 2) (m + 1)
        (Fin.snoc (α := fun _ => E) z y) - R.meanFeature (fun w => ‖Φ w‖ ^ 2) m z) -
        2 * ⟪R.meanFeature Φ m z, D y⟫_ℝ - ‖D y‖ ^ 2 := by
    have h4 : R.meanFeature Φ (m + 1) (Fin.snoc (α := fun _ => E) z y) =
        R.meanFeature Φ m z + D y := by rw [hD, add_sub_cancel]
    have h5 := norm_add_sq_real (R.meanFeature Φ m z) (D y)
    rw [← h4] at h5
    change R.meanFeature (fun w => ‖Φ w‖ ^ 2) (m + 1) (Fin.snoc (α := fun _ => E) z y) -
      ‖R.meanFeature Φ (m + 1) (Fin.snoc (α := fun _ => E) z y)‖ ^ 2 =
        (R.meanFeature (fun w => ‖Φ w‖ ^ 2) m z - ‖R.meanFeature Φ m z‖ ^ 2) + _ - _ - _
    rw [h5]
    ring
  have hin : Integrable (fun y => 2 * ⟪R.meanFeature Φ m z, D y⟫_ℝ) q :=
    (hDi.const_inner _).const_mul 2
  have hi1 : Integrable (fun y => featureVariance q Φ + (R.meanFeature (fun w => ‖Φ w‖ ^ 2) (m + 1)
      (Fin.snoc (α := fun _ => E) z y) - R.meanFeature (fun w => ‖Φ w‖ ^ 2) m z)) q :=
    (integrable_const _).add hNi
  have hi2 : Integrable (fun y => featureVariance q Φ + (R.meanFeature (fun w => ‖Φ w‖ ^ 2) (m + 1)
      (Fin.snoc (α := fun _ => E) z y) - R.meanFeature (fun w => ‖Φ w‖ ^ 2) m z) -
        2 * ⟪R.meanFeature Φ m z, D y⟫_ℝ) q := hi1.sub hin
  simp only [h3]
  rw [integral_sub hi2 hD2, integral_sub hi1 hin, integral_add (integrable_const _) hNi, h1,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_inner hDi, h2,
    inner_zero_right, mul_zero, add_zero, sub_zero]

end Step

section Path

variable [StandardBorelSpace E] [Nonempty E]

 
theorem drawsFrom_specifiedContinuation (n : ℕ) (x : Fin n → E) :
    DrawsFrom (R.specifiedContinuation n x) R.opinion n := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hj : Measurable (joinedPath x) := (measurable_joinedPath n).comp measurable_prodMk_left
  have h : HasCondDistrib (fun y : ℕ → E => y k) (samplePrefix (n + k) ∘ joinedPath x)
      (R.opinion (n + k)) (continuation (R.future n) x) := by
    have he : samplePrefix (n + k) ∘ joinedPath x =
        (fun z : History (Fin n → E) E k => Fin.append z.1 z.2) ∘ withStart x k :=
      funext (prefix_joinedPath n k x)
    rw [he]
    exact (continuation_draw (R.future n) x k).comp_right
  refine ⟨(measurable_prefix_pair (n + k)).aemeasurable, ?_⟩
  rw [R.specifiedContinuation_apply, Measure.map_map (measurable_prefix_pair _) hj,
    Measure.map_map (measurable_samplePrefix _) hj, ← h.map_eq]
  refine congrArg (fun g => (continuation (R.future n) x).map g) (funext fun y => ?_)
  exact Prod.ext rfl (joinedPath_tail x y k)

variable [CompleteSpace H] {ν : Measure (ℕ → E)} [IsProbabilityMeasure ν] {n : ℕ}
  (h : DrawsFrom ν R.opinion n) (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)

 
noncomputable def meanIncrement (Φ : E → H) (m : ℕ) (ω : ℕ → E) : H :=
  R.meanFeature Φ (m + 1) (samplePrefix (m + 1) ω) - R.meanFeature Φ m (samplePrefix m ω)

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
theorem meanIncrement_eq (m : ℕ) (ω : ℕ → E) : R.meanIncrement Φ m ω =
    R.meanFeature Φ (m + 1) (Fin.snoc (α := fun _ => E) (samplePrefix m ω) (ω m)) -
      R.meanFeature Φ m (samplePrefix m ω) := by
  rw [meanIncrement, samplePrefix_succ]

include ha hΦ hB

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
theorem norm_meanIncrement_le (m : ℕ) (ω : ℕ → E) :
    ‖R.meanIncrement Φ m ω‖ ≤ 2 * B / (a + m + 1) := by
  rw [meanIncrement_eq]
  exact R.norm_meanFeature_snoc_sub_le ha hΦ hB m _ _

include h

 
theorem boundedMartingale_meanFeature :
    BoundedMartingale ν (shiftedFiltration E n) (fun k ω =>
      R.meanFeature Φ (n + k) (samplePrefix (n + k) ω) - R.meanFeature Φ n (samplePrefix n ω))
      fun k => 2 * B / (a + (n + k : ℕ) + 1) where
  start := ae_of_all _ fun ω => sub_self _
  adapted k := by
    have h1 (m : ℕ) (hm : m ≤ n + k) : StronglyMeasurable[prefixFiltration E (n + k)]
        fun ω : ℕ → E => R.meanFeature Φ m (samplePrefix m ω) :=
      ((R.stronglyMeasurable_meanFeature hΦ m).comp_measurable
        (comap_measurable (samplePrefix m))).mono ((prefixFiltration E).mono hm)
    exact (h1 _ le_rfl).sub (h1 _ (Nat.le_add_right n k))
  bound k := ae_of_all _ fun ω => by
    rw [sub_sub_sub_cancel_right]
    exact R.norm_meanIncrement_le ha hΦ hB (n + k) ω
  centred k := by
    have h1 (ω : ℕ → E) : R.meanFeature Φ (n + (k + 1)) (samplePrefix (n + (k + 1)) ω) -
        R.meanFeature Φ n (samplePrefix n ω) - (R.meanFeature Φ (n + k) (samplePrefix (n + k) ω) -
          R.meanFeature Φ n (samplePrefix n ω)) =
        (fun z : (Fin (n + k) → E) × E => R.meanFeature Φ (n + k + 1)
          (Fin.snoc (α := fun _ => E) z.1 z.2) - R.meanFeature Φ (n + k) z.1)
          (samplePrefix (n + k) ω, ω (n + k)) := by
      rw [sub_sub_sub_cancel_right]
      exact R.meanIncrement_eq (n + k) ω
    simp only [h1]
    refine (h.condExp_next (Nat.le_add_right n k)
      (((R.stronglyMeasurable_meanFeature hΦ (n + k + 1)).comp_measurable
        (measurable_snoc (n + k))).sub ((R.stronglyMeasurable_meanFeature hΦ
          (n + k)).comp_measurable measurable_fst))
      fun z => R.norm_meanFeature_snoc_sub_le ha hΦ hB (n + k) z.1 z.2).trans
      (ae_of_all _ fun ω => ?_)
    exact R.integral_meanFeature_snoc_sub ha hΦ hB (n + k) _

 
theorem integral_sq_meanFeature_eq_sum (K : ℕ) :
    ∫ ω, ‖R.meanFeature Φ (n + K) (samplePrefix (n + K) ω) -
        R.meanFeature Φ n (samplePrefix n ω)‖ ^ 2 ∂ν =
      ∑ j ∈ Finset.range K, ∫ ω, ‖R.meanIncrement Φ (n + j) ω‖ ^ 2 ∂ν := by
  have hM := R.boundedMartingale_meanFeature h ha hΦ hB
  induction K with
  | zero => simp
  | succ K ih =>
    rw [hM.second_moment_succ K, ih, Finset.sum_range_succ]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [sub_sub_sub_cancel_right]
    rfl

omit [StandardBorelSpace E] [Nonempty E] in



theorem sum_localized_increment_le {G : Set (Fin n → E)} (hG : MeasurableSet G) (K : ℕ) :
    ∑ j ∈ Finset.range K, ∫ ω, G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) *
        ‖R.meanIncrement Φ (n + j) ω‖ ^ 2 ∂ν +
      (∫ ω, G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) *
        featureVariance (R.opinion (n + K) (samplePrefix (n + K) ω)) Φ ∂ν) / (a + n + K + 1) ≤
      (∫ ω, G.indicator (fun _ => (1 : ℝ)) (samplePrefix n ω) *
        featureVariance (R.opinion n (samplePrefix n ω)) Φ ∂ν) / (a + n + 1) := by
  set u : (Fin n → E) → ℝ := G.indicator fun _ => (1 : ℝ) with hu
  have hum : Measurable u := measurable_const.indicator hG
  have hub (z : Fin n → E) : |u z| ≤ 1 := abs_indicator_one_le G z
  have hu0 (z : Fin n → E) : 0 ≤ u z := indicator_nonneg (fun _ _ => zero_le_one) z
  have hVm (m : ℕ) : StronglyMeasurable fun z : Fin m → E => featureVariance (R.opinion m z) Φ :=
    ((hΦ.norm.pow 2).integral_kernel (κ := R.opinion m)).sub
      ((hΦ.integral_kernel (κ := R.opinion m)).norm.pow 2)
  have hV0 (m : ℕ) (z : Fin m → E) : 0 ≤ featureVariance (R.opinion m z) Φ :=
    featureVariance_nonneg hΦ hB _
  have hVb (m : ℕ) (z : Fin m → E) : |featureVariance (R.opinion m z) Φ| ≤ B ^ 2 := by
    rw [abs_of_nonneg (hV0 m z)]
    exact featureVariance_le_sq hB
  set e : ∀ m, (Fin m → E) → ℝ := fun m z => ∫ y, ‖R.meanFeature Φ (m + 1)
    (Fin.snoc (α := fun _ => E) z y) - R.meanFeature Φ m z‖ ^ 2 ∂R.opinion m z with he
  have hgm (m : ℕ) : StronglyMeasurable fun p : (Fin m → E) × E => ‖R.meanFeature Φ (m + 1)
      (Fin.snoc (α := fun _ => E) p.1 p.2) - R.meanFeature Φ m p.1‖ ^ 2 :=
    (((R.stronglyMeasurable_meanFeature hΦ (m + 1)).comp_measurable (measurable_snoc m)).sub
      ((R.stronglyMeasurable_meanFeature hΦ m).comp_measurable measurable_fst)).norm.pow 2
  have hem (m : ℕ) : StronglyMeasurable (e m) := (hgm m).integral_kernel_prod_right'
  have he1 (m : ℕ) (z : Fin m → E) :
      e m z ≤ featureVariance (R.opinion m z) Φ / (a + m + 1) ^ 2 :=
    R.integral_sq_meanFeature_snoc_sub_le ha hΦ hB m z
  have he0 (m : ℕ) (z : Fin m → E) : 0 ≤ e m z := integral_nonneg fun _ => sq_nonneg _
  have heb (m : ℕ) (z : Fin m → E) : |e m z| ≤ B ^ 2 := by
    rw [abs_of_nonneg (he0 m z)]
    refine (he1 m z).trans ((div_le_self (hV0 m z) (one_le_pow₀ ?_)).trans
      ((le_abs_self _).trans (hVb m z)))
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hint {m : ℕ} {f : (Fin m → E) → ℝ} (hf : StronglyMeasurable f) (hfb : ∀ z, |f z| ≤ B ^ 2) :
      Integrable (fun ω : ℕ → E => u (samplePrefix n ω) * f (samplePrefix m ω)) ν := by
    refine Integrable.of_bound (((hum.comp (measurable_samplePrefix n)).stronglyMeasurable.mul
      (hf.comp_measurable (measurable_samplePrefix m))).aestronglyMeasurable) (1 * B ^ 2)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hub _) (hfb _) (abs_nonneg _) zero_le_one
  have h1 (j : ℕ) : ∫ ω, u (samplePrefix n ω) * ‖R.meanIncrement Φ (n + j) ω‖ ^ 2 ∂ν =
      ∫ ω, u (samplePrefix n ω) * e (n + j) (samplePrefix (n + j) ω) ∂ν := by
    have hr : Measurable fun p : (Fin (n + j) → E) × E =>
        fun i : Fin n => p.1 (Fin.castLE (Nat.le_add_right n j) i) :=
      Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_fst
    have h2 := h.integral_next (Nat.le_add_right n j)
      (g := fun p : (Fin (n + j) → E) × E =>
        u (fun i => p.1 (Fin.castLE (Nat.le_add_right n j) i)) * ‖R.meanFeature Φ (n + j + 1)
          (Fin.snoc (α := fun _ => E) p.1 p.2) - R.meanFeature Φ (n + j) p.1‖ ^ 2)
      ((hum.comp hr).stronglyMeasurable.mul (hgm (n + j)))
      (C := 1 * (2 * B / (a + (n + j : ℕ) + 1)) ^ 2) fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hub _) ?_ (abs_nonneg _) zero_le_one
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (R.norm_meanFeature_snoc_sub_le ha hΦ hB (n + j) p.1 p.2) 2
    simp only [integral_const_mul] at h2
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) h2
    simp only [R.meanIncrement_eq (n + j) ω]
    rfl
  induction K with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, add_zero (a + (n : ℝ))]
    exact le_rfl
  | succ K ih =>
    refine le_trans ?_ ih
    set w := ∫ ω, u (samplePrefix n ω) *
      featureVariance (R.opinion (n + K) (samplePrefix (n + K) ω)) Φ ∂ν with hw
    set d := ∫ ω, u (samplePrefix n ω) * e (n + K) (samplePrefix (n + K) ω) ∂ν with hd
    have h3 : ∫ ω, u (samplePrefix n ω) *
        featureVariance (R.opinion (n + (K + 1)) (samplePrefix (n + (K + 1)) ω)) Φ ∂ν = w - d := by
      have h4 := h.integral_mul_succ hum hub K (hVm (n + K + 1)).measurable (hVb (n + K + 1))
      refine h4.trans ?_
      rw [hw, hd, ← integral_sub (hint (hVm _) (hVb _)) (hint (hem _) (heb _))]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only
      rw [R.integral_featureVariance_snoc ha hΦ hB (n + K) (samplePrefix (n + K) ω), mul_sub]
    set s : ℝ := a + n + K + 1 with hs
    have hs0 : 0 < s := by positivity
    have h5 : d ≤ w / s ^ 2 := by
      rw [hw, hd, div_eq_mul_inv, ← integral_mul_const]
      refine integral_mono (hint (hem _) (heb _)) ((hint (hVm _) (hVb _)).mul_const _) fun ω => ?_
      simp only
      rw [mul_assoc, ← div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ((he1 _ _).trans_eq ?_) (hu0 _)
      rw [hs, Nat.cast_add]
      ring
    have h6 : (a + n + (K + 1 : ℕ) + 1 : ℝ) = s + 1 := by
      rw [hs]
      push_cast
      ring
    rw [Finset.sum_range_succ, h1 K, h3, h6, add_assoc]
    refine add_le_add le_rfl ?_
    have h7 : d * s ^ 2 ≤ w := (le_div_iff₀ (by positivity)).1 h5
    rw [← sub_nonneg]
    have h8 : w / s - (d + (w - d) / (s + 1)) = (w - d * s ^ 2) / (s * (s + 1)) := by
      field_simp
      ring
    rw [h8]
    exact div_nonneg (by linarith) (by positivity)

end Path

end HarmonicRule

end CovarianceLoss.GaussianInterval
