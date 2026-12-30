import CovarianceLoss.ExternalLimit.FortNonlinear
import CovarianceLoss.PersistentCoverage.AlmostSupermartingale
import Mathlib.Analysis.Calculus.Deriv.Abs




































namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Finset Matrix LocalizedSampling GaussianInterval
  PersistentCoverage
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Scalar

 
theorem hasDerivAt_abs_mul_self (t : ℝ) : HasDerivAt (fun s : ℝ => |s| * s) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h1 : HasDerivAt (fun s : ℝ => -1 * s ^ 2) (-1 * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul (-1)
    have h2 : (fun s : ℝ => |s| * s) =ᶠ[𝓝 t] fun s => -1 * s ^ 2 := by
      filter_upwards [gt_mem_nhds ht] with s hs
      rw [abs_of_neg hs]
      ring
    convert h1.congr_of_eventuallyEq h2 using 1
    rw [abs_of_neg ht]
    norm_num
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h1 : Tendsto (fun s : ℝ => |s|) (𝓝[≠] 0) (𝓝 0) := by
      have h2 : Tendsto (fun s : ℝ => |s|) (𝓝 0) (𝓝 |0|) := continuous_abs.tendsto 0
      rw [abs_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := hs
    show |s| = s⁻¹ • (|0 + s| * (0 + s) - |(0 : ℝ)| * 0)
    rw [zero_add, abs_zero, zero_mul, sub_zero, smul_eq_mul]
    field_simp
  · have h1 : HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    have h2 : (fun s : ℝ => |s| * s) =ᶠ[𝓝 t] fun s => s ^ 2 := by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
      ring
    convert h1.congr_of_eventuallyEq h2 using 1
    rw [abs_of_pos ht]
    norm_num



theorem not_contDiffAt_neg_sub_abs_mul : ¬ContDiffAt ℝ 2 (fun t : ℝ => -t - |t| * t) 0 := by
  intro hc
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => -s - |s| * s) (-1 - 2 * |t|) t :=
    (hasDerivAt_neg' t).sub (hasDerivAt_abs_mul_self t)
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ fun t : ℝ => -t - |t| * t) 0 :=
    hc.fderiv_right one_add_one_eq_two.le
  have h2 : DifferentiableAt ℝ (fderiv ℝ fun t : ℝ => -t - |t| * t) 0 :=
    h1.differentiableAt one_ne_zero
  have h3 : DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ (fun s : ℝ => -s - |s| * s) t 1) 0 :=
    h2.clm_apply (differentiableAt_const 1)
  have h4 : (fun t : ℝ => fderiv ℝ (fun s : ℝ => -s - |s| * s) t 1) = fun t => -1 - 2 * |t| :=
    funext fun t => (hd t).deriv
  rw [h4] at h3
  refine not_differentiableAt_abs_zero ?_
  have h5 : DifferentiableAt ℝ (fun t : ℝ => -(1 / 2 : ℝ) * (-1 - 2 * |t| + 1)) 0 :=
    (h3.add_const 1).const_mul _
  have h6 : (abs : ℝ → ℝ) = fun t : ℝ => -(1 / 2 : ℝ) * (-1 - 2 * |t| + 1) :=
    funext fun t => by ring
  rw [h6]
  exact h5

end Scalar

section Field

variable {m : Type*} [Fintype m]

 
noncomputable def kinkField (x : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  -((1 + min ‖x‖ 1) • x)

theorem kinkField_zero : kinkField (0 : EuclideanSpace ℝ m) = 0 := by
  rw [kinkField, smul_zero, neg_zero]

theorem continuous_kinkField : Continuous (kinkField (m := m)) :=
  ((continuous_const.add (continuous_norm.min continuous_const)).smul continuous_id).neg

 
theorem add_smul_kinkField (γ : ℝ) (x : EuclideanSpace ℝ m) :
    x + γ • kinkField x = (1 - γ * (1 + min ‖x‖ 1)) • x := by
  rw [kinkField, smul_neg, smul_smul, sub_smul, one_smul, sub_eq_add_neg]

 
theorem norm_add_smul_kinkField_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x : EuclideanSpace ℝ m) : ‖x + γ • kinkField x‖ ≤ ‖x‖ := by
  have hc0 : 0 ≤ min ‖x‖ 1 := le_min (norm_nonneg x) zero_le_one
  have hc1 : min ‖x‖ 1 ≤ 1 := min_le_right _ _
  have h1 : 0 ≤ γ * (1 + min ‖x‖ 1) := mul_nonneg hγ0 (by linarith)
  have h2 : γ * (1 + min ‖x‖ 1) ≤ 1 * 2 := mul_le_mul hγ1 (by linarith) (by linarith) zero_le_one
  rw [add_smul_kinkField, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg x) (abs_le.2 ⟨by linarith, by linarith⟩)



theorem norm_add_smul_kinkField_sq_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x : EuclideanSpace ℝ m) : ‖x + γ • kinkField x‖ ^ 2 ≤ (1 - γ * (1 - γ)) * ‖x‖ ^ 2 := by
  have hc0 : 0 ≤ min ‖x‖ 1 := le_min (norm_nonneg x) zero_le_one
  have hc1 : min ‖x‖ 1 ≤ 1 := min_le_right _ _
  have h1 : 0 ≤ γ * (1 - min ‖x‖ 1 ^ 2) := mul_nonneg hγ0 (by nlinarith)
  have h2 : 0 ≤ γ * (1 - γ) * (2 * min ‖x‖ 1 + min ‖x‖ 1 ^ 2) :=
    mul_nonneg (mul_nonneg hγ0 (sub_nonneg.2 hγ1)) (by positivity)
  rw [add_smul_kinkField, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith

 
theorem norm_add_smul_kinkField_add_le {γ K : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {v : EuclideanSpace ℝ m} (hv : ‖v‖ ≤ K) (x : EuclideanSpace ℝ m) :
    ‖x + γ • kinkField x + γ • v‖ ≤ ‖x‖ + K := by
  have h1 : ‖γ • v‖ ≤ K := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ0]
    exact (mul_le_mul hγ1 hv (norm_nonneg v) zero_le_one).trans (one_mul K).le
  exact (norm_add_le _ _).trans (add_le_add (norm_add_smul_kinkField_le hγ0 hγ1 x) h1)

 
theorem hasFDerivAt_kinkField_zero :
    HasFDerivAt (kinkField (m := m)) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m)) 0 := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ m => min ‖x‖ 1 • x)
      (0 : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ m) hc] with y hy
    rw [mem_ball_zero_iff] at hy
    simp only [zero_add, smul_zero, sub_zero]
    show ‖min ‖y‖ 1 • y - (0 : EuclideanSpace ℝ m)‖ ≤ c * ‖y‖
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg y) zero_le_one)]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hy.le) (norm_nonneg y)
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ m => -x - min ‖x‖ 1 • x)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) - 0) 0 := (hasFDerivAt_id 0).neg.sub h1
  have h3 : (kinkField (m := m)) = fun x => -x - min ‖x‖ 1 • x := funext fun x => by
    rw [kinkField, add_smul, one_smul, neg_add, sub_eq_add_neg]
  rw [h3]
  rwa [sub_zero] at h2



theorem not_contDiffAt_kinkField [Nonempty m] : ¬ContDiffAt ℝ 2 (kinkField (m := m)) 0 := by
  classical
  intro hc
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ m, ‖u‖ = 1 :=
    ⟨EuclideanSpace.single (Classical.arbitrary m) 1, by simp⟩
  have h1 : ContDiffAt ℝ 2 (fun t : ℝ => t • u) 0 := contDiffAt_id.smul contDiffAt_const
  have hc' : ContDiffAt ℝ 2 (kinkField (m := m)) ((0 : ℝ) • u) := by
    rw [zero_smul]
    exact hc
  have h2 : ContDiffAt ℝ 2 (fun t : ℝ => kinkField (t • u)) 0 :=
    ContDiffAt.comp (g := kinkField (m := m)) (f := fun t : ℝ => t • u) (0 : ℝ) hc' h1
  have h3 : ContDiffAt ℝ 2 (fun t : ℝ => ⟪u, kinkField (t • u)⟫) 0 :=
    (contDiffAt_const (c := u)).inner ℝ h2
  have h4 : (fun t : ℝ => -t - |t| * t) =ᶠ[𝓝 0] fun t : ℝ => ⟪u, kinkField (t • u)⟫ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    rw [kinkField, norm_smul, hu, mul_one, Real.norm_eq_abs, min_eq_left ht.le, inner_neg_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  exact not_contDiffAt_neg_sub_abs_mul (h3.congr_of_eventuallyEq h4)

variable [DecidableEq m]

 
theorem hasFDerivAt_kinkField :
    HasFDerivAt (kinkField (m := m)) (toEuclideanCLM (n := m) (𝕜 := ℝ) (-1)) 0 := by
  have h1 : toEuclideanCLM (n := m) (𝕜 := ℝ) (-1) =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) := by
    rw [map_neg, map_one, ContinuousLinearMap.one_def]
  rw [h1]
  exact hasFDerivAt_kinkField_zero

 
theorem isGreatest_re_spectrum_neg_one [Nonempty m] :
    IsGreatest (Complex.re '' spectrum ℂ ((-1 : Matrix m m ℝ).map Complex.ofRealHom)) (-1) := by
  have h1 : (-1 : Matrix m m ℝ).map Complex.ofRealHom = algebraMap ℂ (Matrix m m ℂ) (-1) := by
    rw [map_neg, map_one]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [h1, spectrum.scalar_eq, Set.image_singleton, Complex.neg_re, Complex.one_re]
  exact isGreatest_singleton



theorem not_fortConditions_kinkField [Nonempty m] {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {γ : ℕ → ℝ} {θ e r₁ r₂ : ℕ → Ω → EuclideanSpace ℝ m}
    {J U : Matrix m m ℝ} {D₁ D₂ : ℕ → Ω → EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {B : ℕ → ℕ → Set Ω} {B' : ℕ → Set Ω} {L : ℝ} :
    ¬FortConditions μ ℱ γ θ e r₁ r₂ kinkField 0 J U D₁ D₂ B B' L :=
  fun hF => not_contDiffAt_kinkField hF.smooth

end Field

section Recursion

variable {m : Type*} [Fintype m] {E : Type*}



noncomputable def kinkPrefix (a : ℝ) (ξ : E → EuclideanSpace ℝ m) :
    ∀ n : ℕ, (Fin n → E) → EuclideanSpace ℝ m
  | 0, _ => 0
  | n + 1, x => kinkPrefix a ξ n (fun i : Fin n => x i.castSucc) +
      (a + ((n + 1 : ℕ) : ℝ))⁻¹ • kinkField (kinkPrefix a ξ n fun i : Fin n => x i.castSucc) +
      (a + ((n + 1 : ℕ) : ℝ))⁻¹ • ξ (x (Fin.last n))

theorem kinkPrefix_zero (a : ℝ) (ξ : E → EuclideanSpace ℝ m) (x : Fin 0 → E) :
    kinkPrefix a ξ 0 x = 0 := rfl

theorem kinkPrefix_succ (a : ℝ) (ξ : E → EuclideanSpace ℝ m) (n : ℕ) (x : Fin (n + 1) → E) :
    kinkPrefix a ξ (n + 1) x = kinkPrefix a ξ n (fun i : Fin n => x i.castSucc) +
      (a + ((n + 1 : ℕ) : ℝ))⁻¹ • kinkField (kinkPrefix a ξ n fun i : Fin n => x i.castSucc) +
      (a + ((n + 1 : ℕ) : ℝ))⁻¹ • ξ (x (Fin.last n)) := rfl

 
noncomputable def kinkState (a : ℝ) (ξ : E → EuclideanSpace ℝ m) (n : ℕ) (ω : ℕ → E) :
    EuclideanSpace ℝ m :=
  kinkPrefix a ξ n (samplePrefix n ω)

theorem kinkState_zero (a : ℝ) (ξ : E → EuclideanSpace ℝ m) (ω : ℕ → E) :
    kinkState a ξ 0 ω = 0 := rfl

theorem kinkState_succ (a : ℝ) (ξ : E → EuclideanSpace ℝ m) (n : ℕ) (ω : ℕ → E) :
    kinkState a ξ (n + 1) ω = kinkState a ξ n ω +
      (a + ((n + 1 : ℕ) : ℝ))⁻¹ • kinkField (kinkState a ξ n ω) +
      (a + ((n + 1 : ℕ) : ℝ))⁻¹ • ξ (ω n) := rfl

 
theorem step_pos_and_le_one {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 < (a + ((n + 1 : ℕ) : ℝ))⁻¹ ∧ (a + ((n + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ a + ((n + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ h1⟩

 
theorem norm_kinkPrefix_le {a K : ℝ} (ha : 0 ≤ a) {ξ : E → EuclideanSpace ℝ m}
    (hK : ∀ y, ‖ξ y‖ ≤ K) (n : ℕ) : ∀ x : Fin n → E, ‖kinkPrefix a ξ n x‖ ≤ n * K := by
  induction n with
  | zero =>
    intro x
    show ‖(0 : EuclideanSpace ℝ m)‖ ≤ ((0 : ℕ) : ℝ) * K
    rw [norm_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    intro x
    obtain ⟨hγ0, hγ1⟩ := step_pos_and_le_one ha n
    have h1 := norm_add_smul_kinkField_add_le hγ0.le hγ1 (hK (x (Fin.last n)))
      (kinkPrefix a ξ n fun i : Fin n => x i.castSucc)
    have h2 := ih fun i : Fin n => x i.castSucc
    show ‖kinkPrefix a ξ n (fun i : Fin n => x i.castSucc) +
      (a + ((n + 1 : ℕ) : ℝ))⁻¹ • kinkField (kinkPrefix a ξ n fun i : Fin n => x i.castSucc) +
      (a + ((n + 1 : ℕ) : ℝ))⁻¹ • ξ (x (Fin.last n))‖ ≤ ((n + 1 : ℕ) : ℝ) * K
    have h3 : ((n + 1 : ℕ) : ℝ) * K = n * K + K := by
      push_cast
      ring
    rw [h3]
    linarith

variable [MeasurableSpace E]

theorem measurable_kinkPrefix (a : ℝ) {ξ : E → EuclideanSpace ℝ m} (hξ : Measurable ξ) (n : ℕ) :
    Measurable (kinkPrefix a ξ n) := by
  induction n with
  | zero =>
    have h0 : kinkPrefix a ξ 0 = fun _ => 0 := funext fun x => kinkPrefix_zero a ξ x
    rw [h0]
    exact measurable_const
  | succ n ih =>
    have h1 : Measurable fun x : Fin (n + 1) → E =>
        kinkPrefix a ξ n fun i : Fin n => x i.castSucc :=
      ih.comp (Measurable.of_eval fun i => measurable_pi_apply _)
    have h2 : Measurable fun x : Fin (n + 1) → E => ξ (x (Fin.last n)) :=
      hξ.comp (measurable_pi_apply _)
    have h3 : kinkPrefix a ξ (n + 1) = fun x => kinkPrefix a ξ n (fun i : Fin n => x i.castSucc) +
        (a + ((n + 1 : ℕ) : ℝ))⁻¹ • kinkField (kinkPrefix a ξ n fun i : Fin n => x i.castSucc) +
        (a + ((n + 1 : ℕ) : ℝ))⁻¹ • ξ (x (Fin.last n)) := funext fun x => kinkPrefix_succ a ξ n x
    rw [h3]
    exact (h1.add ((continuous_kinkField.measurable.comp h1).const_smul
      (a + ((n + 1 : ℕ) : ℝ))⁻¹)).add (h2.const_smul (a + ((n + 1 : ℕ) : ℝ))⁻¹)

theorem measurable_kinkState (a : ℝ) {ξ : E → EuclideanSpace ℝ m} (hξ : Measurable ξ) (n : ℕ) :
    Measurable (kinkState a ξ n) :=
  (measurable_kinkPrefix a hξ n).comp (measurable_samplePrefix n)

 
theorem stronglyMeasurable_kinkState (a : ℝ) {ξ : E → EuclideanSpace ℝ m} (hξ : Measurable ξ)
    (n : ℕ) : StronglyMeasurable[prefixFiltration E n] (kinkState a ξ n) := by
  have h1 : Measurable[prefixFiltration E n] (kinkState a ξ n) :=
    (measurable_kinkPrefix a hξ n).comp (comap_measurable (samplePrefix n))
  exact h1.stronglyMeasurable



theorem integral_norm_add_smul_sq_le {P : Measure E} [IsProbabilityMeasure P]
    {ξ : E → EuclideanSpace ℝ m} (hξ : Measurable ξ) {K : ℝ} (hK : ∀ y, ‖ξ y‖ ≤ K)
    (hmean : ∫ y, ξ y ∂P = 0) (A : EuclideanSpace ℝ m) (γ : ℝ) :
    ∫ y, ‖A + γ • ξ y‖ ^ 2 ∂P ≤ ‖A‖ ^ 2 + γ ^ 2 * K ^ 2 := by
  have hi : Integrable ξ P := Integrable.of_bound hξ.aestronglyMeasurable K (ae_of_all _ hK)
  have hsq (y : E) : ‖ξ y‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hK y) 2
  have hi2 : Integrable (fun y => ‖ξ y‖ ^ 2) P :=
    Integrable.of_bound (hξ.norm.pow_const 2).aestronglyMeasurable (K ^ 2)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hsq y)
  have hi3 : Integrable (fun y => ⟪A, ξ y⟫) P := hi.const_inner A
  have hi4 : Integrable (fun y => 2 * γ * ⟪A, ξ y⟫) P := hi3.const_mul _
  have hi5 : Integrable (fun y => γ ^ 2 * ‖ξ y‖ ^ 2) P := hi2.const_mul _
  have hi6 : Integrable (fun y => ‖A‖ ^ 2 + 2 * γ * ⟪A, ξ y⟫) P := (integrable_const _).add hi4
  have h1 (y : E) : ‖A + γ • ξ y‖ ^ 2 = ‖A‖ ^ 2 + 2 * γ * ⟪A, ξ y⟫ + γ ^ 2 * ‖ξ y‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h2 : ∫ y, ⟪A, ξ y⟫ ∂P = 0 := by rw [integral_inner hi, hmean, inner_zero_right]
  have h3 : ∫ y, ‖ξ y‖ ^ 2 ∂P ≤ K ^ 2 := by
    have h4 := integral_mono hi2 (integrable_const (K ^ 2)) hsq
    rwa [integral_const, probReal_univ, one_smul] at h4
  simp only [h1]
  rw [integral_add hi6 hi5, integral_add (integrable_const _) hi4, integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_const_mul, h2, mul_zero, add_zero]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg γ)) _

variable [StandardBorelSpace E] [Nonempty E] {P : Measure E} [IsProbabilityMeasure P]
  {ξ : E → EuclideanSpace ℝ m} {a K : ℝ}



theorem isAlmostSupermartingale_kinkState (ha : 0 ≤ a) (hξ : Measurable ξ)
    (hK : ∀ y, ‖ξ y‖ ≤ K) (hmean : ∫ y, ξ y ∂P = 0) :
    IsAlmostSupermartingale (Measure.infinitePi fun _ : ℕ => P) (prefixFiltration E)
      (fun n ω => ‖kinkState a ξ n ω‖ ^ 2)
      (fun n ω => (a + ((n + 1 : ℕ) : ℝ))⁻¹ * (1 - (a + ((n + 1 : ℕ) : ℝ))⁻¹) *
        ‖kinkState a ξ n ω‖ ^ 2)
      (fun n => (a + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 * K ^ 2) := by
  have hZm (n : ℕ) : Measurable fun ω : ℕ → E => ‖kinkState a ξ n ω‖ ^ 2 :=
    (measurable_kinkState a hξ n).norm.pow_const 2
  have hZi (n : ℕ) : Integrable (fun ω : ℕ → E => ‖kinkState a ξ n ω‖ ^ 2)
      (Measure.infinitePi fun _ : ℕ => P) :=
    Integrable.of_bound (hZm n).aestronglyMeasurable ((n * K) ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_kinkPrefix_le ha hK n _) 2)
  refine
    { adapted := fun n => (stronglyMeasurable_kinkState a hξ n).norm.pow 2
      integrable := hZi
      nonneg := fun n ω => sq_nonneg _
      measurable_loss := fun n => (hZm n).const_mul _
      integrable_loss := fun n => (hZi n).const_mul _
      loss_nonneg := fun n ω => mul_nonneg (mul_nonneg (step_pos_and_le_one ha n).1.le
        (sub_nonneg.2 (step_pos_and_le_one ha n).2)) (sq_nonneg _)
      error_nonneg := fun n => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      summable_error := (summable_step_sq ha).mul_right (K ^ 2)
      condExp_le := fun n => ?_ }
  obtain ⟨hγ0, hγ1⟩ := step_pos_and_le_one ha n
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (a + ((n + 1 : ℕ) : ℝ))⁻¹ := ⟨_, rfl⟩
  rw [← hγ] at hγ0 hγ1
  have hΘ : Measurable fun z : (Fin n → E) × E => kinkPrefix a ξ n z.1 :=
    (measurable_kinkPrefix a hξ n).comp measurable_fst
  have hg : StronglyMeasurable fun z : (Fin n → E) × E =>
      ‖kinkPrefix a ξ n z.1 + γ • kinkField (kinkPrefix a ξ n z.1) + γ • ξ z.2‖ ^ 2 :=
    (((hΘ.add ((continuous_kinkField.measurable.comp hΘ).const_smul γ)).add
      ((hξ.comp measurable_snd).const_smul γ)).norm.pow_const 2).stronglyMeasurable
  have hC (x : Fin n → E) (y : E) :
      ‖‖kinkPrefix a ξ n x + γ • kinkField (kinkPrefix a ξ n x) + γ • ξ y‖ ^ 2‖ ≤
        (n * K + K) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_smul_kinkField_add_le hγ0.le hγ1 (hK y) _).trans
        (add_le_add_left (norm_kinkPrefix_le ha hK n x) K)) 2
  have h1 := condExp_prefix_next P (n := n)
    (g := fun x y => ‖kinkPrefix a ξ n x + γ • kinkField (kinkPrefix a ξ n x) + γ • ξ y‖ ^ 2)
    hg hC
  have h2 : (fun ω : ℕ → E => ‖kinkPrefix a ξ n (samplePrefix n ω) +
      γ • kinkField (kinkPrefix a ξ n (samplePrefix n ω)) + γ • ξ (ω n)‖ ^ 2) =
        fun ω => ‖kinkState a ξ (n + 1) ω‖ ^ 2 := funext fun ω => by
    rw [kinkState_succ, ← hγ]
    rfl
  rw [h2] at h1
  filter_upwards [h1] with ω hω
  rw [hω, ← hγ]
  have h3 := integral_norm_add_smul_sq_le (P := P) hξ hK hmean
    (kinkPrefix a ξ n (samplePrefix n ω) + γ • kinkField (kinkPrefix a ξ n (samplePrefix n ω))) γ
  have h4 := norm_add_smul_kinkField_sq_le hγ0.le hγ1 (kinkPrefix a ξ n (samplePrefix n ω))
  show _ ≤ ‖kinkPrefix a ξ n (samplePrefix n ω)‖ ^ 2 -
    γ * (1 - γ) * ‖kinkPrefix a ξ n (samplePrefix n ω)‖ ^ 2 + γ ^ 2 * K ^ 2
  linarith

 
theorem ae_tendsto_kinkState (ha : 0 ≤ a) (hξ : Measurable ξ) (hK : ∀ y, ‖ξ y‖ ≤ K)
    (hmean : ∫ y, ξ y ∂P = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => kinkState a ξ n ω) atTop (𝓝 0) := by
  have hg (n : ℕ) : 0 ≤ (a + ((n + 1 : ℕ) : ℝ))⁻¹ * (1 - (a + ((n + 1 : ℕ) : ℝ))⁻¹) :=
    mul_nonneg (step_pos_and_le_one ha n).1.le (sub_nonneg.2 (step_pos_and_le_one ha n).2)
  have hg' : ¬Summable fun n : ℕ =>
      (a + ((n + 1 : ℕ) : ℝ))⁻¹ * (1 - (a + ((n + 1 : ℕ) : ℝ))⁻¹) := fun h =>
    not_summable_step ha ((h.add (summable_step_sq ha)).congr fun n => by ring)
  filter_upwards [IsAlmostSupermartingale.ae_tendsto_zero hg hg'
    (isAlmostSupermartingale_kinkState ha hξ hK hmean)] with ω hω
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 := (Real.continuous_sqrt.tendsto 0).comp hω
  rw [Real.sqrt_zero] at h1
  exact h1.congr fun n => Real.sqrt_sq (norm_nonneg _)

 
theorem cond_tendsto_kinkState (ha : 0 ≤ a) (hξ : Measurable ξ) (hK : ∀ y, ‖ξ y‖ ≤ K)
    (hmean : ∫ y, ξ y ∂P = 0) :
    cond (Measure.infinitePi fun _ : ℕ => P)
      {ω | Tendsto (fun q => kinkState a ξ q ω) atTop (𝓝 0)} =
        Measure.infinitePi fun _ : ℕ => P := by
  have h1 := ae_tendsto_kinkState ha hξ hK hmean
  have h2 : (Measure.infinitePi fun _ : ℕ => P).restrict
      {ω | Tendsto (fun q => kinkState a ξ q ω) atTop (𝓝 0)} =
        Measure.infinitePi fun _ : ℕ => P := Measure.restrict_eq_self_of_ae_mem h1
  have h3 : (Measure.infinitePi fun _ : ℕ => P)
      {ω | Tendsto (fun q => kinkState a ξ q ω) atTop (𝓝 0)} = 1 := by
    rw [← Measure.restrict_apply_univ, h2, measure_univ]
  rw [ProbabilityTheory.cond, h3, h2, inv_one, one_smul]

variable [DecidableEq m] [Nonempty m] {U : Matrix m m ℝ}




theorem weakFortConditions_kinkState (ha : 0 ≤ a) (hξ : Measurable ξ) (hK : ∀ y, ‖ξ y‖ ≤ K)
    (hmean : ∫ y, ξ y ∂P = 0)
    (hcov : ∀ w, ∫ y, ⟪w, ξ y⟫ ^ 2 ∂P = ⟪w, toEuclideanCLM (n := m) (𝕜 := ℝ) U w⟫)
    (hU : U.PosDef) :
    WeakFortConditions (Measure.infinitePi fun _ : ℕ => P) (prefixFiltration E)
      (fun k : ℕ => (a + (k : ℝ))⁻¹) (kinkState a ξ) (fun k ω => ξ (ω (k - 1))) (fun _ _ => 0)
      (fun _ _ => 0) kinkField 0 (-1) U (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Set.univ)
      (fun _ => Set.univ) 1 where
  recursion := fun n ω => by
    simp only [Nat.add_sub_cancel, add_zero, smul_zero]
    exact kinkState_succ a ξ n ω
  initial := by
    have h0 : kinkState a ξ 0 = fun _ => 0 := funext fun ω => kinkState_zero a ξ ω
    rw [h0]
    exact stronglyMeasurable_const
  root := by exact kinkField_zero
  measurable_field := by exact continuous_kinkField.measurable
  gradient := by exact hasFDerivAt_kinkField
  hurwitz := by exact ⟨one_pos, isGreatest_re_spectrum_neg_one⟩
  adapted_increment := fun n => by
    have h1 : Measurable[prefixFiltration E (n + 1)] fun ω : ℕ → E => ξ (ω n) :=
      (hξ.comp measurable_snd).comp (measurable_prefix_next (Nat.lt_succ_self n))
    exact h1.stronglyMeasurable
  memLp_increment := fun n => by
    have h1 : Measurable fun ω : ℕ → E => ξ (ω n) := hξ.comp (measurable_pi_apply n)
    exact MemLp.of_bound h1.aestronglyMeasurable K (ae_of_all _ fun ω => hK _)
  increment := fun n => by
    have h1 := condExp_prefix_next P (n := n) (g := fun _ y => ξ y)
      (hξ.comp measurable_snd).stronglyMeasurable (C := K) fun _ y => hK y
    refine h1.trans (ae_of_all _ fun ω => ?_)
    exact hmean
  measurable_events := fun _ _ => by exact MeasurableSet.univ
  moment := by
    exact exists_lintegral_moment_of_bounded_on (μ := Measure.infinitePi fun _ : ℕ => P)
      (e := fun k ω => ξ (ω (k - 1))) (B := fun _ _ => Set.univ) (fun _ _ => MeasurableSet.univ)
      fun _ => ⟨K, fun k => ae_of_all _ fun ω _ => hK _⟩
  tendsto_events := fun _ => by
    exact ae_of_all _ fun ω _ => Eventually.of_forall fun k => Iff.rfl
  tendsto_prob := by
    rw [cond_tendsto_kinkState ha hξ hK hmean]
    simp only [measure_univ]
    exact tendsto_const_nhds
  covariance := fun k w => by
    have h1 := condExp_prefix_next P (n := k) (g := fun _ y => ⟪w, ξ y⟫ ^ 2)
      (((measurable_const.inner hξ).pow_const 2).comp measurable_snd).stronglyMeasurable
      (C := (‖w‖ * K) ^ 2) fun _ y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm w (ξ y)).trans
          (mul_le_mul_of_nonneg_left (hK y) (norm_nonneg w))) 2
    refine h1.trans (ae_of_all _ fun ω => ?_)
    show ∫ y, ⟪w, ξ y⟫ ^ 2 ∂P = ⟪w, (toEuclideanCLM (n := m) (𝕜 := ℝ) U + 0 + 0) w⟫
    rw [add_zero, add_zero]
    exact hcov w
  posDef := hU
  tendsto_D₁ := by exact ae_of_all _ fun _ _ => tendsto_const_nhds
  measurable_D₂ := fun _ => by exact aestronglyMeasurable_const
  tendsto_D₂ := fun i => by
    refine Tendsto.congr (f₁ := fun _ => (0 : ℝ≥0∞)) (fun n => ?_) tendsto_const_nhds
    rw [sum_const_zero, eNorm_eq_nnNorm, nnNorm_zero, ENNReal.coe_zero, lintegral_zero, mul_zero]
  adapted_remainder := fun _ => by exact stronglyMeasurable_const
  measurable_remainder₂ := fun _ => by exact aestronglyMeasurable_const
  remainder₁ := fun i => by
    refine ⟨fun _ _ => 1, fun _ _ => 0, .of_forall fun ω => ⟨1, fun n => by rw [abs_one]⟩,
      fun n => integrable_zero _ _ _, ?_, .of_forall fun ω _ n => ?_⟩
    · simp only [norm_zero, integral_zero]
      exact tendsto_const_nhds
    · rw [smul_zero, smul_zero]
  remainder₂ := fun i => by
    refine ⟨fun _ _ => 1, fun _ _ => 0, .of_forall fun ω => ⟨1, fun n => by rw [abs_one]⟩,
      fun n => integrable_zero _ _ _, ?_, .of_forall fun ω _ n => ?_⟩
    · simp only [norm_zero, integral_zero]
      exact tendsto_const_nhds
    · rw [sum_const_zero, smul_zero, smul_zero]









theorem tendstoInDistribution_kinkState (ha : 0 ≤ a) (hξ : Measurable ξ)
    (hK : ∀ y, ‖ξ y‖ ≤ K) (hmean : ∫ y, ξ y ∂P = 0)
    (hcov : ∀ w, ∫ y, ⟪w, ξ y⟫ ^ 2 ∂P = ⟪w, toEuclideanCLM (n := m) (𝕜 := ℝ) U w⟫)
    (hU : U.PosDef) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => (√((a + (n : ℝ))⁻¹))⁻¹ • kinkState a ξ n ω)
      atTop id (fun _ => Measure.infinitePi fun _ : ℕ => P) (multivariateGaussian 0 U) := by
  have hcond := cond_tendsto_kinkState (P := P) ha hξ hK hmean
  have hprob : IsProbabilityMeasure (cond (Measure.infinitePi fun _ : ℕ => P)
      {ω | Tendsto (fun q => kinkState a ξ q ω) atTop (𝓝 0)}) := by
    rw [hcond]
    infer_instance
  have hV : U * (1 + (2 * 1 : ℝ) • (-1 : Matrix m m ℝ)ᵀ) +
      (1 + (2 * 1 : ℝ) • (-1 : Matrix m m ℝ)) * U = -((2 * 1 : ℝ) • U) := by
    have h1 : (1 : Matrix m m ℝ) + (2 * 1 : ℝ) • (-1 : Matrix m m ℝ) = -1 := by
      rw [mul_one, smul_neg, two_smul]
      abel
    rw [transpose_neg, transpose_one, h1, mul_neg, mul_one, neg_mul, one_mul, mul_one, two_smul,
      neg_add]
  have h1 := tendstoInDistribution_of_weakFortConditions_of_C4b (γs := 1) (V := U)
    (weakFortConditions_kinkState ha hξ hK hmean hcov hU) (fun k => by positivity)
    (not_summable_step ha) (summable_step_sq ha) (tendsto_log_step_ratio ha) (by norm_num) hV
  have h2 := tendstoInDistribution_congr_measure hcond h1
  simpa only [sub_zero] using h2

end Recursion

end CovarianceLoss.ExternalLimit
