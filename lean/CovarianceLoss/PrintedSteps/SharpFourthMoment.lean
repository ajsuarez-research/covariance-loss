import CovarianceLoss.HarmonicDegenerate
import CovarianceLoss.FeatureLaws
import CovarianceLoss.GaussianInterval.EventRefresh
import CovarianceLoss.GaussianInterval.UrnInterleave



















namespace CovarianceLoss.PrintedSteps

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

universe u

section Signs

variable {w : ℝ}

theorem coin_real (h0 : 0 ≤ w) (h1 : w ≤ 1) : (coin w : Measure Bool).real {true} = w ∧
    (coin w : Measure Bool).real {false} = 1 - w := by
  have h2 : (coin w : Measure Bool).real {true} = w := by
    rw [measureReal_def, coin, combine_apply]
    simp [atom, retained, h0, h1]
  refine ⟨h2, ?_⟩
  have h3 := probReal_compl_eq_one_sub (μ := (coin w : Measure Bool)) (s := {true})
    (MeasurableSet.singleton true)
  rw [h2] at h3
  rw [← h3]
  congr 1
  ext b
  cases b <;> simp

theorem integral_coin {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (h0 : 0 ≤ w) (h1 : w ≤ 1) (f : Bool → G) :
    ∫ b, f b ∂(coin w : Measure Bool) = w • f true + (1 - w) • f false := by
  rw [integral_fintype .of_finite, Fintype.sum_bool, (coin_real h0 h1).1, (coin_real h0 h1).2]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {B : ℝ} {e : H}

omit [InnerProductSpace ℝ H] in
theorem stronglyMeasurable_bool (Ψ : Bool → H) : StronglyMeasurable Ψ := .of_discrete

 
noncomputable def signFeature (B : ℝ) (e : H) (b : Bool) : H := (if b then B else -B) • e

theorem norm_signFeature (hB : 0 ≤ B) (he : ‖e‖ = 1) (b : Bool) : ‖signFeature B e b‖ = B := by
  cases b <;> simp [signFeature, norm_smul, he, abs_of_nonneg hB]

variable [CompleteSpace H]

theorem signFeature_sub_mean (h0 : 0 ≤ w) (h1 : w ≤ 1) (b : Bool) :
    signFeature B e b - ∫ y, signFeature B e y ∂(coin w : Measure Bool) =
      (if b then 2 * B * (1 - w) else -(2 * B * w)) • e := by
  rw [integral_coin h0 h1]
  cases b
  · simp only [signFeature, Bool.false_eq_true, ite_false, ite_true, smul_smul, ← add_smul,
      ← sub_smul]
    congr 1
    ring
  · simp only [signFeature, Bool.false_eq_true, ite_false, ite_true, smul_smul, ← add_smul,
      ← sub_smul]
    congr 1
    ring




theorem sign_moments (h0 : 0 ≤ w) (h1 : w ≤ 1) (he : ‖e‖ = 1) {u : ℝ}
    (hu : 4 * B ^ 2 * w * (1 - w) = u) :
    let q := (coin w : Measure Bool)
    let X := fun b => signFeature B e b - ∫ y, signFeature B e y ∂q
    u = B ^ 2 - ‖∫ y, signFeature B e y ∂q‖ ^ 2 ∧ (∫ b, ‖X b‖ ^ 2 ∂q) = u ∧
      (∫ b, ∫ b', ⟪X b, X b'⟫ ^ 2 ∂q ∂q) = u ^ 2 ∧
      (∫ b, ‖X b‖ ^ 4 ∂q) = u ^ 2 + 4 * u * (B ^ 2 - u) := by
  intro q X
  have h2 (b : Bool) : X b = (if b then 2 * B * (1 - w) else -(2 * B * w)) • e :=
    signFeature_sub_mean h0 h1 b
  have h3 (r : ℝ) : ‖r • e‖ ^ 2 = r ^ 2 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have h4 (r : ℝ) : ‖r • e‖ ^ 4 = r ^ 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, h3, ← pow_mul]
  have h5 (r t : ℝ) : ⟪r • e, t • e⟫ = r * t := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow,
      mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h6 : ∫ y, signFeature B e y ∂q = (B * (2 * w - 1)) • e := by
      rw [integral_coin h0 h1]
      simp only [signFeature, Bool.false_eq_true, ite_false, ite_true, smul_smul, ← add_smul]
      congr 1
      ring
    rw [h6, h3, ← hu]
    ring
  · simp only [h2, h3]
    rw [integral_coin h0 h1]
    simp only [Bool.false_eq_true, ite_false, ite_true, smul_eq_mul]
    rw [← hu]
    ring
  · simp only [h2, h5, q, integral_coin h0 h1, Bool.false_eq_true, ite_false, ite_true, smul_eq_mul]
    rw [← hu]
    ring
  · simp only [h2, h4]
    rw [integral_coin h0 h1]
    simp only [Bool.false_eq_true, ite_false, ite_true, smul_eq_mul]
    rw [← hu]
    ring

 
theorem stick_sign_fourth {s : ℝ} (hs : 0 < s) (hB : 0 ≤ B) (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (he : ‖e‖ = 1) {u : ℝ} (hu : 4 * B ^ 2 * w * (1 - w) = u) :
    (s + 1) * (s + 2) * (s + 3) * (∫ p : ProbabilityMeasure Bool,
        ‖(∫ y, signFeature B e y ∂(p : Measure Bool)) -
          ∫ y, signFeature B e y ∂(coin w : Measure Bool)‖ ^ 4
        ∂stickLaw s hs (coin w : Measure Bool)) =
      3 * (s - 6) * u ^ 2 + 24 * B ^ 2 * u := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ y, signFeature B e y ∂(coin w : Measure Bool) := ⟨_, rfl⟩
  obtain ⟨-, h2, h3, h4⟩ := sign_moments (B := B) h0 h1 he hu
  have h5 (p : ProbabilityMeasure Bool) : (∫ y, signFeature B e y ∂(p : Measure Bool)) - m =
      ∫ y, (signFeature B e y - m) ∂(p : Measure Bool) := by
    rw [integral_sub .of_finite (integrable_const _), integral_const, probReal_univ, one_smul]
  have h6 (b : Bool) : ‖signFeature B e b - m‖ ≤ B + ‖m‖ :=
    (norm_sub_le _ _).trans (by rw [norm_signFeature hB he])
  have h7 : ∫ y, (signFeature B e y - m) ∂(coin w : Measure Bool) = 0 := by
    rw [← h5 (coin w), hm, sub_self]
  have h8 := stick_centered_fourth hs (q := (coin w : Measure Bool))
    (X := fun y => signFeature B e y - m) (stronglyMeasurable_bool _) h6 h7
  rw [← hm] at h2 h3 h4 ⊢
  simp only [h5]
  rw [h8, h2, h3, h4]
  ring

 
theorem sign_weight (hB : 0 < B) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ B ^ 2) :
    0 ≤ (1 + √(1 - u / B ^ 2)) / 2 ∧ (1 + √(1 - u / B ^ 2)) / 2 ≤ 1 ∧
      4 * B ^ 2 * ((1 + √(1 - u / B ^ 2)) / 2) * (1 - (1 + √(1 - u / B ^ 2)) / 2) = u := by
  have h2 : 0 ≤ 1 - u / B ^ 2 := sub_nonneg.2 ((div_le_one (by positivity)).2 h1)
  have h3 : √(1 - u / B ^ 2) ≤ 1 := Real.sqrt_le_one.2 (sub_le_self _ (by positivity))
  refine ⟨by positivity, by linarith, ?_⟩
  have h4 := Real.sq_sqrt h2
  have h5 : B ^ 2 * (1 - √(1 - u / B ^ 2) ^ 2) = u := by
    rw [h4, sub_sub_cancel, mul_div_cancel₀ _ (by positivity)]
  linarith

 
noncomputable def optimalVariance (s B : ℝ) : ℝ := if s < 2 then 4 * B ^ 2 / (6 - s) else B ^ 2

theorem optimalVariance_spec (s B : ℝ) : 0 ≤ optimalVariance s B ∧ optimalVariance s B ≤ B ^ 2 ∧
    3 * (s - 6) * optimalVariance s B ^ 2 + 24 * B ^ 2 * optimalVariance s B =
      B ^ 4 * fourthEnvelope s := by
  obtain ⟨u, h0, h1, h2⟩ := fourth_quadratic_max (sq_nonneg B) s
  have h3 : optimalVariance s B = u := (fourth_quadratic_equality h0 h1 s h2).symm
  rw [h3]
  exact ⟨h0, h1, h2.trans (by ring)⟩

end Signs

section Rule

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (q : Measure E) [IsProbabilityMeasure q]
  (ha : 0 ≤ a) (n : ℕ)



noncomputable def refreshBefore : HarmonicRule E a :=
  refreshOn q ha (S := fun i => {_x : Fin i → E | i < n}) fun _ => MeasurableSet.const _

theorem refreshBefore_smoothing_of_lt {i : ℕ} (h : i < n) (x : Fin i → E) (y : E) :
    (refreshBefore q ha n).smoothing i (x, y) = (refreshBefore q ha n).opinion i x :=
  refreshOn_smoothing_of_mem q ha (S := fun i => {_x : Fin i → E | i < n})
    (fun _ => MeasurableSet.const _) (x := x) h y

theorem refreshBefore_smoothing_of_le {i : ℕ} (h : n ≤ i) (x : Fin i → E) (y : E) :
    (refreshBefore q ha n).smoothing i (x, y) = Measure.dirac y :=
  refreshOn_smoothing_of_notMem q ha (S := fun i => {_x : Fin i → E | i < n})
    (fun _ => MeasurableSet.const _) (x := x) (fun h' : i < n => h.not_gt h') y

 
theorem refreshBefore_opinion {i : ℕ} (h : i ≤ n) (x : Fin i → E) :
    (refreshBefore q ha n).opinion i x = q := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← snoc_initHistory i x]
    exact (refreshOn_opinion_snoc_of_mem q ha (S := fun i => {_x : Fin i → E | i < n})
      (fun _ => MeasurableSet.const _) (x := initHistory i x) h _).trans
        (ih (Nat.le_of_succ_le h) _)

end Rule

section ZeroLoss

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H}

 
theorem featureLoss_eq_zero_of_identity [MeasurableSingletonClass E] [CompleteSpace H] (n : ℕ)
    (x : Fin n → E)
    (h : ∀ i, n ≤ i → ∀ (z : Fin i → E) y, R.smoothing i (z, y) = Measure.dirac y) :
    R.featureLoss Φ n x = 0 := by
  have h1 (k : ℕ) (z : History (Fin n → E) E k) : R.stepDeficit Φ n k z = 0 := by
    have h2 (y : E) : (R.futureSmoothing n k).sectR z y = Measure.dirac y :=
      h (n + k) (Nat.le_add_right n k) (Fin.append z.1 z.2) y
    exact R.stepDeficit_eq_zero_of_dirac Φ n k z h2
  simp only [HarmonicRule.featureLoss, pathLoss, h1, integral_zero, zero_div, tsum_zero, mul_zero]

variable [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]



theorem terminal_ae_eq_of_featureLoss_eq_zero (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (h : R.featureLoss Φ n x = 0) :
    let μ := R.jointLaw ha n x
    let V := fun ω => ∫ y, Φ y ∂(initialMeasure (Fin n → E) E ω)
    let c := ∫ y, Φ y ∂R.opinion n x
    (fun ω => √(n : ℝ) • (μ[V | ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k] ω - c))
      =ᵐ[μ] fun ω => √(n : ℝ) • (V ω - c) := by
  intro μ V c
  obtain ⟨-, -, -, -, -, h1, -⟩ := R.jointLaw_hilbert ha n x hΦ hi
  rw [← R.featureLoss_eq_joint ha hΦ n x, h] at h1
  have h2 := R.jointLaw_initial_beta ha n x
  have h3 : MemLp Φ 2 (initialMeasure (Fin n → E) E ∘ₘ μ) := by
    rw [mixture_of_rectangles (by positivity) (rectangles_of_beta (by positivity) h2)]
    exact hi
  have h4 : MemLp V 2 μ := memLp_feature_mean h3
  have h5 : MemLp μ[V | ⨆ k, observed (Fin n → E) E (ProbabilityMeasure E) k] 2 μ :=
    h4.condExp (by norm_num)
  have h6 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    ((((h5.sub (memLp_const c)).const_smul √(n : ℝ)).sub
      ((h4.sub (memLp_const c)).const_smul √(n : ℝ))).norm.integrable_sq)).1 h1
  filter_upwards [h6] with ω hω
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hω))

 
theorem scaledFeatureLaw_eq_stick_of_featureLoss_eq_zero (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (h : R.featureLoss Φ n x = 0) :
    (R.scaledFeatureLaw Φ n x : Measure H) = R.scaledStickLaw ha Φ n x := by
  have hF : Measurable fun u : H => √(n : ℝ) • (u - ∫ z, Φ z ∂R.opinion n x) := by fun_prop
  refine (R.terminalFeature_map ha n x hΦ hi hF).trans (Eq.trans ?_
    (R.initialFeature_map ha n x hΦ hF).symm)
  exact Measure.map_congr (terminal_ae_eq_of_featureLoss_eq_zero R ha n x hΦ hi h)

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] [SecondCountableTopology H] in
theorem integral_fourth_scaledStickLaw (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) :
    ∫ z, ‖z‖ ^ 4 ∂(R.scaledStickLaw ha Φ n x : Measure H) =
      n ^ 2 * ∫ p : ProbabilityMeasure E, ‖(∫ y, Φ y ∂(p : Measure E)) -
        ∫ y, Φ y ∂R.opinion n x‖ ^ 4 ∂stickLaw (a + n) (by positivity) (R.opinion n x) := by
  have hm : Measurable fun p : ProbabilityMeasure E => ∫ y, Φ y ∂(p : Measure E) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  have hF : Measurable fun u : H => √(n : ℝ) • (u - ∫ z, Φ z ∂R.opinion n x) := by fun_prop
  have h1 : ‖√(n : ℝ)‖ ^ 4 = (n : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), show 4 = 2 * 2 from rfl, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  refine (integral_map (hF.comp hm).aemeasurable
    (continuous_norm.pow 4).aestronglyMeasurable).trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Function.comp_apply, Pi.pow_apply, norm_smul, mul_pow, h1]

end ZeroLoss

section Example

variable {a : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {B : ℝ} {e : H}



theorem integral_fourth_refreshBefore (ha : 0 < a) (hB : 0 ≤ B) (he : ‖e‖ = 1) (n : ℕ) {w : ℝ}
    (h0 : 0 ≤ w) (h1 : w ≤ 1) {u : ℝ} (hu : 4 * B ^ 2 * w * (1 - w) = u) (x : Fin n → Bool) :
    ∫ z, ‖z‖ ^ 4 ∂((refreshBefore (coin w : Measure Bool) ha.le n).scaledFeatureLaw
        (signFeature B e) n x : Measure H) =
      n ^ 2 * (3 * (a + n - 6) * u ^ 2 + 24 * B ^ 2 * u) /
        ((a + n + 1) * (a + n + 2) * (a + n + 3)) := by
  have hs : 0 < a + n := by positivity
  have hΦ : StronglyMeasurable (signFeature B e) :=
    stronglyMeasurable_bool _
  have h2 := refreshBefore_opinion (coin w : Measure Bool) ha.le n le_rfl x
  rw [scaledFeatureLaw_eq_stick_of_featureLoss_eq_zero _ ha n x hΦ
    (MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ fun b => (norm_signFeature hB he b).le))
    (featureLoss_eq_zero_of_identity _ n x fun i hi z y =>
      refreshBefore_smoothing_of_le _ ha.le n hi z y),
    integral_fourth_scaledStickLaw _ ha n x hΦ, eq_div_iff (by positivity),
    ← stick_sign_fourth hs hB h0 h1 he hu]
  simp only [h2]
  ring




theorem fourth_bound_attained (ha : 0 < a) (hB : 0 < B) (he : ‖e‖ = 1) (n : ℕ) :
    let u := optimalVariance (a + n) B
    let w := (1 + √(1 - u / B ^ 2)) / 2
    let q := (coin w : Measure Bool)
    let Φ := signFeature B e
    let R := refreshBefore q ha.le n
    q.real {true} = w ∧ (∀ b, ‖Φ b‖ = B) ∧ (∀ x, R.opinion 0 x = q) ∧
      (∀ i < n, ∀ x y, R.smoothing i (x, y) = R.opinion i x) ∧
      (∀ i, n ≤ i → ∀ x y, R.smoothing i (x, y) = Measure.dirac y) ∧
      ∀ x : Fin n → Bool, R.opinion n x = q ∧ R.featureLoss Φ n x = 0 ∧
        (let μ := R.jointLaw ha n x
          let V := fun ω => ∫ y, Φ y ∂(initialMeasure (Fin n → Bool) Bool ω)
          let c := ∫ y, Φ y ∂q
          (fun ω => √(n : ℝ) •
            (μ[V | ⨆ k, observed (Fin n → Bool) Bool (ProbabilityMeasure Bool) k] ω - c))
              =ᵐ[μ] fun ω => √(n : ℝ) • (V ω - c)) ∧
        ∫ z, ‖z‖ ^ 4 ∂(R.scaledFeatureLaw Φ n x : Measure H) =
          n ^ 2 * B ^ 4 * fourthEnvelope (a + n) /
            ((a + n + 1) * (a + n + 2) * (a + n + 3)) := by
  intro u w q Φ R
  obtain ⟨h0, h1, h2⟩ := optimalVariance_spec (a + n) B
  obtain ⟨h3, h4, h5⟩ := sign_weight hB h0 h1
  have hΦ : StronglyMeasurable Φ := stronglyMeasurable_bool _
  refine ⟨(coin_real h3 h4).1, norm_signFeature hB.le he, fun _ => rfl,
    fun i hi x y => refreshBefore_smoothing_of_lt q ha.le n hi x y,
    fun i hi x y => refreshBefore_smoothing_of_le q ha.le n hi x y, fun x => ?_⟩
  have h6 : R.opinion n x = q := refreshBefore_opinion q ha.le n le_rfl x
  have h7 : R.featureLoss Φ n x = 0 := featureLoss_eq_zero_of_identity R n x fun i hi z y =>
    refreshBefore_smoothing_of_le q ha.le n hi z y
  refine ⟨h6, h7, ?_, ?_⟩
  · have h8 := terminal_ae_eq_of_featureLoss_eq_zero R ha n x hΦ
      (MemLp.of_bound hΦ.aestronglyMeasurable B
        (ae_of_all _ fun b => (norm_signFeature hB.le he b).le)) h7
    rw [h6] at h8
    exact h8
  · rw [integral_fourth_refreshBefore ha hB.le he n h3 h4 h5 x, h2, ← mul_assoc]



theorem balanced_fourth (ha : 0 < a) (hB : 0 ≤ B) (he : ‖e‖ = 1) (n : ℕ) (x : Fin n → Bool) :
    ∫ z, ‖z‖ ^ 4 ∂((refreshBefore (coin (1 / 2) : Measure Bool) ha.le n).scaledFeatureLaw
        (signFeature B e) n x : Measure H) =
      3 * (n / (a + n + 1) * (n / (a + n + 3))) * B ^ 4 := by
  rw [integral_fourth_refreshBefore ha hB he n (w := 1 / 2) (by norm_num) (by norm_num)
    (u := B ^ 2) (by ring) x]
  have h1 : (0 : ℝ) < a + n + 1 := by positivity
  have h2 : (0 : ℝ) < a + n + 2 := by positivity
  have h3 : (0 : ℝ) < a + n + 3 := by positivity
  field_simp
  ring





theorem isLeast_fourth_constant (ha : 0 < a) (hB : 0 < B) (he : ‖e‖ = 1) :
    IsLeast {C : ℝ | ∀ (R : HarmonicRule Bool a) (Φ : Bool → H), (∀ b, ‖Φ b‖ ≤ B) →
      ∀ (n : ℕ) (x : Fin n → Bool), ∫ z, ‖z‖ ^ 4 ∂(R.scaledFeatureLaw Φ n x : Measure H) +
        R.featureLoss Φ n x ^ 2 ≤ C * B ^ 4} 3 := by
  refine ⟨fun R Φ hb n x => ?_, fun C hC => ?_⟩
  · obtain ⟨-, h1, h2, -⟩ := R.observed_fourth ha n x
      (stronglyMeasurable_bool Φ) hb
    exact h1.trans h2
  · have h1 (n : ℕ) : 3 * ((n : ℝ) / (a + n + 1) * (n / (a + n + 3))) ≤ C := by
      have h2 := hC (refreshBefore (coin (1 / 2) : Measure Bool) ha.le n) (signFeature B e)
        (fun b => (norm_signFeature hB.le he b).le) n fun _ => true
      rw [balanced_fourth ha hB.le he] at h2
      exact le_of_mul_le_mul_right ((le_add_of_nonneg_right (sq_nonneg _)).trans h2)
        (by positivity)
    have h3 (c : ℝ) : Tendsto (fun n : ℕ => (n : ℝ) / (a + n + c)) atTop (𝓝 1) := by
      refine (tendsto_natCast_div_add_atTop (a + c)).congr fun n => ?_
      rw [add_right_comm, add_comm (a + c)]
    have h4 : Tendsto (fun n : ℕ => 3 * ((n : ℝ) / (a + n + 1) * (n / (a + n + 3)))) atTop
        (𝓝 3) := by
      simpa using ((h3 1).mul (h3 3)).const_mul 3
    exact le_of_tendsto' h4 h1

end Example

end CovarianceLoss.PrintedSteps
