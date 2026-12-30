import CovarianceLoss.GaussianInterval.LawQuantile
import CovarianceLoss.IntegrableContinuation












namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal

universe u

section Definition

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
noncomputable def credibleRadius (Φ : E → H) (α : ℝ) (n : ℕ) (x : Fin n → E) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ 1 - α ≤ (continuation (R.future n) x).real
    {y | ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖ ≤ u}}

 
def credibleBall (Φ : E → H) (α : ℝ) (n : ℕ) (x : Fin n → E) : Set H :=
  {θ | ‖θ - ∫ z, Φ z ∂R.opinion n x‖ ≤ R.credibleRadius Φ α n x}

theorem credibleRadius_nonneg (Φ : E → H) (α : ℝ) (n : ℕ) (x : Fin n → E) :
    0 ≤ R.credibleRadius Φ α n x :=
  Real.sInf_nonneg fun _ hu => hu.1

end Definition

 
theorem featureVariance_le_sq {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Φ : E → H} {q : Measure E} [IsProbabilityMeasure q] {B : ℝ}
    (hB : ∀ x, ‖Φ x‖ ≤ B) : featureVariance q Φ ≤ B ^ 2 := by
  have h1 : ∫ x, ‖Φ x‖ ^ 2 ∂q ≤ ∫ _, B ^ 2 ∂q :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
      (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)
  rw [integral_const, probReal_univ, one_smul] at h1
  exact (sub_le_self _ (sq_nonneg _)).trans h1

section Radius

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty



theorem integral_norm_sq_terminalFeature (ha : 0 < a) (hΦ : StronglyMeasurable Φ) (n : ℕ)
    (x : Fin n → E) (hi : MemLp Φ 2 (R.opinion n x)) :
    ∫ y, ‖√n • (R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x)‖ ^ 2
        ∂(continuation (R.future n) x) =
      n / (a + n + 1) * featureVariance (R.opinion n x) Φ - R.featureLoss Φ n x := by
  have hF : Measurable fun u : H => √n • (u - ∫ z, Φ z ∂R.opinion n x) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  obtain ⟨_, _, _, _, hvar, _⟩ := R.jointLaw_hilbert ha n x hΦ hi
  have h1 := R.terminalFeature_map ha n x hΦ hi hF
  have h2 := congrArg (fun ν : Measure H => ∫ u, ‖u‖ ^ 2 ∂ν) h1
  have hsq (ν : Measure H) : AEStronglyMeasurable (fun u : H => ‖u‖ ^ 2) ν :=
    (continuous_norm.pow 2).aestronglyMeasurable
  rw [integral_map ((hF.comp (R.stronglyMeasurable_terminalFeature hΦ n x).measurable).aemeasurable)
    (hsq _)] at h2
  rw [R.featureLoss_eq_joint ha hΦ n x, ← hvar]
  refine h2.trans ?_
  rw [integral_map (hF.comp_aemeasurable
    (stronglyMeasurable_condExp.mono (iSup_le fun k => Filtration.le _ k)).measurable.aemeasurable)
    (hsq _)]
  rfl

theorem featureLoss_nonneg (ha : 0 < a) (hΦ : StronglyMeasurable Φ) (n : ℕ) (x : Fin n → E)
    (hi : MemLp Φ 2 (R.opinion n x)) : 0 ≤ R.featureLoss Φ n x :=
  (sq_nonneg _).trans (R.observed_transport ha n x hΦ hi).2.1



theorem sqrt_mul_credibleRadius_le (ha : 0 < a) (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB0 : 0 < B)
    (hB : ∀ x, ‖Φ x‖ ≤ B) {α : ℝ} (hα : 0 < α) (n : ℕ) (x : Fin n → E) :
    √n * R.credibleRadius Φ α n x ≤ B / √α := by
  have hsα : 0 < √α := Real.sqrt_pos.2 hα
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]
    positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hi : MemLp Φ 2 (R.opinion n x) := MemLp.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  set μ := continuation (R.future n) x with hμ
  set Z : (ℕ → E) → H := fun y => R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x with hZ
  have hZm : StronglyMeasurable Z :=
    (R.stronglyMeasurable_terminalFeature hΦ n x).sub stronglyMeasurable_const
  have hmoment : ∫ y, ‖√n • Z y‖ ^ 2 ∂μ ≤ B ^ 2 := by
    rw [R.integral_norm_sq_terminalFeature ha hΦ n x hi]
    have h1 : (n : ℝ) / (a + n + 1) ≤ 1 := (div_le_one₀ (by positivity)).2 (by linarith)
    have h2 := R.featureLoss_nonneg ha hΦ n x hi
    have h3 := featureVariance_le_sq (q := R.opinion n x) hB
    have h4 : 0 ≤ (n : ℝ) / (a + n + 1) := by positivity
    calc (n : ℝ) / (a + n + 1) * featureVariance (R.opinion n x) Φ - R.featureLoss Φ n x
        ≤ n / (a + n + 1) * B ^ 2 := by nlinarith
      _ ≤ 1 * B ^ 2 := by gcongr
      _ = B ^ 2 := one_mul _
  have hbound : ∀ᵐ y ∂μ, ‖R.terminalFeature Φ n x y‖ ≤ B := by
    filter_upwards [R.tendsto_terminalFeature ha n x hΦ (hi.integrable one_le_two)] with y hy
    refine le_of_tendsto' hy.norm fun k => ?_
    have h1 := norm_integral_le_of_norm_le_const (μ := R.future n k (withStart x k y))
      (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h1
  have hint : Integrable (fun y => ‖√n • Z y‖ ^ 2) μ := by
    refine Integrable.of_bound (((hZm.const_smul _).norm.pow 2).aestronglyMeasurable)
      ((√n * (B + B)) ^ 2) ?_
    have h1 : ‖∫ z, Φ z ∂R.opinion n x‖ ≤ B := by
      have h := norm_integral_le_of_norm_le_const (μ := R.opinion n x) (ae_of_all _ hB)
      rwa [probReal_univ, mul_one] at h
    filter_upwards [hbound] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg hsn.le]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add hy h1)) hsn.le) 2
  set u := B / √α / √n with hu
  have hu0 : 0 ≤ u := by positivity
  have hmeas : MeasurableSet {y | ‖Z y‖ ≤ u} :=
    measurableSet_le hZm.norm.measurable measurable_const
  have htail : μ.real {y | ‖Z y‖ ≤ u}ᶜ ≤ α := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun y => sq_nonneg ‖√n • Z y‖) hint
      (B ^ 2 / α)
    have h2 : {y | ‖Z y‖ ≤ u}ᶜ ⊆ {y | B ^ 2 / α ≤ ‖√n • Z y‖ ^ 2} := by
      intro y hy
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy
      rw [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hsn.le]
      calc B ^ 2 / α = (√n * u) ^ 2 := by
            rw [hu, mul_div_cancel₀ _ hsn.ne', div_pow, Real.sq_sqrt hα.le]
        _ ≤ (√n * ‖Z y‖) ^ 2 := by gcongr
    have h3 : B ^ 2 / α * μ.real {y | ‖Z y‖ ≤ u}ᶜ ≤ B ^ 2 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono h2) (by positivity)).trans (h1.trans hmoment)
    have h4 : 0 < B ^ 2 := by positivity
    calc μ.real {y | ‖Z y‖ ≤ u}ᶜ = α / B ^ 2 * (B ^ 2 / α * μ.real {y | ‖Z y‖ ≤ u}ᶜ) := by
          field_simp
      _ ≤ α / B ^ 2 * B ^ 2 := by gcongr
      _ = α := by field_simp
  have hcontent : 1 - α ≤ μ.real {y | ‖Z y‖ ≤ u} := by
    rw [probReal_compl_eq_one_sub hmeas] at htail
    linarith
  have hradius : R.credibleRadius Φ α n x ≤ u :=
    csInf_le ⟨0, fun _ h => h.1⟩ ⟨hu0, hcontent⟩
  calc √n * R.credibleRadius Φ α n x ≤ √n * u := by gcongr
    _ = B / √α := by rw [hu, mul_div_cancel₀ _ hsn.ne']

end Radius

section Attained

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}



theorem one_sub_le_measureReal_credibleBall (hΦ : StronglyMeasurable Φ) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (n : ℕ) (x : Fin n → E) :
    1 - α ≤ (continuation (R.future n) x).real
      {y | R.terminalFeature Φ n x y ∈ R.credibleBall Φ α n x} := by
  set μ := continuation (R.future n) x with hμ
  set N : (ℕ → E) → ℝ := fun y => ‖R.terminalFeature Φ n x y - ∫ z, Φ z ∂R.opinion n x‖ with hN
  have hNm : Measurable N :=
    ((R.stronglyMeasurable_terminalFeature hΦ n x).sub stronglyMeasurable_const).norm.measurable
  set ν := μ.map N with hν
  have hcdf (u : ℝ) : ν.real (Set.Iic u) = μ.real {y | N y ≤ u} := by
    rw [hν, map_measureReal_apply hNm measurableSet_Iic]
    rfl
  have hiff (u : ℝ) : lawQuantile ν (1 - α) ≤ u ↔ 1 - α ≤ μ.real {y | N y ≤ u} := by
    rw [lawQuantile_le_iff ν (by linarith) (by linarith), hcdf]
  have hq0 : 0 ≤ lawQuantile ν (1 - α) := by
    by_contra hcon
    have h1 := (hiff _).1 (le_refl (lawQuantile ν (1 - α)))
    have h2 : {y | N y ≤ lawQuantile ν (1 - α)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      exact hcon ((norm_nonneg _).trans hy)
    rw [h2, measureReal_empty] at h1
    linarith
  have hradius : R.credibleRadius Φ α n x = lawQuantile ν (1 - α) := by
    have h1 : {u : ℝ | 0 ≤ u ∧ 1 - α ≤ μ.real {y | N y ≤ u}} = Set.Ici (lawQuantile ν (1 - α)) := by
      ext u
      rw [Set.mem_ofPred_eq, Set.mem_Ici, ← hiff]
      exact ⟨fun h => h.2, fun h => ⟨hq0.trans h, h⟩⟩
    change sInf {u : ℝ | 0 ≤ u ∧ 1 - α ≤ μ.real {y | N y ≤ u}} = _
    rw [h1, csInf_Ici]
  have h1 := (hiff _).1 hradius.ge
  exact h1

end Attained

end CovarianceLoss.GaussianInterval.HarmonicRule
