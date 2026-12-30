import CovarianceLoss.CellStreams.CharFunLimit
















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit
open CovarianceLoss.SpectralCollapse
  CovarianceLoss.PersistentCoverage CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

section Between

variable {J : Type v} [DecidableEq J] [Fintype J] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

 
noncomputable def betweenSum (b p : J → ℝ) (μ : J → H) (n : ℕ) (l : ℕ → J) : H :=
  ∑ j, (√(n : ℝ) * (cellWeight b l n j - p j)) • μ j

 
noncomputable def frequencySum (p : J → ℝ) (μ : J → H) (n : ℕ) (l : ℕ → J) : H :=
  ∑ j, (√(n : ℝ) * ((visits l j n : ℝ) / n - p j)) • μ j

theorem sum_visits_smul (μ : J → H) (l : ℕ → J) (n : ℕ) :
    ∑ j, (visits l j n : ℝ) • μ j = ∑ i ∈ Finset.range n, μ (l i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [visits_succ, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    congr 1
    simp [ite_smul]

 
theorem frequencySum_eq (p : J → ℝ) (μ : J → H) (n : ℕ) (l : ℕ → J) :
    frequencySum p μ n l = ∑ i ∈ Finset.range n, (√(n : ℝ))⁻¹ • (μ (l i) - ∑ j, p j • μ j) := by
  have h4 : √(n : ℝ) / n = (√(n : ℝ))⁻¹ := Real.sqrt_div_self
  have h5 : (n : ℝ) * (√(n : ℝ))⁻¹ = √(n : ℝ) := by rw [← div_eq_mul_inv, Real.div_sqrt]
  have h6 (j : J) : (√(n : ℝ) * ((visits l j n : ℝ) / n - p j)) • μ j =
      (√(n : ℝ))⁻¹ • ((visits l j n : ℝ) • μ j) - √(n : ℝ) • (p j • μ j) := by
    rw [smul_smul, smul_smul, ← sub_smul, ← h4]
    congr 1
    ring
  rw [frequencySum, Finset.sum_congr rfl fun j _ => h6 j, Finset.sum_sub_distrib,
    ← Finset.smul_sum, ← Finset.smul_sum, sum_visits_smul, ← Finset.smul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_comm _ (n : ℝ), h5]

variable {b : J → ℝ}

theorem cellWeight_le_one (hb : ∀ j, 0 < b j) (l : ℕ → J) (n : ℕ) (j : J) :
    cellWeight b l n j ≤ 1 := by
  have h1 : b j ≤ ∑ i, b i :=
    Finset.single_le_sum (f := b) (fun i _ => (hb i).le) (Finset.mem_univ j)
  have h2 : (visits l j n : ℝ) ≤ n := by exact_mod_cast visits_le l j n
  have h3 : 0 < ∑ i, b i + n := by linarith [hb j, Nat.cast_nonneg (α := ℝ) n]
  exact (div_le_one₀ h3).2 (add_le_add h1 h2)

 
theorem abs_cellWeight_sub_le (hb : ∀ j, 0 < b j) (l : ℕ → J) {n : ℕ} (hn : 0 < n) (j : J) :
    |cellWeight b l n j - (visits l j n : ℝ) / n| ≤ (∑ i, b i) / n := by
  have h1 : b j ≤ ∑ i, b i :=
    Finset.single_le_sum (f := b) (fun i _ => (hb i).le) (Finset.mem_univ j)
  have h2 : (visits l j n : ℝ) ≤ n := by exact_mod_cast visits_le l j n
  have h3 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : 0 < ∑ i, b i := (hb j).trans_le h1
  have h5 : (0 : ℝ) ≤ visits l j n := Nat.cast_nonneg _
  have h6 : cellWeight b l n j - (visits l j n : ℝ) / n =
      (b j * n - (∑ i, b i) * visits l j n) / ((∑ i, b i + n) * n) := by
    rw [cellWeight]
    field_simp
    ring
  rw [h6, abs_div, abs_of_pos (by positivity : 0 < (∑ i, b i + n) * (n : ℝ)),
    div_le_div_iff₀ (by positivity) h3]
  have h7 : |b j * n - (∑ i, b i) * visits l j n| ≤ (∑ i, b i) * n := by
    rw [abs_le]
    constructor
    · linarith [mul_nonneg (hb j).le h3.le, mul_le_mul_of_nonneg_left h2 h4.le]
    · linarith [mul_nonneg h4.le h5, mul_le_mul_of_nonneg_right h1 h3.le]
  calc |b j * n - (∑ i, b i) * visits l j n| * n ≤ (∑ i, b i) * n * n :=
        mul_le_mul_of_nonneg_right h7 h3.le
    _ ≤ (∑ i, b i) * ((∑ i, b i + n) * n) := by nlinarith [mul_pos h4 h3, mul_pos h4 h4]



theorem norm_betweenSum_sub_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (hb : ∀ j, 0 < b j) (p : J → ℝ) (μ : J → H) (T : H →L[ℝ] G) {n : ℕ} (hn : 0 < n) (l : ℕ → J) :
    ‖T (betweenSum b p μ n l) - T (frequencySum p μ n l)‖ ≤
      (√(n : ℝ))⁻¹ * (∑ i, b i) * ∑ j, ‖T (μ j)‖ := by
  have h4 : √(n : ℝ) / n = (√(n : ℝ))⁻¹ := Real.sqrt_div_self
  rw [← map_sub, betweenSum, frequencySum, ← Finset.sum_sub_distrib, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_smul, ← mul_sub, sub_sub_sub_cancel_right, map_smul, norm_smul, Real.norm_eq_abs,
    abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), ← h4]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc √(n : ℝ) * |cellWeight b l n j - (visits l j n : ℝ) / n| ≤ √(n : ℝ) * ((∑ i, b i) / n) :=
        mul_le_mul_of_nonneg_left (abs_cellWeight_sub_le hb l hn j) (Real.sqrt_nonneg _)
    _ = _ := by ring

end Between

section BetweenLimit

variable {J : Type v} [DecidableEq J] [Fintype J] [Nonempty J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {ν : Measure J} [IsProbabilityMeasure ν] {b : J → ℝ} {μ : J → H}

omit [Nonempty J] [DecidableEq J] [CompleteSpace H] [InnerProductSpace ℝ H] in
theorem stronglyMeasurable_labelled (f : J → H) : StronglyMeasurable f :=
  StronglyMeasurable.of_discrete

omit [Nonempty J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J] [CompleteSpace H]
  [InnerProductSpace ℝ H] in
theorem norm_labelled_le (f : J → H) (j : J) : ‖f j‖ ≤ ∑ i, ‖f i‖ :=
  Finset.single_le_sum (f := fun i => ‖f i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

omit [Nonempty J] [DecidableEq J] in
theorem integral_labelled (f : J → H) : ∫ j, f j ∂ν = ∑ j, ν.real {j} • f j :=
  integral_fintype Integrable.of_finite

omit [Nonempty J] [CompleteSpace H] in
theorem stronglyMeasurable_betweenSum (b p : J → ℝ) (μ : J → H) (n : ℕ) :
    StronglyMeasurable (betweenSum b p μ n) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun j _ => StronglyMeasurable.smul_const ?_ _
  have h1 : Measurable fun l : ℕ → J => (visits l j n : ℝ) :=
    measurable_from_nat.comp (measurable_visits j n)
  exact (((h1.const_add _).div_const _).sub_const _).const_mul _ |>.stronglyMeasurable

omit [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] [CompleteSpace H] in
theorem norm_betweenSum_le (hb : ∀ j, 0 < b j) {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (μ : J → H) (n : ℕ) (l : ℕ → J) : ‖betweenSum b p μ n l‖ ≤ √(n : ℝ) * ∑ j, ‖μ j‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ?_) (Real.sqrt_nonneg _)
  rw [abs_le]
  constructor
  · linarith [cellWeight_nonneg hb l n j, hp1 j]
  · linarith [cellWeight_le_one hb l n j, hp j]



theorem integral_norm_sq_frequencySum (μ : J → H) {n : ℕ} (hn : 0 < n) :
    ∫ l, ‖frequencySum (fun j => ν.real {j}) μ n l‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => ν) =
      featureVariance ν μ := by
  have hμ := stronglyMeasurable_labelled μ
  have hB := norm_labelled_le μ
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [frequencySum_eq, ← integral_labelled]
  rw [integral_norm_sq_sum (P := ν) (ζ := fun _ j => (√(n : ℝ))⁻¹ • (μ j - ∫ i, μ i ∂ν))
    (fun _ => (hμ.sub stronglyMeasurable_const).const_smul _)
    (b := (√(n : ℝ))⁻¹ * (2 * ∑ i, ‖μ i‖)) (fun _ j => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (norm_sub_integral_le hB j)
        (inv_nonneg.2 (Real.sqrt_nonneg _)))
    (fun _ => by rw [integral_smul, integral_centred hμ hB, smul_zero])]
  simp only [integral_norm_sq_smul_centred hμ hB]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow, Real.sq_sqrt h1.le, ← mul_assoc,
    mul_inv_cancel₀ h1.ne', one_mul]



theorem exists_between_tail_bound (hb : ∀ j, 0 < b j) (μ : J → H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : H →L[ℝ] H) (n : ℕ),
      ∫ l, ‖T (betweenSum b (fun j => ν.real {j}) μ n l)‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => ν) ≤
        K * ∑ j, ‖T (μ j)‖ ^ 2 := by
  set a := ∑ i, b i with ha
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => (hb i).le
  refine ⟨2 * 1 + 2 * (a ^ 2 * Fintype.card J), by positivity, fun T n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [betweenSum, Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_smul,
      Finset.sum_const_zero, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero]
    positivity
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hTf (l : ℕ → J) : T (frequencySum (fun j => ν.real {j}) μ n l) =
      frequencySum (fun j => ν.real {j}) (fun j => T (μ j)) n l := by
    simp only [frequencySum, map_sum, map_smul]
  have h2 (l : ℕ → J) : ‖T (betweenSum b (fun j => ν.real {j}) μ n l)‖ ^ 2 ≤
      2 * ‖frequencySum (fun j => ν.real {j}) (fun j => T (μ j)) n l‖ ^ 2 +
        2 * (a ^ 2 * Fintype.card J * ∑ j, ‖T (μ j)‖ ^ 2) := by
    have h3 := norm_betweenSum_sub_le hb (fun j => ν.real {j}) μ T hn l
    rw [hTf] at h3
    set x := T (betweenSum b (fun j => ν.real {j}) μ n l)
    set y := frequencySum (fun j => ν.real {j}) (fun j => T (μ j)) n l
    have h4 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by linarith [norm_sub_norm_le x y]
    have h5 : ‖x - y‖ ≤ a * ∑ j, ‖T (μ j)‖ := by
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      refine mul_le_of_le_one_left ha0 (inv_le_one_of_one_le₀ ?_)
      rwa [Real.one_le_sqrt]
    have h6 : (∑ j, ‖T (μ j)‖) ^ 2 ≤ Fintype.card J * ∑ j, ‖T (μ j)‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset J))
        (f := fun j => ‖T (μ j)‖)
    have h7 : ‖x‖ ^ 2 ≤ (‖y‖ + ‖x - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have h8 : ‖x - y‖ ^ 2 ≤ (a * ∑ j, ‖T (μ j)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    rw [mul_pow] at h8
    have h9 := mul_le_mul_of_nonneg_left h6 (sq_nonneg a)
    nlinarith [sq_nonneg (‖y‖ - ‖x - y‖)]
  have hfm : StronglyMeasurable (frequencySum (fun j => ν.real {j}) (fun j => T (μ j)) n) := by
    refine Finset.stronglyMeasurable_fun_sum _ fun j _ => StronglyMeasurable.smul_const ?_ _
    have h3 : Measurable fun l : ℕ → J => (visits l j n : ℝ) :=
      measurable_from_nat.comp (measurable_visits j n)
    exact ((h3.div_const _).sub_const _).const_mul _ |>.stronglyMeasurable
  have hfb (l : ℕ → J) : ‖frequencySum (fun j => ν.real {j}) (fun j => T (μ j)) n l‖ ≤
      √(n : ℝ) * ∑ j, ‖T (μ j)‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ?_)
      (Real.sqrt_nonneg _)
    have h3 : (visits l j n : ℝ) / n ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast visits_le l j n) (Nat.cast_nonneg _)
    have h4 : (0 : ℝ) ≤ (visits l j n : ℝ) / n := by positivity
    have h5 : ν.real {j} ≤ 1 := measureReal_le_one
    have h6 : 0 ≤ ν.real {j} := measureReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  have hfi : Integrable (fun l => ‖frequencySum (fun j => ν.real {j}) (fun j => T (μ j)) n l‖ ^ 2)
      (Measure.infinitePi fun _ : ℕ => ν) :=
    (memLp_two_of_norm_le hfm hfb _).norm.integrable_sq
  have hsi : Integrable (fun l =>
      2 * ‖frequencySum (fun j => ν.real {j}) (fun j => T (μ j)) n l‖ ^ 2 +
        2 * (a ^ 2 * Fintype.card J * ∑ j, ‖T (μ j)‖ ^ 2)) (Measure.infinitePi fun _ : ℕ => ν) :=
    (hfi.const_mul 2).add (integrable_const _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun l => sq_nonneg _) hsi (ae_of_all _ h2)).trans ?_
  rw [integral_add (hfi.const_mul 2) (integrable_const _), integral_const_mul,
    integral_norm_sq_frequencySum (fun j => T (μ j)) hn, integral_const, probReal_univ, one_smul]
  have h4 : featureVariance ν (fun j => T (μ j)) ≤ ∑ j, ‖T (μ j)‖ ^ 2 := by
    have h5 : ∫ j, ‖T (μ j)‖ ^ 2 ∂ν ≤ ∑ j, ‖T (μ j)‖ ^ 2 := by
      rw [integral_fintype Integrable.of_finite]
      exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (sq_nonneg _) measureReal_le_one
    rw [featureVariance]
    linarith [sq_nonneg ‖∫ j, T (μ j) ∂ν‖]
  linarith

 
noncomputable def labelRow {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ν : Measure J)
    (f : J → F) (n : ℕ) (j : J) : F := (√(n : ℝ))⁻¹ • (f j - ∫ i, f i ∂ν)

omit [DecidableEq J] [Nonempty J] in
theorem inner_labelRow (u : H) (n : ℕ) (j : J) :
    ⟪u, labelRow ν μ n j⟫ = labelRow ν (fun j => ⟪u, μ j⟫) n j := by
  rw [labelRow, labelRow, real_inner_smul_right, inner_sub_right,
    integral_inner Integrable.of_finite, smul_eq_mul]

omit [DecidableEq J] [Nonempty J] [MeasurableSingletonClass J] [CompleteSpace H] in
theorem norm_labelRow_le (n : ℕ) (j : J) :
    ‖labelRow ν μ n j‖ ≤ (√(n : ℝ))⁻¹ * (2 * ∑ i, ‖μ i‖) := by
  rw [labelRow, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left (norm_sub_integral_le (norm_labelled_le μ) j)
    (inv_nonneg.2 (Real.sqrt_nonneg _))

omit [DecidableEq J] [Nonempty J] in
theorem integral_labelRow (n : ℕ) : ∫ j, labelRow ν μ n j ∂ν = 0 := by
  simp only [labelRow]
  rw [integral_smul, integral_centred (stronglyMeasurable_labelled μ) (norm_labelled_le μ),
    smul_zero]

omit [DecidableEq J] [Nonempty J] in
theorem tendsto_sum_labelRow (μ : J → H) : Tendsto (fun n : ℕ => ∑ _i ∈ Finset.range n,
    ∫ j, ‖labelRow ν μ n j‖ ^ 2 ∂ν) atTop (𝓝 (featureVariance ν μ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [labelRow,
    integral_norm_sq_smul_centred (stronglyMeasurable_labelled μ) (norm_labelled_le μ)]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow, Real.sq_sqrt h1.le, ← mul_assoc,
    mul_inv_cancel₀ h1.ne', one_mul]

theorem tendsto_inv_sqrt : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

omit [MeasurableSpace J] [MeasurableSingletonClass J] [Nonempty J] [CompleteSpace H] in
 
theorem tendsto_betweenSum_sub (hb : ∀ j, 0 < b j) (p : J → ℝ) (μ : J → H) (l : ℕ → J) :
    Tendsto (fun n => betweenSum b p μ n l - frequencySum p μ n l) atTop (𝓝 0) := by
  have h1 := (tendsto_inv_sqrt.mul_const (∑ i, b i)).mul_const (∑ j, ‖μ j‖)
  rw [zero_mul, zero_mul] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact norm_betweenSum_sub_le hb p μ (ContinuousLinearMap.id ℝ H) hn l

variable [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]



theorem exists_between_limit (hb : ∀ j, 0 < b j) (μ : J → H) :
    ∃ N : ProbabilityMeasure H, IsGaussian (N : Measure H) ∧ (∫ x, x ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id = featureCovariance ν μ ∧
      TendstoInDistribution (fun n => betweenSum b (fun j => ν.real {j}) μ n) atTop id
        (fun _ => Measure.infinitePi fun _ : ℕ => ν) (N : Measure H) := by
  obtain ⟨N, h1, h2, h3, h4⟩ := exists_gaussian_limit_sum (P := ν)
    (ζ := fun n _ j => labelRow ν μ n j) (fun n _ => stronglyMeasurable_labelled _)
    (b := fun n => (√(n : ℝ))⁻¹ * (2 * ∑ i, ‖μ i‖)) (by simpa using tendsto_inv_sqrt.mul_const _)
    (fun n _ j => norm_labelRow_le n j) (fun n _ => integral_labelRow n)
    (memLp_two_of_norm_le (stronglyMeasurable_labelled μ) (norm_labelled_le μ) ν)
    (tendsto_sum_labelRow μ) fun u => by
      simp only [inner_labelRow]
      exact tendsto_sum_labelRow fun j => ⟪u, μ j⟫
  refine ⟨N, h1, h2, h3, ?_⟩
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id h4 ?_ fun n =>
    (stronglyMeasurable_betweenSum b _ μ n).measurable.aemeasurable
  have h5 (n : ℕ) : (fun l : ℕ → J => ∑ i ∈ Finset.range n, labelRow ν μ n (l i)) =
      frequencySum (fun j => ν.real {j}) μ n := funext fun l => by
    rw [frequencySum_eq, ← integral_labelled]
    rfl
  have h6 (n : ℕ) : StronglyMeasurable fun l : ℕ → J =>
      ∑ i ∈ Finset.range n, labelRow ν μ n (l i) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      (stronglyMeasurable_labelled (labelRow ν μ n)).comp_measurable (measurable_pi_apply i)
  refine tendstoInMeasure_of_tendsto_ae (fun n =>
    ((stronglyMeasurable_betweenSum b _ μ n).sub (h6 n)).aestronglyMeasurable)
      (ae_of_all _ fun l => ?_)
  refine (tendsto_betweenSum_sub hb (fun j => ν.real {j}) μ l).congr fun n => ?_
  exact congrArg (betweenSum b (fun j => ν.real {j}) μ n l - ·) (congrFun (h5 n) l).symm

end BetweenLimit

section Total

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {J : Type v}
  [DecidableEq J] [Fintype J] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {b : J → ℝ} {c : ℝ} {κ S₀ : J → Measure E} [∀ j, IsProbabilityMeasure (κ j)]
  [∀ j, IsProbabilityMeasure (S₀ j)] {Φ : E → H} {B : ℝ}

 
theorem mul_cellWeight_sq_le (hb : ∀ j, 0 < b j) (l : ℕ → J) (n : ℕ) (j : J) :
    n * cellWeight b l n j ^ 2 ≤ b j + visits l j n := by
  have h1 : b j ≤ ∑ i, b i :=
    Finset.single_le_sum (f := b) (fun i _ => (hb i).le) (Finset.mem_univ j)
  have h2 : (visits l j n : ℝ) ≤ n := by exact_mod_cast visits_le l j n
  have h3 : 0 < ∑ i, b i + n := by linarith [hb j, Nat.cast_nonneg (α := ℝ) n]
  have h4 : 0 ≤ b j + visits l j n := add_nonneg (hb j).le (Nat.cast_nonneg _)
  have h5 : n * cellWeight b l n j ≤ b j + visits l j n := by
    rw [cellWeight, ← mul_div_assoc, div_le_iff₀ h3, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [hb j]) h4
  calc n * cellWeight b l n j ^ 2 = n * cellWeight b l n j * cellWeight b l n j := by ring
    _ ≤ (b j + visits l j n) * 1 :=
        mul_le_mul h5 (cellWeight_le_one hb l n j) (cellWeight_nonneg hb l n j) h4
    _ = _ := mul_one _



theorem exists_within_tail_bound (hb : ∀ j, 0 < b j) (hc : 1 / 2 < c) (hc1 : c ≤ 1)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : H →L[ℝ] H) (n : ℕ) (l : ℕ → J),
      ∫ y, ‖T (withinSum b c κ S₀ Φ n l y)‖ ^ 2 ∂(streamLaw κ) ≤
        K * ∑ j, (‖T (∫ z, Φ z ∂S₀ j - ∫ z, Φ z ∂κ j)‖ ^ 2 +
          ∫ y, ‖T (Φ y - ∫ z, Φ z ∂κ j)‖ ^ 2 ∂κ j) := by
  have hc0 : 0 ≤ c := (one_half_pos.trans hc).le
  choose C hC h using fun j =>
    exists_second_moment_bound_mass (E := E) (P := κ j) (S₀ := S₀ j) (hb j) hc hc1
  refine ⟨Fintype.card J * ∑ j, C j, mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun j _ => hC j), fun T n l => ?_⟩
  set X : J → (ℕ → E) → H := fun j y =>
    ∫ z, Φ z ∂localState (b j) c (S₀ j) y (visits l j n) - ∫ z, Φ z ∂κ j with hX
  set R : J → ℝ := fun j => ‖T (∫ z, Φ z ∂S₀ j - ∫ z, Φ z ∂κ j)‖ ^ 2 +
    ∫ y, ‖T (Φ y - ∫ z, Φ z ∂κ j)‖ ^ 2 ∂κ j with hR
  have hR0 (j : J) : 0 ≤ R j := add_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hXm (j : J) : StronglyMeasurable (X j) :=
    (stronglyMeasurable_integral_localState (hb j) hc0 hc1 hΦ hB _).sub stronglyMeasurable_const
  have hXB (j : J) (y : ℕ → E) : ‖X j y‖ ≤ 2 * B := by
    have h1 := isProbabilityMeasure_localState (z := y) (S₀ := S₀ j) (hb j) hc0 hc1 (visits l j n)
    have h2 (μ : Measure E) [IsProbabilityMeasure μ] : ‖∫ z, Φ z ∂μ‖ ≤ B := by
      simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hB)
    linarith [norm_sub_le (∫ z, Φ z ∂localState (b j) c (S₀ j) y (visits l j n)) (∫ z, Φ z ∂κ j),
      h2 (localState (b j) c (S₀ j) y (visits l j n)), h2 (κ j)]
  have hi (j : J) : Integrable (fun y : J → ℕ → E => ‖T (X j (y j))‖ ^ 2) (streamLaw κ) := by
    refine Integrable.of_bound (((T.continuous.comp_stronglyMeasurable (hXm j)).norm.pow
      2).comp_measurable (measurable_pi_apply j)).aestronglyMeasurable ((‖T‖ * (2 * B)) ^ 2)
        (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm_of_le (hXB j _)) 2
  have h1 (y : J → ℕ → E) : ‖T (withinSum b c κ S₀ Φ n l y)‖ ^ 2 ≤
      Fintype.card J * ∑ j, (b j + visits l j n) * ‖T (X j (y j))‖ ^ 2 := by
    have h2 : ‖T (withinSum b c κ S₀ Φ n l y)‖ ≤
        ∑ j, √(n : ℝ) * cellWeight b l n j * ‖T (X j (y j))‖ := by
      rw [withinSum, map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [map_smul, norm_smul, Real.norm_of_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (cellWeight_nonneg hb l n j))]
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    refine (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset J))).trans ?_
    rw [Finset.card_univ]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_right (mul_cellWeight_sq_le hb l n j) (sq_nonneg _)
  have h2 (j : J) : (b j + visits l j n) * ∫ y : J → ℕ → E, ‖T (X j (y j))‖ ^ 2 ∂(streamLaw κ) ≤
      C j * R j := by
    have h3 := h j hΦ hB T (visits l j n)
    rwa [← map_stream κ j, integral_map (measurable_pi_apply j).aemeasurable
      ((T.continuous.comp_stronglyMeasurable (hXm j)).norm.pow 2).aestronglyMeasurable] at h3
  have hsi : Integrable (fun y : J → ℕ → E =>
      Fintype.card J * ∑ j, (b j + visits l j n) * ‖T (X j (y j))‖ ^ 2) (streamLaw κ) :=
    (integrable_finsetSum _ fun j _ => (hi j).const_mul _).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) hsi (ae_of_all _ h1)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (hi j).const_mul _, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  refine (h2 j).trans ?_
  exact Finset.single_le_sum (f := fun k => C j * R k) (fun k _ => mul_nonneg (hC j) (hR0 k))
    (Finset.mem_univ j)

end Total

section Limit

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {J : Type v}
  [DecidableEq J] [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {ν : Measure J}
  [IsProbabilityMeasure ν] {b : J → ℝ} {c : ℝ} {κ S₀ : J → Measure E}
  [∀ j, IsProbabilityMeasure (κ j)] [∀ j, IsProbabilityMeasure (S₀ j)] {Φ : E → H} {B : ℝ}

omit [StandardBorelSpace E] [Nonempty E] [Nonempty J] [∀ j, IsProbabilityMeasure (κ j)] in
theorem measurable_withinSum (hb : ∀ j, 0 < b j) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (n : ℕ) :
    Measurable fun q : (ℕ → J) × (J → ℕ → E) => withinSum b c κ S₀ Φ n q.1 q.2 := by
  refine Finset.measurable_fun_sum _ fun j _ => Measurable.smul ?_ ?_
  · have h1 : Measurable fun l : ℕ → J => (visits l j n : ℝ) :=
      measurable_from_nat.comp (measurable_visits j n)
    exact (((h1.const_add _).div_const _).const_mul _).comp measurable_fst
  · have h1 : Measurable fun q : ℕ × (ℕ → E) => ∫ z, Φ z ∂localState (b j) c (S₀ j) q.2 q.1 :=
      measurable_from_prod_countable_right fun m =>
        (stronglyMeasurable_integral_localState (hb j) hc0 hc1 hΦ hB m).measurable
    exact (h1.comp (((measurable_visits j n).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))).sub_const _

omit [StandardBorelSpace E] [Nonempty E] [Nonempty J] [MeasurableSpace J]
  [MeasurableSingletonClass J] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [CompleteSpace H] in
theorem norm_withinSum_le (hb : ∀ j, 0 < b j) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hB : ∀ x, ‖Φ x‖ ≤ B)
    (n : ℕ) (l : ℕ → J) (y : J → ℕ → E) :
    ‖withinSum b c κ S₀ Φ n l y‖ ≤ ∑ _j : J, √(n : ℝ) * (2 * B) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 := isProbabilityMeasure_localState (z := y j) (S₀ := S₀ j) (hb j) hc0 hc1 (visits l j n)
  have h2 (μ : Measure E) [IsProbabilityMeasure μ] : ‖∫ z, Φ z ∂μ‖ ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hB)
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (cellWeight_nonneg hb l n j))]
  refine mul_le_mul (mul_le_of_le_one_right (Real.sqrt_nonneg _) (cellWeight_le_one hb l n j)) ?_
    (norm_nonneg _) (Real.sqrt_nonneg _)
  linarith [norm_sub_le (∫ z, Φ z ∂localState (b j) c (S₀ j) (y j) (visits l j n)) (∫ z, Φ z ∂κ j),
    h2 (localState (b j) c (S₀ j) (y j) (visits l j n)), h2 (κ j)]

 
noncomputable def cellSum (ν : Measure J) (b : J → ℝ) (c : ℝ) (κ S₀ : J → Measure E) (Φ : E → H)
    (n : ℕ) (q : (ℕ → J) × (J → ℕ → E)) : H :=
  betweenSum b (fun j => ν.real {j}) (fun j => ∫ z, Φ z ∂κ j) n q.1 +
    withinSum b c κ S₀ Φ n q.1 q.2

omit [StandardBorelSpace E] [Nonempty E] [Nonempty J] [∀ j, IsProbabilityMeasure (κ j)]
  [IsProbabilityMeasure ν] in
theorem measurable_cellSum (hb : ∀ j, 0 < b j) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (n : ℕ) :
    Measurable (cellSum ν b c κ S₀ Φ n) :=
  ((stronglyMeasurable_betweenSum b _ _ n).measurable.comp measurable_fst).add
    (measurable_withinSum hb hc0 hc1 hΦ hB n)

omit [StandardBorelSpace E] [Nonempty E] [Nonempty J] [MeasurableSingletonClass J]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [CompleteSpace H] in
theorem norm_cellSum_le (hb : ∀ j, 0 < b j) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hB : ∀ x, ‖Φ x‖ ≤ B)
    (n : ℕ) (q : (ℕ → J) × (J → ℕ → E)) : ‖cellSum ν b c κ S₀ Φ n q‖ ≤
      √(n : ℝ) * ∑ j, ‖∫ z, Φ z ∂κ j‖ + ∑ _j : J, √(n : ℝ) * (2 * B) :=
  (norm_add_le _ _).trans (add_le_add (norm_betweenSum_le hb (fun _ => measureReal_nonneg)
    (fun _ => measureReal_le_one) _ n _) (norm_withinSum_le hb hc0 hc1 hB n _ _))

 
noncomputable def tailBound (K K' : ℝ) (κ S₀ : J → Measure E) (Φ : E → H) (T : H →L[ℝ] H) : ℝ :=
  2 * (K * ∑ j, ‖T (∫ z, Φ z ∂κ j)‖ ^ 2) +
    2 * (K' * ∑ j, (‖T (∫ z, Φ z ∂S₀ j - ∫ z, Φ z ∂κ j)‖ ^ 2 +
      ∫ y, ‖T (Φ y - ∫ z, Φ z ∂κ j)‖ ^ 2 ∂κ j))

omit [StandardBorelSpace E] [Nonempty E] [DecidableEq J] [Nonempty J] [MeasurableSpace J]
  [MeasurableSingletonClass J] [∀ j, IsProbabilityMeasure (S₀ j)] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] [CompleteSpace H] in
theorem tendsto_tailBound {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ H) (K K' : ℝ)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) :
    Tendsto (fun s : Finset ι => tailBound K K' κ S₀ Φ (residualMap e s)) atTop (𝓝 0) := by
  have h1 := tendsto_finsetSum (Finset.univ : Finset J) fun j _ =>
    tendsto_residual_vector e (∫ z, Φ z ∂κ j)
  have h2 := tendsto_finsetSum (Finset.univ : Finset J) fun j _ =>
    (tendsto_residual_vector e (∫ z, Φ z ∂S₀ j - ∫ z, Φ z ∂κ j)).add
      (tendsto_residual_integral e (ρ := κ j) (Ψ := fun y => Φ y - ∫ z, Φ z ∂κ j)
        ((memLp_two_of_norm_le hΦ hB (κ j)).sub (memLp_const _)))
  simp only [add_zero, Finset.sum_const_zero] at h1 h2
  have h3 := ((h1.const_mul K).const_mul 2).add ((h2.const_mul K').const_mul 2)
  simp only [mul_zero, add_zero] at h3
  exact h3

 
theorem exists_cellSum_tail_bound (hb : ∀ j, 0 < b j) (hc : 1 / 2 < c) (hc1 : c ≤ 1)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) :
    ∃ K K' : ℝ, ∀ (T : H →L[ℝ] H) (n : ℕ), ∫ q, ‖T (cellSum ν b c κ S₀ Φ n q)‖ ^ 2
      ∂((Measure.infinitePi fun _ : ℕ => ν).prod (streamLaw κ)) ≤ tailBound K K' κ S₀ Φ T := by
  have hc0 : 0 ≤ c := (one_half_pos.trans hc).le
  obtain ⟨K, -, h1⟩ := exists_between_tail_bound (ν := ν) hb fun j => ∫ z, Φ z ∂κ j
  obtain ⟨K', -, h2⟩ := exists_within_tail_bound (κ := κ) (S₀ := S₀) hb hc hc1 hΦ hB
  refine ⟨K, K', fun T n => ?_⟩
  set D : (ℕ → J) → H := betweenSum b (fun j => ν.real {j}) (fun j => ∫ z, Φ z ∂κ j) n with hD
  set W : (ℕ → J) × (J → ℕ → E) → H := fun q => withinSum b c κ S₀ Φ n q.1 q.2 with hW
  have hDm : Measurable D := (stronglyMeasurable_betweenSum b _ _ n).measurable
  have hWm : Measurable W := measurable_withinSum hb hc0 hc1 hΦ hB n
  have hTm {Ω : Type _} [MeasurableSpace Ω] {f : Ω → H} (hf : Measurable f) :
      StronglyMeasurable fun ω => T (f ω) :=
    T.continuous.comp_stronglyMeasurable hf.stronglyMeasurable
  have hDi : Integrable (fun q : (ℕ → J) × (J → ℕ → E) => ‖T (D q.1)‖ ^ 2)
      ((Measure.infinitePi fun _ : ℕ => ν).prod (streamLaw κ)) :=
    (memLp_two_of_norm_le (hTm (hDm.comp measurable_fst)) (fun q => T.le_opNorm_of_le
      (norm_betweenSum_le hb (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one) _ n _))
        _).norm.integrable_sq
  have hWi : Integrable (fun q => ‖T (W q)‖ ^ 2)
      ((Measure.infinitePi fun _ : ℕ => ν).prod (streamLaw κ)) :=
    (memLp_two_of_norm_le (hTm hWm) (fun q => T.le_opNorm_of_le
      (norm_withinSum_le hb hc0 hc1 hB n q.1 q.2)) _).norm.integrable_sq
  have h3 (q : (ℕ → J) × (J → ℕ → E)) : ‖T (cellSum ν b c κ S₀ Φ n q)‖ ^ 2 ≤
      2 * ‖T (D q.1)‖ ^ 2 + 2 * ‖T (W q)‖ ^ 2 := by
    have h4 : T (cellSum ν b c κ S₀ Φ n q) = T (D q.1) + T (W q) := map_add T _ _
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (T (D q.1)) (T (W q))) 2
    rw [h4]
    nlinarith [sq_nonneg (‖T (D q.1)‖ - ‖T (W q)‖)]
  have hsi : Integrable (fun q => 2 * ‖T (D q.1)‖ ^ 2 + 2 * ‖T (W q)‖ ^ 2)
      ((Measure.infinitePi fun _ : ℕ => ν).prod (streamLaw κ)) :=
    (hDi.const_mul 2).add (hWi.const_mul 2)
  refine (integral_mono_of_nonneg (ae_of_all _ fun q => sq_nonneg _) hsi (ae_of_all _ h3)).trans ?_
  rw [integral_add (hDi.const_mul 2) (hWi.const_mul 2), integral_const_mul, integral_const_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  · rw [integral_prod _ hDi]
    simp only [integral_const, probReal_univ, one_smul]
    exact h1 T n
  · rw [integral_prod _ hWi]
    refine (integral_mono_of_nonneg (ae_of_all _ fun l => integral_nonneg fun _ => sq_nonneg _)
      (integrable_const _) (ae_of_all _ fun l => h2 T n l)).trans ?_
    rw [integral_const, probReal_univ, one_smul]




theorem exists_cellSum_limit (hb : ∀ j, 0 < b j) (hc : 1 / 2 < c) (hc1 : c ≤ 1)
    (hΦ : StronglyMeasurable Φ) (hB : ∀ x, ‖Φ x‖ ≤ B) (hν : ∀ j, 0 < ν.real {j}) :
    ∃ N : ProbabilityMeasure H, IsGaussian (N : Measure H) ∧ (∫ x, x ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id = featureCovariance ν (fun j => ∫ z, Φ z ∂κ j) +
        (c ^ 2 / (2 * c - 1)) • ∑ j, ν.real {j} • featureCovariance (κ j) Φ ∧
      TendstoInDistribution (cellSum ν b c κ S₀ Φ) atTop id
        (fun _ => (Measure.infinitePi fun _ : ℕ => ν).prod (streamLaw κ)) (N : Measure H) := by
  have hc0 : 0 ≤ c := (one_half_pos.trans hc).le
  have hκ : (0 : ℝ) < 2 * c - 1 := by linarith
  obtain ⟨ND, hD1, hD2, hD3, hD4⟩ := exists_between_limit (ν := ν) hb fun j => ∫ z, Φ z ∂κ j
  obtain ⟨NW, hW1, hW2, hW3, hW4⟩ := exists_within_limit (κ := κ) (S₀ := S₀) hb hc hc1 hΦ hB hν
  set Λ := (Measure.infinitePi fun _ : ℕ => ν).prod (streamLaw κ) with hΛ
  set CD := featureCovariance ν (fun j => ∫ z, Φ z ∂κ j) with hCD
  set CW := (c ^ 2 / (2 * c - 1)) • ∑ j, ν.real {j} • featureCovariance (κ j) Φ with hCW
  have hm (n : ℕ) := measurable_cellSum (ν := ν) (κ := κ) (S₀ := S₀) hb hc0 hc1 hΦ hB n
  have hp (n : ℕ) : IsProbabilityMeasure (Λ.map (cellSum ν b c κ S₀ Φ n)) :=
    (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).2 inferInstance
  have hpos : (CD + CW).IsPositive :=
    (featureCovariance_positive ν _).add (ContinuousLinearMap.IsPositive.smul_of_nonneg
      (ContinuousLinearMap.isPositive_sum _ fun j _ =>
        (featureCovariance_positive (κ j) Φ).smul_of_nonneg (hν j).le) (by positivity))
  have hchar (u : H) : Tendsto (fun n => charFun ((Λ.map (cellSum ν b c κ S₀ Φ
      n)).toProbabilityMeasure : Measure H) u) atTop
        (𝓝 (Complex.exp (-(⟪(CD + CW) u, u⟫ / 2 : ℝ)))) := by
    have h1 := tendsto_charFun_add (measurable_withinSum hb hc0 hc1 hΦ hB) hD4
      ((ae_tendsto_visits_div ν).mono hW4)
      (fun n => (stronglyMeasurable_betweenSum b _ _ n).measurable) u
    rw [charFun_of_centred hD2, charFun_of_centred hW2, hD3, hW3, ← Complex.exp_add] at h1
    have h2 : (-(⟪CD u, u⟫ / 2 : ℝ) + -(⟪CW u, u⟫ / 2 : ℝ) : ℂ) =
        (-(⟪(CD + CW) u, u⟫ / 2 : ℝ) : ℂ) := by
      rw [add_apply, inner_add_left]
      push_cast
      ring
    rw [h2] at h1
    simp only [Measure.coe_toProbabilityMeasure]
    exact h1
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℝ H
  have hw : Countable w := countable_orthonormal e.orthonormal
  obtain ⟨K, K', hK⟩ := exists_cellSum_tail_bound (ν := ν) (κ := κ) (S₀ := S₀) hb hc hc1 hΦ hB
  have ht := tight_of_operator_tails e
    (μ := fun n => (Λ.map (cellSum ν b c κ S₀ Φ n)).toProbabilityMeasure) (fun n => by
      rw [Measure.coe_toProbabilityMeasure, memLp_map_measure_iff aestronglyMeasurable_id
        (hm n).aemeasurable]
      exact memLp_two_of_norm_le (hm n).stronglyMeasurable (norm_cellSum_le hb hc0 hc1 hB n) _)
    (R := tailBound K K' κ S₀ Φ) (fun T n => by
      rw [Measure.coe_toProbabilityMeasure, integral_map (hm n).aemeasurable (by fun_prop)]
      exact hK T n) (tendsto_tailBound e K K' hΦ hB)
  obtain ⟨N, h1, h2, h3, h4⟩ := exists_gaussian_limit_of_charFun hpos ht hchar
  refine ⟨N, h1, h2, h3, fun n => (hm n).aemeasurable, aemeasurable_id, ?_⟩
  have h5 : ((N : Measure H).map id).toProbabilityMeasure = N :=
    ProbabilityMeasure.toMeasure_injective (by
      rw [Measure.coe_toProbabilityMeasure, Measure.map_id])
  rw [h5]
  exact h4

end Limit

end CovarianceLoss.CellStreams
