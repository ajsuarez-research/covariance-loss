import CovarianceLoss.Intervention.SingleRefresh































namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval
open scoped ENNReal

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ}

section Laws

variable {R : HarmonicRule E a} {n : ℕ} {x : Fin n → E}

theorem measurable_snoc_right (x : Fin n → E) :
    Measurable fun z : E => Fin.snoc (α := fun _ => E) x z := by
  have h : (fun z : E => Fin.snoc (α := fun _ => E) x z) =
      fun z => Fin.append x fun _ : Fin 1 => z := by
    funext z
    exact (Fin.append_right_eq_snoc x fun _ => z).symm
  rw [h]
  exact (measurable_fin_append n 1).comp
    (measurable_const.prodMk (measurable_pi_iff.2 fun _ => measurable_id))

 
theorem opinion_of_keep (hk : ∀ y, R.smoothing n (x, y) = Measure.dirac y) (y : E) :
    R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      ENNReal.ofReal (1 - (a + n + 1)⁻¹) • R.opinion n x +
        ENNReal.ofReal (a + n + 1)⁻¹ • Measure.dirac y := by
  rw [R.update, hk]

 
theorem opinion_of_keep_refresh (ha : 0 ≤ a)
    (hr : ∀ y y', R.smoothing (n + 1) (Fin.snoc (α := fun _ => E) x y, y') =
      R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y)) (y y' : E) :
    R.opinion (n + 2) (Fin.snoc (α := fun _ => E) (Fin.snoc (α := fun _ => E) x y) y') =
      R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) :=
  opinion_of_refresh ha (hr y) y'

 
theorem opinion_of_keep_real (ha : 0 ≤ a) (hk : ∀ y, R.smoothing n (x, y) = Measure.dirac y)
    (y : E) {A : Set E} (hA : MeasurableSet A) :
    (R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y)).real A =
      (1 - (a + n + 1)⁻¹) * (R.opinion n x).real A + (a + n + 1)⁻¹ * A.indicator 1 y := by
  obtain ⟨hu0, hu1⟩ := Policy.gain_mem ha n
  have hd : (Measure.dirac y).real A = A.indicator 1 y := by
    rw [measureReal_def, Measure.dirac_apply' _ hA]
    by_cases hy : y ∈ A <;> simp [hy]
  rw [opinion_of_keep hk, measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hu1), ENNReal.toReal_ofReal hu0,
    ← measureReal_def, ← measureReal_def, hd]

theorem opinion_of_keep_apply (ha : 0 ≤ a) (hk : ∀ y, R.smoothing n (x, y) = Measure.dirac y)
    (y : E) {A : Set E} (hA : MeasurableSet A) :
    R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y) A = ENNReal.ofReal
      ((1 - (a + n + 1)⁻¹) * (R.opinion n x).real A + (a + n + 1)⁻¹ * A.indicator 1 y) := by
  rw [← opinion_of_keep_real ha hk y hA, ofReal_measureReal (measure_ne_top _ _)]

 
theorem lintegral_first_two_draws (R : HarmonicRule E a) (x : Fin n → E) {g : E × E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ y, g (y 0, y 1) ∂(continuation (R.future n) x) =
      ∫⁻ z, ∫⁻ w, g (z, w) ∂(R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x z))
        ∂(R.opinion n x) := by
  have h0 : (continuation (R.future n) x).map (fun y => y 0) = R.opinion n x := by
    rw [continuation, initial_marginal, R.future_zero]
  have h1 := lintegral_continuation_draw R n 1 x (g := fun q => g (q.1 0, q.2))
    (hg.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))
  simp only [append_samplePrefix_one] at h1
  have h2 : Measurable fun z =>
      ∫⁻ w, g (z, w) ∂(R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x z)) :=
    hg.lintegral_kernel_prod_right' (κ := (R.opinion (n + 1)).comap _ (measurable_snoc_right x))
  refine h1.trans ?_
  rw [← h0, lintegral_map h2 (measurable_pi_apply 0)]
  rfl



theorem lintegral_second_third_draw (ha : 0 ≤ a)
    (hr : ∀ y y', R.smoothing (n + 1) (Fin.snoc (α := fun _ => E) x y, y') =
      R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y))
    {g : E × E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g (y 1, y 2) ∂(continuation (R.future n) x) =
      ∫⁻ z, ∫⁻ w, ∫⁻ w', g (w, w') ∂(R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x z))
        ∂(R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x z)) ∂(R.opinion n x) := by
  have h1 := lintegral_continuation_draw R n 2 x (g := fun q => g (q.1 1, q.2))
    (hg.comp (((measurable_pi_apply 1).comp measurable_fst).prodMk measurable_snd))
  simp only [append_samplePrefix_two, opinion_of_keep_refresh ha hr] at h1
  have h2 : Measurable fun p : E × E =>
      ∫⁻ w', g (p.2, w') ∂(R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x p.1)) :=
    (hg.comp ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd)).lintegral_kernel_prod_right'
        (κ := (R.opinion (n + 1)).comap _ ((measurable_snoc_right x).comp measurable_fst))
  exact h1.trans (lintegral_first_two_draws R x h2)

omit [MeasurableSpace E] in
theorem indicator_prod_apply {A : Set E} (z w : E) :
    (A ×ˢ A).indicator (1 : E × E → ℝ≥0∞) (z, w) = A.indicator 1 z * A.indicator 1 w := by
  by_cases hz : z ∈ A <;> by_cases hw : w ∈ A <;> simp [hz, hw]

theorem lintegral_indicator_prod (ν : Measure E) {A : Set E} (hA : MeasurableSet A) (z : E) :
    ∫⁻ w, (A ×ˢ A).indicator (1 : E × E → ℝ≥0∞) (z, w) ∂ν = A.indicator (fun _ => ν A) z := by
  simp only [indicator_prod_apply]
  rw [lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA]
  by_cases hz : z ∈ A <;> simp [hz]



theorem measureReal_first_two_draws (ha : 0 ≤ a)
    (hk : ∀ y, R.smoothing n (x, y) = Measure.dirac y) {A : Set E} (hA : MeasurableSet A) :
    (continuation (R.future n) x).real {y | y 0 ∈ A ∧ y 1 ∈ A} =
      (R.opinion n x).real A *
        ((1 - (a + n + 1)⁻¹) * (R.opinion n x).real A + (a + n + 1)⁻¹) := by
  obtain ⟨hu0, hu1⟩ := Policy.gain_mem ha n
  have hp0 : 0 ≤ (R.opinion n x).real A := measureReal_nonneg
  have hm : Measurable fun y : ℕ → E => (y 0, y 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hS : MeasurableSet (A ×ˢ A) := hA.prod hA
  have h1 : continuation (R.future n) x {y | y 0 ∈ A ∧ y 1 ∈ A} =
      ∫⁻ y, (A ×ˢ A).indicator 1 (y 0, y 1) ∂(continuation (R.future n) x) := by
    change continuation (R.future n) x ((fun y : ℕ → E => (y 0, y 1)) ⁻¹' (A ×ˢ A)) = _
    rw [← Measure.map_apply hm hS, ← lintegral_indicator_one hS,
      lintegral_map (measurable_one.indicator hS) hm]
  have h2 : (fun z => A.indicator
      (fun _ => R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x z) A) z) =
      A.indicator fun _ => ENNReal.ofReal
        ((1 - (a + n + 1)⁻¹) * (R.opinion n x).real A + (a + n + 1)⁻¹) := by
    funext z
    by_cases hz : z ∈ A
    · simp [hz, opinion_of_keep_apply ha hk z hA]
    · simp [hz]
  rw [measureReal_def, h1, lintegral_first_two_draws R x (measurable_one.indicator hS)]
  simp only [lintegral_indicator_prod _ hA]
  rw [h2, lintegral_indicator_const hA, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (sub_nonneg.2 hu1) hp0) hu0), ← measureReal_def]
  ring



theorem measureReal_second_third_draw (ha : 0 ≤ a)
    (hk : ∀ y, R.smoothing n (x, y) = Measure.dirac y)
    (hr : ∀ y y', R.smoothing (n + 1) (Fin.snoc (α := fun _ => E) x y, y') =
      R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y))
    {A : Set E} (hA : MeasurableSet A) :
    (continuation (R.future n) x).real {y | y 1 ∈ A ∧ y 2 ∈ A} =
      (R.opinion n x).real A *
          ((1 - (a + n + 1)⁻¹) * (R.opinion n x).real A + (a + n + 1)⁻¹) ^ 2 +
        (1 - (R.opinion n x).real A) * ((1 - (a + n + 1)⁻¹) * (R.opinion n x).real A) ^ 2 := by
  obtain ⟨hu0, hu1⟩ := Policy.gain_mem ha n
  have hp0 : 0 ≤ (R.opinion n x).real A := measureReal_nonneg
  have hm : Measurable fun y : ℕ → E => (y 1, y 2) :=
    (measurable_pi_apply 1).prodMk (measurable_pi_apply 2)
  have hS : MeasurableSet (A ×ˢ A) := hA.prod hA
  have h1 : continuation (R.future n) x {y | y 1 ∈ A ∧ y 2 ∈ A} =
      ∫⁻ y, (A ×ˢ A).indicator 1 (y 1, y 2) ∂(continuation (R.future n) x) := by
    change continuation (R.future n) x ((fun y : ℕ → E => (y 1, y 2)) ⁻¹' (A ×ˢ A)) = _
    rw [← Measure.map_apply hm hS, ← lintegral_indicator_one hS,
      lintegral_map (measurable_one.indicator hS) hm]
  have h2 : (fun z => R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x z) A *
      R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x z) A) = fun z =>
        A.indicator (fun _ => ENNReal.ofReal
          (((1 - (a + n + 1)⁻¹) * (R.opinion n x).real A + (a + n + 1)⁻¹) ^ 2)) z +
        Aᶜ.indicator (fun _ => ENNReal.ofReal
          (((1 - (a + n + 1)⁻¹) * (R.opinion n x).real A) ^ 2)) z := by
    funext z
    have h3 := mul_nonneg (sub_nonneg.2 hu1) hp0
    rw [opinion_of_keep_apply ha hk z hA]
    by_cases hz : z ∈ A
    · simp only [Set.indicator_of_mem hz, Pi.one_apply, mul_one, Set.mem_compl_iff, hz,
        not_true_eq_false, not_false_eq_true, Set.indicator_of_notMem, add_zero]
      rw [← ENNReal.ofReal_mul (add_nonneg h3 hu0), pow_two]
    · simp only [Set.indicator_of_notMem hz, mul_zero, add_zero, Set.mem_compl_iff, hz,
        not_false_eq_true, Set.indicator_of_mem, zero_add]
      rw [← ENNReal.ofReal_mul h3, pow_two]
  rw [measureReal_def, h1, lintegral_second_third_draw ha hr (measurable_one.indicator hS)]
  simp only [lintegral_indicator_prod _ hA, lintegral_indicator_const hA]
  rw [h2, lintegral_add_left (measurable_const.indicator hA), lintegral_indicator_const hA,
    lintegral_indicator_const hA.compl, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _), ← measureReal_def, ← measureReal_def,
    measureReal_compl hA, probReal_univ]
  ring




theorem keep_refresh_not_exchangeable (ha : 0 ≤ a) (hn : 0 < a + n)
    (hk : ∀ y, R.smoothing n (x, y) = Measure.dirac y)
    (hr : ∀ y y', R.smoothing (n + 1) (Fin.snoc (α := fun _ => E) x y, y') =
      R.opinion (n + 1) (Fin.snoc (α := fun _ => E) x y))
    {A : Set E} (hA : MeasurableSet A) (h0 : 0 < (R.opinion n x).real A)
    (h1 : (R.opinion n x).real A < 1) :
    ∃ σ : Equiv.Perm ℕ, (∀ i, 3 ≤ i → σ i = i) ∧
      (continuation (R.future n) x).map (fun y i => y (σ i)) ≠ continuation (R.future n) x := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm ℕ, σ = Equiv.swap 0 1 * Equiv.swap 1 2 := ⟨_, rfl⟩
  have hσ0 : σ 0 = 1 := by
    rw [hσ]
    decide
  have hσ1 : σ 1 = 2 := by
    rw [hσ]
    decide
  refine ⟨σ, fun i hi => ?_, fun h => ?_⟩
  · rw [hσ, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (a := 1) (b := 2) (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (a := 0) (b := 1) (by omega) (by omega)]
  · have hm : Measurable fun (y : ℕ → E) (i : ℕ) => y (σ i) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    have hS : MeasurableSet {y : ℕ → E | y 0 ∈ A ∧ y 1 ∈ A} :=
      (measurable_pi_apply 0 hA).inter (measurable_pi_apply 1 hA)
    have h3 : (fun (y : ℕ → E) (i : ℕ) => y (σ i)) ⁻¹' {y | y 0 ∈ A ∧ y 1 ∈ A} =
        {y | y 1 ∈ A ∧ y 2 ∈ A} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hσ0, hσ1]
    have h2 : (continuation (R.future n) x).real {y | y 1 ∈ A ∧ y 2 ∈ A} =
        (continuation (R.future n) x).real {y | y 0 ∈ A ∧ y 1 ∈ A} := by
      conv_rhs => rw [← h]
      rw [measureReal_def, measureReal_def, Measure.map_apply hm hS, h3]
    rw [measureReal_second_third_draw ha hk hr hA, measureReal_first_two_draws ha hk hA] at h2
    have hu0 : 0 < (a + n + 1)⁻¹ := by positivity
    have hu1 : (a + n + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have h4 : 0 < (R.opinion n x).real A * (1 - (R.opinion n x).real A) * (a + n + 1)⁻¹ *
        (1 - (a + n + 1)⁻¹) :=
      mul_pos (mul_pos (mul_pos h0 (sub_pos.2 h1)) hu0) (sub_pos.2 hu1)
    nlinarith [h4, h2]

end Laws

section Example

variable (Q₀ : Measure E) [IsProbabilityMeasure Q₀]

 
noncomputable def keepOnce (ha : 0 ≤ a) : HarmonicRule E a :=
  (Policy.mix (Weights.const (fun i => if i = 0 then 0 else 1)
    (fun i => by split_ifs <;> norm_num) (fun i => by split_ifs <;> norm_num))
      Policy.refresh).rule Q₀ ha

theorem keepOnce_opinion_zero (ha : 0 ≤ a) (x : Fin 0 → E) :
    (keepOnce Q₀ ha).opinion 0 x = Q₀ :=
  rfl

theorem keepOnce_smoothing_zero (ha : 0 ≤ a) (x : Fin 0 → E) (y : E) :
    (keepOnce Q₀ ha).smoothing 0 (x, y) = Measure.dirac y := by
  refine (Policy.mixKernel_apply _ _ 0 _ x y).trans ?_
  simp only [Weights.const, ↓reduceIte, sub_zero, ENNReal.ofReal_zero, zero_smul, add_zero,
    ENNReal.ofReal_one, one_smul]

theorem keepOnce_smoothing_succ (ha : 0 ≤ a) (m : ℕ) (x : Fin (m + 1) → E) (y : E) :
    (keepOnce Q₀ ha).smoothing (m + 1) (x, y) = (keepOnce Q₀ ha).opinion (m + 1) x := by
  refine (Policy.mixKernel_apply _ _ (m + 1) _ x y).trans ?_
  simp only [Weights.const, Nat.add_one_ne_zero, ↓reduceIte, sub_self, ENNReal.ofReal_zero,
    zero_smul, zero_add, ENNReal.ofReal_one, one_smul]
  rfl



theorem keepOnce_opinion_succ (ha : 0 ≤ a) (k : ℕ) (x : Fin (k + 1) → E) :
    (keepOnce Q₀ ha).opinion (k + 1) x = (keepOnce Q₀ ha).opinion 1 fun _ => x 0 := by
  induction k with
  | zero =>
    congr 1
    funext i
    exact congrArg x (Fin.fin_one_eq_zero i)
  | succ k ih =>
    have h := opinion_of_refresh (R := keepOnce Q₀ ha) (x := Fin.init (α := fun _ => E) x) ha
      (fun y => keepOnce_smoothing_succ Q₀ ha k (Fin.init (α := fun _ => E) x) y)
      (x (Fin.last (k + 1)))
    rw [Fin.snoc_init_self] at h
    rw [h, ih (Fin.init (α := fun _ => E) x)]
    rfl





theorem kallenberg_example {A : Set E} (hA : MeasurableSet A) (hQ : Q₀.real A = 1 / 4)
    (x : Fin 0 → E) :
    (∀ y, ((keepOnce Q₀ (a := 2) zero_le_two).opinion 1 (Fin.snoc (α := fun _ => E) x y)).real A =
        1 / 6 + A.indicator (fun _ => 1 / 3) y) ∧
      (∀ (k : ℕ) (z : Fin (k + 1) → E), (keepOnce Q₀ (a := 2) zero_le_two).opinion (k + 1) z =
        (keepOnce Q₀ (a := 2) zero_le_two).opinion 1 fun _ => z 0) ∧
      (continuation ((keepOnce Q₀ (a := 2) zero_le_two).future 0) x).real
        {y | y 0 ∈ A ∧ y 1 ∈ A} = 1 / 8 ∧
      (continuation ((keepOnce Q₀ (a := 2) zero_le_two).future 0) x).real
        {y | y 1 ∈ A ∧ y 2 ∈ A} = 1 / 12 := by
  have hk := keepOnce_smoothing_zero Q₀ (a := 2) zero_le_two x
  have hr : ∀ y y', (keepOnce Q₀ (a := 2) zero_le_two).smoothing (0 + 1)
      (Fin.snoc (α := fun _ => E) x y, y') =
      (keepOnce Q₀ (a := 2) zero_le_two).opinion (0 + 1) (Fin.snoc (α := fun _ => E) x y) :=
    fun y y' => keepOnce_smoothing_succ Q₀ zero_le_two 0 _ y'
  have hp : ((keepOnce Q₀ (a := 2) zero_le_two).opinion 0 x).real A = 1 / 4 := hQ
  refine ⟨fun y => ?_, keepOnce_opinion_succ Q₀ zero_le_two, ?_, ?_⟩
  · have h := opinion_of_keep_real zero_le_two hk y hA
    rw [hp] at h
    refine h.trans ?_
    by_cases hy : y ∈ A <;> simp [hy] <;> norm_num
  · rw [measureReal_first_two_draws zero_le_two hk hA, hp]
    norm_num
  · rw [measureReal_second_third_draw zero_le_two hk hr hA, hp]
    norm_num

 
theorem keepOnce_not_exchangeable (ha : 0 < a) (x : Fin 0 → E) {A : Set E} (hA : MeasurableSet A)
    (h0 : 0 < Q₀.real A) (h1 : Q₀.real A < 1) :
    ∃ σ : Equiv.Perm ℕ, (∀ i, 3 ≤ i → σ i = i) ∧
      (continuation ((keepOnce Q₀ ha.le).future 0) x).map (fun y i => y (σ i)) ≠
        continuation ((keepOnce Q₀ ha.le).future 0) x :=
  keep_refresh_not_exchangeable ha.le (by simpa using ha) (keepOnce_smoothing_zero Q₀ ha.le x)
    (fun y y' => keepOnce_smoothing_succ Q₀ ha.le 0 _ y') hA h0 h1

end Example

end CovarianceLoss.Intervention
