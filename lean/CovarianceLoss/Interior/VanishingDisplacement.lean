import CovarianceLoss.Interior.DisplacementMoments










namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

universe u

section InMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {F G : Type*}
  [NormedAddCommGroup F] [NormedAddCommGroup G]

 
theorem tendstoInMeasure_of_norm_le_mul_add {X : ℕ → Ω → F} {Y : ℕ → Ω → G} {c : ℕ → ℝ} {D : ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hY : TendstoInMeasure μ Y atTop 0)
    (h : ∀ᶠ n in atTop, ∀ ω, ‖X n ω‖ ≤ D * ‖Y n ω‖ + c n) : TendstoInMeasure μ X atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hY ⊢
  simp only [Pi.zero_apply, sub_zero] at hY ⊢
  intro ε hε
  have hD : 0 < max D 1 := lt_max_of_lt_right one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hY (ε / 2 / max D 1) (by positivity)) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h, hc.eventually_lt_const (half_pos hε)] with n hn hcn
  refine measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [div_le_iff₀ hD, mul_comm]
  have h1 := mul_le_mul_of_nonneg_right (le_max_left D 1) (norm_nonneg (Y n ω))
  linarith [hn ω]

 
theorem tendstoInMeasure_comp {X : ℕ → Ω → F} (h : TendstoInMeasure μ X atTop 0) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) : TendstoInMeasure μ (fun n => X (N n)) atTop 0 :=
  fun ε hε => (h ε hε).comp hN

end InMeasure

section Floor

variable {τ : ℝ}

theorem tendsto_floor_mul (hτ : 1 ≤ τ) : Tendsto (fun n : ℕ => ⌊τ * n⌋₊) atTop atTop :=
  tendsto_atTop_mono (le_floor_mul hτ) tendsto_id

theorem floor_sub_le (hτ : 1 ≤ τ) (n : ℕ) : ((⌊τ * n⌋₊ - n : ℕ) : ℝ) ≤ τ * n :=
  (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (floor_mul_le hτ n)

theorem tendsto_inv_sqrt_mul (c : ℝ) :
    Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * c) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop)).mul_const c
  simpa using h

end Floor

section BeforeTail

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {B τ : ℝ}
  {P : Measure E} [IsProbabilityMeasure P]

omit [MeasurableSpace E] in
theorem norm_empiricalMean_le (hB0 : 0 ≤ B) (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ) (x : Fin n → E) :
    ‖empiricalMean Φ n x‖ ≤ B := by
  rw [empiricalMean, norm_smul, norm_inv, Real.norm_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hB0
  · rw [inv_mul_le_iff₀ (by exact_mod_cast hn)]
    refine (norm_sum_le _ _).trans ?_
    have h := sum_le_card_nsmul (univ : Finset (Fin n)) (fun i => ‖Φ (x i)‖) B fun i _ => hB _
    rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at h

 
theorem norm_initial_error_le (hB0 : 0 ≤ B) (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ) (ω : ℕ → E) :
    ‖∫ y, Φ y ∂(R.opinion 0 (samplePrefix 0 ω)) - empiricalMean Φ n (samplePrefix n ω)‖ ≤
      2 * B := by
  have h3 := norm_integral_le_of_norm_le_const (μ := R.opinion 0 (samplePrefix 0 ω))
    (ae_of_all _ hB)
  rw [probReal_univ, mul_one] at h3
  linarith [norm_sub_le (∫ y, Φ y ∂(R.opinion 0 (samplePrefix 0 ω)))
    (empiricalMean Φ n (samplePrefix n ω)), norm_empiricalMean_le hB0 hB n (samplePrefix n ω)]

 
theorem norm_displacementSum_le (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB0 : 0 ≤ B)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ} (hn : 0 < n) (ω : ℕ → E) :
    (√n)⁻¹ * ‖displacementSum R Φ n ω‖ ≤ (a + 1) * ‖√n •
      (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - empiricalMean Φ n (samplePrefix n ω))‖ +
        (√n)⁻¹ * (a * (2 * B)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  set D := ∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - empiricalMean Φ n (samplePrefix n ω)
  set I := ∫ y, Φ y ∂(R.opinion 0 (samplePrefix 0 ω)) - empiricalMean Φ n (samplePrefix n ω)
  have h2 : displacementSum R Φ n ω = (a + n) • D - a • I := by
    rw [R.telescoped_centering ha hΦ hB n ω, add_sub_cancel_left]
    rfl
  have hI : ‖I‖ ≤ 2 * B := norm_initial_error_le hB0 hB n ω
  have h4 : ‖displacementSum R Φ n ω‖ ≤ (a + n) * ‖D‖ + a * (2 * B) := by
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg ha]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hI ha)
  rw [norm_smul, Real.norm_of_nonneg hs.le]
  have h5 : (√(n : ℝ))⁻¹ * (a + n) ≤ (a + 1) * √n := by
    rw [inv_mul_le_iff₀ hs, mul_left_comm, Real.mul_self_sqrt (by positivity)]
    nlinarith
  calc (√(n : ℝ))⁻¹ * ‖displacementSum R Φ n ω‖
      ≤ (√(n : ℝ))⁻¹ * ((a + n) * ‖D‖ + a * (2 * B)) :=
        mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hs.le)
    _ = (√(n : ℝ))⁻¹ * (a + n) * ‖D‖ + (√(n : ℝ))⁻¹ * (a * (2 * B)) := by ring
    _ ≤ (a + 1) * √n * ‖D‖ + (√(n : ℝ))⁻¹ * (a * (2 * B)) :=
        add_le_add (mul_le_mul_of_nonneg_right h5 (norm_nonneg D)) le_rfl
    _ = _ := by ring

 
theorem norm_centering_le_displacementSum (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB0 : 0 ≤ B)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ} (hn : 0 < n) (ω : ℕ → E) :
    ‖√n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - empiricalMean Φ n (samplePrefix n ω))‖ ≤
      (√n)⁻¹ * ‖displacementSum R Φ n ω‖ + (√n)⁻¹ * (a * (2 * B)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  set D := ∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - empiricalMean Φ n (samplePrefix n ω)
  set I := ∫ y, Φ y ∂(R.opinion 0 (samplePrefix 0 ω)) - empiricalMean Φ n (samplePrefix n ω)
  have h2 : (a + n) • D = a • I + displacementSum R Φ n ω := R.telescoped_centering ha hΦ hB n ω
  have hI : ‖I‖ ≤ 2 * B := norm_initial_error_le hB0 hB n ω
  have h3 : (n : ℝ) * ‖D‖ ≤ ‖displacementSum R Φ n ω‖ + a * (2 * B) := by
    have h4 : (a + n) * ‖D‖ = ‖a • I + displacementSum R Φ n ω‖ := by
      rw [← h2, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h5 := norm_add_le (a • I) (displacementSum R Φ n ω)
    rw [norm_smul, Real.norm_of_nonneg ha] at h5
    linarith [mul_le_mul_of_nonneg_left hI ha, mul_nonneg ha (norm_nonneg D)]
  rw [norm_smul, Real.norm_of_nonneg hs.le, ← mul_add, le_inv_mul_iff₀ hs, ← mul_assoc,
    Real.mul_self_sqrt hn'.le]
  exact h3

omit [IsProbabilityMeasure P] in
 
theorem tendstoInMeasure_displacementSum (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB0 : 0 ≤ B)
    (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => (√n)⁻¹ • displacementSum R Φ n ω) atTop 0 := by
  refine tendstoInMeasure_of_norm_le_mul_add (D := a + 1) (tendsto_inv_sqrt_mul (a * (2 * B))) hc ?_
  filter_upwards [eventually_gt_atTop 0] with n hn ω
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact norm_displacementSum_le ha hΦ hB0 hB hn ω

omit [IsProbabilityMeasure P] in
 
theorem tendstoInMeasure_windowSum (hτ : 1 ≤ τ)
    (h : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => (√n)⁻¹ • displacementSum R Φ n ω) atTop 0) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => (√n)⁻¹ • (displacementSum R Φ ⌊τ * n⌋₊ ω - displacementSum R Φ n ω))
      atTop 0 := by
  have h1 : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => (√n)⁻¹ • displacementSum R Φ ⌊τ * n⌋₊ ω) atTop 0 := by
    refine tendstoInMeasure_of_norm_le_mul_add (D := √τ) (c := fun _ => 0) tendsto_const_nhds
      (tendstoInMeasure_comp h (tendsto_floor_mul hτ)) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn ω
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hN : (0 : ℝ) < (⌊τ * n⌋₊ : ℕ) := by exact_mod_cast hn.trans_le (le_floor_mul hτ n)
    rw [add_zero, norm_smul, norm_smul, norm_inv, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← div_eq_mul_inv, inv_le_comm₀ (Real.sqrt_pos.mpr hn')
      (div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hN)), inv_div,
      div_le_iff₀ (Real.sqrt_pos.mpr (by linarith)), ← Real.sqrt_mul hn'.le]
    exact Real.sqrt_le_sqrt ((floor_mul_le hτ n).trans_eq (mul_comm _ _))
  refine tendstoInMeasure_of_norm_le_add (c := fun _ => 0) tendsto_const_nhds h1 h
    (Eventually.of_forall fun n ω => ?_)
  rw [zero_add, smul_sub]
  exact norm_sub_le _ _

variable [StandardBorelSpace E] [Nonempty E]



def WindowContiguity (R : HarmonicRule E a) (P : Measure E) (τ : ℝ) : Prop :=
  ∀ A : ℕ → Set (ℕ → E), (∀ n : ℕ, MeasurableSet[prefixFiltration E ⌊τ * n⌋₊] (A n)) →
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) (A n)) atTop (𝓝 0) →
    Tendsto (fun n => hybridLaw R P n (A n)) atTop (𝓝 0)

variable [CompleteSpace H]



theorem tendsto_average_displacementSq (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB0 : 0 ≤ B)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hτ : 1 ≤ τ)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0) (hw : WindowContiguity R P τ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊,
      ∫ ω, displacementSq R Φ j (samplePrefix j ω) ∂(hybridLaw R P n)) atTop (𝓝 0) := by
  have hZ := tendstoInMeasure_windowSum hτ (tendstoInMeasure_displacementSum ha hΦ hB0 hB hc)
  set Z : ℕ → (ℕ → E) → H := fun n ω =>
    (√n)⁻¹ • (displacementSum R Φ ⌊τ * n⌋₊ ω - displacementSum R Φ n ω) with hZdef
  have hZm (n : ℕ) : StronglyMeasurable[prefixFiltration E ⌊τ * n⌋₊] (Z n) :=
    ((stronglyMeasurable_displacementSum R hΦ le_rfl).sub
      (stronglyMeasurable_displacementSum R hΦ (le_floor_mul hτ n))).const_smul _
  have hZm' (n : ℕ) : StronglyMeasurable (Z n) := (hZm n).mono ((prefixFiltration E).le _)
  have hK (n : ℕ) : n + (⌊τ * n⌋₊ - n) = ⌊τ * n⌋₊ := Nat.add_sub_of_le (le_floor_mul hτ n)
  have hM (n : ℕ) := boundedMartingale_displacementSum R (drawsFrom_hybridLaw R P n) hΦ hB
  have h2 (n : ℕ) : ∫ ω, ‖Z n ω‖ ^ 2 ∂(hybridLaw R P n) = (n : ℝ)⁻¹ *
      ∑ j ∈ Ico n ⌊τ * n⌋₊, ∫ ω, displacementSq R Φ j (samplePrefix j ω) ∂(hybridLaw R P n) :=
    (displacement_window_sq R (drawsFrom_hybridLaw R P n) hΦ hB hτ).symm
  have h4 (n : ℕ) : ∫ ω, ‖Z n ω‖ ^ 4 ∂(hybridLaw R P n) ≤ 48 * B ^ 4 * (τ - 1) ^ 2 :=
    displacement_window_fourth R (drawsFrom_hybridLaw R P n) hΦ hB hτ
  have h10 := tendsto_integral_sq_of_fourth (μ := fun n => hybridLaw R P n)
    (Z := fun n ω => ‖Z n ω‖) (fun n => (hZm' n).norm.aestronglyMeasurable) (fun n => ?_)
    (Eventually.of_forall h4) fun ε hε => ?_
  · simpa only [h2] using h10
  · have h11 := ((hM n).memLp (⌊τ * n⌋₊ - n) 4).const_smul (√(n : ℝ))⁻¹
    have h12 := h11.integrable_norm_pow (p := 4) (by norm_num)
    refine h12.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.smul_apply, hK, hZdef]
  · have h11 := hw (fun n => {ω | ε ≤ ‖Z n ω‖})
      (fun n => measurableSet_le measurable_const (hZm n).norm.measurable) (by
        rw [tendstoInMeasure_iff_norm] at hZ
        simpa only [Pi.zero_apply, sub_zero] using hZ ε hε)
    have h12 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h11
    simp only [abs_norm]
    exact h12



theorem tendsto_average_deficit (hΦ : StronglyMeasurable Φ) (hB0 : 0 ≤ B) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hτ : 1 ≤ τ) (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊,
      ∫ ω, displacementSq R Φ j (samplePrefix j ω) ∂(hybridLaw R P n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊,
      ∫ ω, deficit R Φ j (samplePrefix j ω) ∂(hybridLaw R P n)) atTop (𝓝 0) := by
  have hi1 (n j : ℕ) : Integrable (fun ω => displacementSq R Φ j (samplePrefix j ω))
      (hybridLaw R P n) :=
    Integrable.of_bound ((stronglyMeasurable_displacementSq R hΦ j).comp_measurable
      (measurable_samplePrefix j)).aestronglyMeasurable ((2 * B) ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (displacementSq_nonneg R j _)]
        exact displacementSq_le R hB j _)
  have hi2 (n j : ℕ) : Integrable (fun ω => deficit R Φ j (samplePrefix j ω)) (hybridLaw R P n) :=
    Integrable.of_bound ((stronglyMeasurable_deficit R hΦ j).comp_measurable
      (measurable_samplePrefix j)).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (deficit_nonneg R hΦ hB j _)]
        exact deficit_le R hΦ hB j _)
  have h0 (n : ℕ) : 0 ≤ (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊,
      ∫ ω, deficit R Φ j (samplePrefix j ω) ∂(hybridLaw R P n) :=
    mul_nonneg (by positivity) (sum_nonneg fun j _ => integral_nonneg fun ω =>
      deficit_nonneg R hΦ hB j _)
  refine tendsto_order.mpr ⟨fun u hu => Eventually.of_forall fun n => hu.trans_le (h0 n),
    fun u hu => ?_⟩
  set η := u / (2 * τ) with hη
  have hη0 : 0 < η := by positivity
  have h1 := h.const_mul (B ^ 2 / η)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const (half_pos hu)] with n hn
  have h2 : ∑ j ∈ Ico n ⌊τ * n⌋₊, ∫ ω, deficit R Φ j (samplePrefix j ω) ∂(hybridLaw R P n) ≤
      ∑ j ∈ Ico n ⌊τ * n⌋₊, (η + B ^ 2 / η *
        ∫ ω, displacementSq R Φ j (samplePrefix j ω) ∂(hybridLaw R P n)) := by
    refine sum_le_sum fun j _ => ?_
    have h3 := integral_mono (hi2 n j) ((integrable_const η).add ((hi1 n j).const_mul (B ^ 2 / η)))
      fun ω => deficit_le_add R hΦ hB0 hB hη0 j (samplePrefix j ω)
    simp only [Pi.add_apply] at h3
    rwa [integral_add (integrable_const _) ((hi1 n j).const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul] at h3
  rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_sum] at h2
  have h4 : (n : ℝ)⁻¹ * (((⌊τ * n⌋₊ - n : ℕ) : ℝ) * η) ≤ u / 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simpa using (half_pos hu).le
    · have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
      rw [inv_mul_le_iff₀ hpos']
      calc ((⌊τ * n⌋₊ - n : ℕ) : ℝ) * η ≤ τ * n * η :=
            mul_le_mul_of_nonneg_right (floor_sub_le hτ n) hη0.le
        _ = n * (u / 2) := by rw [hη]; field_simp
  have h5 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)
  rw [mul_add] at h5
  have h6 : (n : ℝ)⁻¹ * (B ^ 2 / η * ∑ j ∈ Ico n ⌊τ * n⌋₊,
      ∫ ω, displacementSq R Φ j (samplePrefix j ω) ∂(hybridLaw R P n)) =
      B ^ 2 / η * ((n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊,
        ∫ ω, displacementSq R Φ j (samplePrefix j ω) ∂(hybridLaw R P n)) := by ring
  rw [h6] at h5
  linarith

 
noncomputable def meanDeficit (R : HarmonicRule E a) (Φ : E → H) (n j : ℕ) (x : Fin n → E) : ℝ :=
  ∫ y, deficit R Φ j (samplePrefix j (joinedPath x y)) ∂(continuation (R.future n) x)

omit [StandardBorelSpace E] [Nonempty E] [CompleteSpace H] in
theorem featureLoss_eq (Φ : E → H) (n : ℕ) (x : Fin n → E) :
    R.featureLoss Φ n x = n * ∑' k : ℕ, meanDeficit R Φ n (n + k) x /
      ((a + n + k + 1) * (a + n + k + 2)) := by
  rw [HarmonicRule.featureLoss, pathLoss]
  simp only [stepDeficit_withStart, meanDeficit]

omit [StandardBorelSpace E] [Nonempty E] in
theorem meanDeficit_nonneg (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (n j : ℕ)
    (x : Fin n → E) : 0 ≤ meanDeficit R Φ n j x :=
  integral_nonneg fun _ => deficit_nonneg R hΦ hB j _

omit [StandardBorelSpace E] [Nonempty E] in
theorem meanDeficit_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (n j : ℕ)
    (x : Fin n → E) : meanDeficit R Φ n j x ≤ B ^ 2 := by
  have h := norm_integral_le_of_norm_le_const (μ := continuation (R.future n) x)
    (f := fun y => deficit R Φ j (samplePrefix j (joinedPath x y))) (C := B ^ 2)
    (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (deficit_nonneg R hΦ hB j _)]
      exact deficit_le R hΦ hB j _)
  rw [probReal_univ, mul_one] at h
  exact (Real.le_norm_self _).trans h

 
theorem integral_meanDeficit (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (n j : ℕ) :
    ∫ ω, deficit R Φ j (samplePrefix j ω) ∂(hybridLaw R P n) =
      ∫ ω, meanDeficit R Φ n j (samplePrefix n ω) ∂(Measure.infinitePi fun _ : ℕ => P) :=
  integral_hybridLaw R P n (g := fun ω => deficit R Φ j (samplePrefix j ω))
    ((stronglyMeasurable_deficit R hΦ j).comp_measurable (measurable_samplePrefix j))
    (C := B ^ 2) fun ω => by
      rw [Real.norm_of_nonneg (deficit_nonneg R hΦ hB j _)]
      exact deficit_le R hΦ hB j _

omit [CompleteSpace H] in
theorem stronglyMeasurable_meanDeficit (hΦ : StronglyMeasurable Φ) (n j : ℕ) :
    StronglyMeasurable (meanDeficit R Φ n j) := by
  have h1 : StronglyMeasurable fun p : (Fin n → E) × (ℕ → E) =>
      deficit R Φ j (samplePrefix j (joinedPath p.1 p.2)) :=
    (stronglyMeasurable_deficit R hΦ j).comp_measurable
      ((measurable_samplePrefix j).comp (measurable_joinedPath n))
  have h2 := h1.integral_kernel_prod_right' (κ := continuationKernel (R.future n))
  simp only [continuationKernel_apply] at h2
  exact h2

end BeforeTail

section WindowTail

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : E → H} {B τ : ℝ}

theorem featureLoss_le_window_tail (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hτ : 1 ≤ τ) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    R.featureLoss Φ n x ≤ (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊, meanDeficit R Φ n j x +
      B ^ 2 * n / (a + ⌊τ * n⌋₊ + 1) := by
  rw [featureLoss_eq, sum_Ico_eq_sum_range, mul_div_assoc]
  have eq : (n : ℝ) + (⌊τ * n⌋₊ - n : ℕ) = (⌊τ * n⌋₊ : ℕ) := by
    exact_mod_cast Nat.add_sub_of_le (le_floor_mul hτ n)
  have h := loss_series_le (c := fun k => meanDeficit R Φ n (n + k) x) (s := a + n)
    (fun k => meanDeficit_nonneg hΦ hB _ _ _) (fun k => meanDeficit_le hΦ hB _ _ _)
    hn (by linarith) (⌊τ * n⌋₊ - n)
  rwa [add_assoc a, eq] at h

end WindowTail

section AfterTail

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {B τ : ℝ}
  {P : Measure E} [IsProbabilityMeasure P]

variable [StandardBorelSpace E] [Nonempty E]

variable [CompleteSpace H]

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem featureLoss_le_window (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hτ : 1 ≤ τ) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    R.featureLoss Φ n x ≤
      (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊, meanDeficit R Φ n j x + B ^ 2 / τ := by
  have hτ0 : 0 < τ := zero_lt_one.trans_le hτ
  refine (featureLoss_le_window_tail R ha hΦ hB hτ hn x).trans (add_le_add le_rfl ?_)
  rw [div_le_div_iff₀ (by positivity) hτ0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
  rw [mul_comm (n : ℝ) τ]
  linarith [Nat.lt_floor_add_one (τ * n)]

omit [StandardBorelSpace E] [Nonempty E] in
theorem featureLoss_nonneg (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ)
    (x : Fin n → E) : 0 ≤ R.featureLoss Φ n x := by
  rw [featureLoss_eq]
  exact mul_nonneg (Nat.cast_nonneg n) (tsum_nonneg fun k =>
    div_nonneg (meanDeficit_nonneg hΦ hB _ _ _) (by positivity))

omit [StandardBorelSpace E] [Nonempty E] in
theorem featureLoss_le (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ)
    (x : Fin n → E) : R.featureLoss Φ n x ≤ B ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [featureLoss_eq]
    simpa using sq_nonneg B
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [featureLoss_eq]
    refine (loss_series_le (c := fun k => meanDeficit R Φ n (n + k) x) (s := a + n)
      (fun k => meanDeficit_nonneg hΦ hB _ _ _) (fun k => meanDeficit_le hΦ hB _ _ _) hn
      (by linarith) 0).trans ?_
    rw [range_zero, sum_empty, mul_zero, zero_add, Nat.cast_zero, add_zero]
    refine mul_le_of_le_one_right (sq_nonneg B) ?_
    rw [div_le_one (by positivity)]
    linarith

theorem stronglyMeasurable_featureLoss (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ) : StronglyMeasurable (R.featureLoss Φ n) := by
  have h1 (K : ℕ) : StronglyMeasurable fun x : Fin n → E => (n : ℝ) * ∑ k ∈ range K,
      meanDeficit R Φ n (n + k) x / ((a + n + k + 1) * (a + n + k + 2)) :=
    (Finset.stronglyMeasurable_fun_sum _ fun k _ => by
      have h2 := (stronglyMeasurable_meanDeficit (R := R) hΦ n (n + k)).mul_const
        ((a + n + k + 1) * (a + n + k + 2))⁻¹
      simpa only [div_eq_mul_inv] using h2).const_mul _
  refine stronglyMeasurable_of_tendsto atTop h1 (tendsto_pi_nhds.mpr fun x => ?_)
  rw [featureLoss_eq]
  exact ((summable_harmonic_loss (c := fun k => meanDeficit R Φ n (n + k) x) (C := B ^ 2)
    (by positivity) (fun k => meanDeficit_nonneg hΦ hB _ _ _)
    fun k => meanDeficit_le hΦ hB _ _ _).hasSum.tendsto_sum_nat).const_mul _




theorem tendsto_featureLoss (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (h : ∀ τ : ℝ, 1 < τ → Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊,
      ∫ ω, meanDeficit R Φ n j (samplePrefix n ω) ∂(Measure.infinitePi fun _ : ℕ => P))
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, R.featureLoss Φ n (samplePrefix n ω)
        ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) ∧
      ConvergesInProbability P (R.featureLoss Φ) 0 := by
  have hm (n : ℕ) : StronglyMeasurable fun ω : ℕ → E => R.featureLoss Φ n (samplePrefix n ω) :=
    (stronglyMeasurable_featureLoss ha hΦ hB n).comp_measurable (measurable_samplePrefix n)
  have hi (n j : ℕ) : Integrable (fun ω => meanDeficit R Φ n j (samplePrefix n ω))
      (Measure.infinitePi fun _ : ℕ => P) :=
    Integrable.of_bound ((stronglyMeasurable_meanDeficit hΦ n j).comp_measurable
      (measurable_samplePrefix n)).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (meanDeficit_nonneg hΦ hB _ _ _)]
        exact meanDeficit_le hΦ hB _ _ _)
  have h1 : Tendsto (fun n => ∫ ω, R.featureLoss Φ n (samplePrefix n ω)
      ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun u hu => Eventually.of_forall fun n =>
      hu.trans_le (integral_nonneg fun ω => featureLoss_nonneg ha hΦ hB _ _), fun u hu => ?_⟩
    set τ := 2 + 2 * B ^ 2 / u with hτdef
    have hτ : 1 < τ := by
      have h2 : 0 ≤ 2 * B ^ 2 / u := by positivity
      linarith
    have hτ0 : 0 < τ := by linarith
    have hBτ : B ^ 2 / τ ≤ u / 2 := by
      rw [div_le_iff₀ hτ0, hτdef]
      field_simp
      nlinarith
    filter_upwards [(h τ hτ).eventually_lt_const (half_pos hu), eventually_gt_atTop 0]
      with n h2 hn
    have h3 := integral_mono (μ := Measure.infinitePi fun _ : ℕ => P)
      (Integrable.of_bound (hm n).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (featureLoss_nonneg ha hΦ hB _ _)]
        exact featureLoss_le ha hΦ hB _ _))
      (((integrable_finsetSum _ fun j _ => hi n j).const_mul _).add (integrable_const (B ^ 2 / τ)))
      fun ω => featureLoss_le_window ha hΦ hB hτ.le hn (samplePrefix n ω)
    simp only [Pi.add_apply] at h3
    rw [integral_add ((integrable_finsetSum _ fun j _ => hi n j).const_mul _) (integrable_const _),
      integral_const_mul, integral_finsetSum _ fun j _ => hi n j, integral_const, probReal_univ,
      one_smul] at h3
    linarith
  refine ⟨h1, ?_⟩
  rw [convergesInProbability_iff]
  exact (tendstoInMeasure_zero_iff_integral (fun n => (hm n).aestronglyMeasurable)
    (fun n ω => featureLoss_nonneg ha hΦ hB _ _) fun n ω => featureLoss_le ha hΦ hB _ _).mpr h1







theorem centering_vanishing_displacement (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB0 : 0 ≤ B)
    (hB : ∀ y, ‖Φ y‖ ≤ B) :
    (∀ (i : ℕ) (x : Fin i → E), deficit R Φ i x ≤ 2 * B * √(displacementSq R Φ i x)) ∧
    (∀ τ : ℝ, 1 < τ → TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
          empiricalMean Φ n (samplePrefix n ω))) atTop 0 → WindowContiguity R P τ →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊,
        ∫ ω, displacementSq R Φ j (samplePrefix j ω) ∂(hybridLaw R P n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊,
        ∫ ω, meanDeficit R Φ n j (samplePrefix n ω) ∂(Measure.infinitePi fun _ : ℕ => P))
          atTop (𝓝 0)) ∧
    ((∀ τ : ℝ, 1 < τ → Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊,
        ∫ ω, meanDeficit R Φ n j (samplePrefix n ω) ∂(Measure.infinitePi fun _ : ℕ => P))
          atTop (𝓝 0)) → ConvergesInProbability P (R.featureLoss Φ) 0) := by
  refine ⟨deficit_le_sqrt R hΦ hB0 hB, fun τ hτ hc hw => ?_,
    fun h => (tendsto_featureLoss ha hΦ hB h).2⟩
  have h1 := tendsto_average_displacementSq ha hΦ hB0 hB hτ.le hc hw
  have h2 := tendsto_average_deficit hΦ hB0 hB hτ.le h1
  simp only [integral_meanDeficit hΦ hB] at h2
  exact ⟨h1, h2⟩

 
theorem tendsto_featureLoss_of_centering (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB0 : 0 ≤ B)
    (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0)
    (hw : ∀ τ : ℝ, 1 < τ → WindowContiguity R P τ) :
    ConvergesInProbability P (R.featureLoss Φ) 0 := by
  refine (tendsto_featureLoss ha hΦ hB fun τ hτ => ?_).2
  simp only [← integral_meanDeficit hΦ hB]
  exact tendsto_average_deficit hΦ hB0 hB hτ.le
    (tendsto_average_displacementSq ha hΦ hB0 hB hτ.le hc (hw τ hτ))

end AfterTail

end CovarianceLoss.Interior
