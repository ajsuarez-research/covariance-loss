import CovarianceLoss.Interior.Cesaro
import CovarianceLoss.Interior.Contiguity
import CovarianceLoss.Interior.VanishingDisplacement












namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

universe u

section InMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

 
theorem tendstoInMeasure_of_forall_le {X : ℕ → Ω → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (Y : ℕ → Ω → ℝ) (D : ℝ), TendstoInMeasure μ Y atTop 0 ∧
      ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ D * |Y n ω| + ε) : TendstoInMeasure μ X atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  obtain ⟨Y, D, hY, hn⟩ := h (ε / 2) (half_pos hε)
  rw [tendstoInMeasure_iff_norm] at hY
  have hD : 0 < max D 1 := lt_max_of_lt_right one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hY (ε / 2 / max D 1) (by positivity)) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hn] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq] at hω ⊢
  rw [div_le_iff₀ hD, mul_comm]
  have h1 := mul_le_mul_of_nonneg_right (le_max_left D 1) (abs_nonneg (Y n ω))
  linarith [hn ω]

end InMeasure

section Window

variable {E : Type u}

theorem samplePrefix_joinedPath_of_le {N i : ℕ} (h : i ≤ N) (ω c : ℕ → E) :
    samplePrefix i (joinedPath (samplePrefix N ω) c) = samplePrefix i ω := by
  funext j
  have h1 : (j : ℕ) < N := j.2.trans_le h
  simp [samplePrefix, joinedPath, h1]

variable [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {B κ t : ℝ}

theorem measurable_joinedPath_right {n : ℕ} (x : Fin n → E) :
    Measurable fun y : ℕ → E => joinedPath x y :=
  (measurable_joinedPath n).comp measurable_prodMk_left



noncomputable def windowOccupation (Φ : E → H) (κ t : ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Icc n ⌊κ * n⌋₊, if t < deficit R Φ i (samplePrefix i ω) then 1 else 0

 
noncomputable def windowDeficit (Φ : E → H) (κ : ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Icc n ⌊κ * n⌋₊, deficit R Φ i (samplePrefix i ω)

theorem card_window_le (hκ : 1 ≤ κ) (n : ℕ) :
    (n : ℝ)⁻¹ * ((Icc n ⌊κ * n⌋₊).card : ℝ) ≤ κ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using zero_le_one.trans hκ
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := le_floor_mul hκ n
    have h2 := floor_mul_le hκ n
    rw [inv_mul_le_iff₀ (by linarith), Nat.card_Icc, Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem windowOccupation_nonneg (n : ℕ) (ω : ℕ → E) : 0 ≤ windowOccupation R Φ κ t n ω :=
  mul_nonneg (by positivity) (sum_nonneg fun i _ => by split_ifs <;> norm_num)

theorem windowOccupation_le (hκ : 1 ≤ κ) (n : ℕ) (ω : ℕ → E) :
    windowOccupation R Φ κ t n ω ≤ κ := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (card_window_le hκ n)
  refine (sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by rw [nsmul_eq_mul, mul_one])
  split_ifs <;> norm_num

 
theorem windowOccupation_joinedPath (n : ℕ) (ω c : ℕ → E) :
    windowOccupation R Φ κ t n (joinedPath (samplePrefix ⌊κ * n⌋₊ ω) c) =
      windowOccupation R Φ κ t n ω := by
  unfold windowOccupation
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [samplePrefix_joinedPath_of_le (mem_Icc.mp hi).2]

theorem stronglyMeasurable_windowOccupation (hΦ : StronglyMeasurable Φ) (n : ℕ) :
    StronglyMeasurable (windowOccupation R Φ κ t n) := by
  have h1 (i : ℕ) : StronglyMeasurable fun ω : ℕ → E =>
      if t < deficit R Φ i (samplePrefix i ω) then (1 : ℝ) else 0 :=
    StronglyMeasurable.ite (measurableSet_lt measurable_const
      ((stronglyMeasurable_deficit R hΦ i).measurable.comp (measurable_samplePrefix i)))
      stronglyMeasurable_const stronglyMeasurable_const
  exact (Finset.stronglyMeasurable_fun_sum _ fun i _ => h1 i).const_mul _

theorem stronglyMeasurable_windowDeficit (hΦ : StronglyMeasurable Φ) (n : ℕ) :
    StronglyMeasurable (windowDeficit R Φ κ n) :=
  (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (stronglyMeasurable_deficit R hΦ i).comp_measurable (measurable_samplePrefix i)).const_mul _

variable [CompleteSpace H]

theorem windowDeficit_nonneg (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ)
    (ω : ℕ → E) : 0 ≤ windowDeficit R Φ κ n ω :=
  mul_nonneg (by positivity) (sum_nonneg fun i _ => deficit_nonneg R hΦ hB i _)

 
theorem mul_windowOccupation_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ)
    (ω : ℕ → E) : t * windowOccupation R Φ κ t n ω ≤ windowDeficit R Φ κ n ω := by
  rw [windowOccupation, windowDeficit, mul_left_comm, mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
  split_ifs with h
  · linarith
  · rw [mul_zero]
    exact deficit_nonneg R hΦ hB i _

 
theorem windowDeficit_le (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hκ : 1 ≤ κ)
    (ht : 0 ≤ t) (n : ℕ) (ω : ℕ → E) :
    windowDeficit R Φ κ n ω ≤ κ * t + B ^ 2 * windowOccupation R Φ κ t n ω := by
  have h1 : ∑ i ∈ Icc n ⌊κ * n⌋₊, deficit R Φ i (samplePrefix i ω) ≤
      ∑ i ∈ Icc n ⌊κ * n⌋₊, (t + B ^ 2 *
        if t < deficit R Φ i (samplePrefix i ω) then (1 : ℝ) else 0) := by
    refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · linarith [deficit_le R hΦ hB i (samplePrefix i ω)]
    · linarith [not_lt.mp h]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)
  have h3 := mul_le_mul_of_nonneg_right (card_window_le hκ n) ht
  rw [windowDeficit, windowOccupation]
  calc _ ≤ _ := h2
    _ = (n : ℝ)⁻¹ * ((Icc n ⌊κ * n⌋₊).card : ℝ) * t + B ^ 2 * ((n : ℝ)⁻¹ *
        ∑ i ∈ Icc n ⌊κ * n⌋₊, if t < deficit R Φ i (samplePrefix i ω) then (1 : ℝ) else 0) := by
        ring
    _ ≤ _ := add_le_add h3 le_rfl

theorem windowDeficit_le' (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hκ : 1 ≤ κ) (n : ℕ)
    (ω : ℕ → E) : windowDeficit R Φ κ n ω ≤ κ * B ^ 2 := by
  have h1 := windowDeficit_le R hΦ hB hκ le_rfl n ω
  have h2 := mul_le_mul_of_nonneg_left (windowOccupation_le R (Φ := Φ) (t := 0) hκ n ω)
    (sq_nonneg B)
  linarith

end Window

section History

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}
  {B κ t : ℝ}

omit [CompleteSpace H] in
theorem integrable_windowOccupation (hΦ : StronglyMeasurable Φ) (hκ : 1 ≤ κ) (n : ℕ)
    (x : Fin n → E) : Integrable (fun y => windowOccupation R Φ κ t n (joinedPath x y))
      (continuation (R.future n) x) :=
  Integrable.of_bound ((stronglyMeasurable_windowOccupation R hΦ n).comp_measurable
    (measurable_joinedPath_right x)).aestronglyMeasurable κ (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (windowOccupation_nonneg R n _)]
      exact windowOccupation_le R hκ n _)

theorem integrable_windowDeficit (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (hκ : 1 ≤ κ)
    (n : ℕ) (x : Fin n → E) : Integrable (fun y => windowDeficit R Φ κ n (joinedPath x y))
      (continuation (R.future n) x) :=
  Integrable.of_bound ((stronglyMeasurable_windowDeficit R hΦ n).comp_measurable
    (measurable_joinedPath_right x)).aestronglyMeasurable (κ * B ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (windowDeficit_nonneg R hΦ hB n _)]
      exact windowDeficit_le' R hΦ hB hκ n _)

theorem integral_windowDeficit (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) (n : ℕ)
    (x : Fin n → E) : ∫ y, windowDeficit R Φ κ n (joinedPath x y) ∂(continuation (R.future n) x) =
      (n : ℝ)⁻¹ * ∑ i ∈ Icc n ⌊κ * n⌋₊, meanDeficit R Φ n i x := by
  unfold windowDeficit meanDeficit
  rw [integral_const_mul, integral_finsetSum _ fun i _ => ?_]
  exact Integrable.of_bound (((stronglyMeasurable_deficit R hΦ i).comp_measurable
    (measurable_samplePrefix i)).comp_measurable
      (measurable_joinedPath_right x)).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (deficit_nonneg R hΦ hB i _)]
      exact deficit_le R hΦ hB i _)




theorem sq_mul_mean_windowOccupation_le (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hκ : 1 ≤ κ) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    n ^ 2 * t * ∫ y, windowOccupation R Φ κ t n (joinedPath x y) ∂(continuation (R.future n) x) ≤
      (a + ⌊κ * n⌋₊ + 1) * (a + ⌊κ * n⌋₊ + 2) * R.featureLoss Φ n x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := integral_mono ((integrable_windowOccupation (R := R) (t := t) hΦ hκ n x).const_mul t)
    (integrable_windowDeficit hΦ hB hκ n x)
    fun y => mul_windowOccupation_le R hΦ hB n (joinedPath x y)
  rw [integral_const_mul, integral_windowDeficit hΦ hB] at h1
  have h2 := le_floor_mul hκ n
  have h4 : Icc n ⌊κ * n⌋₊ = Ico n (⌊κ * n⌋₊ + 1) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [h4, sum_Ico_eq_sum_range] at h1
  have h5 := h1.trans (le_loss_series (c := fun k => meanDeficit R Φ n (n + k) x) (C := B ^ 2)
    (s := a + n) (fun k => meanDeficit_nonneg hΦ hB _ _ _) (fun k => meanDeficit_le hΦ hB _ _ _)
    hn (by positivity) (⌊κ * n⌋₊ + 1 - n))
  have h6 : a + n + ((⌊κ * n⌋₊ + 1 - n : ℕ) : ℝ) = a + ⌊κ * n⌋₊ + 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← featureLoss_eq, h6, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h5
  linarith

 
theorem mul_mean_windowOccupation_le (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hκ : 1 ≤ κ) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    t * ∫ y, windowOccupation R Φ κ t n (joinedPath x y) ∂(continuation (R.future n) x) ≤
      (a + κ + 1) * (a + κ + 2) * R.featureLoss Φ n x := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := sq_mul_mean_windowOccupation_le (R := R) (t := t) ha hΦ hB hκ hn x
  have h3 := floor_mul_le hκ n
  have h6 : a + ⌊κ * n⌋₊ + 1 ≤ (a + κ + 1) * n := by nlinarith
  have h7 : a + ⌊κ * n⌋₊ + 2 ≤ (a + κ + 2) * n := by nlinarith
  have h8 := mul_le_mul_of_nonneg_right (mul_le_mul h6 h7 (by positivity) (by positivity))
    (featureLoss_nonneg (R := R) ha hΦ hB n x)
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (n : ℝ) ^ 2 by positivity)
  linarith



theorem featureLoss_le_occupation (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hκ : 1 ≤ κ) (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) (x : Fin n → E) :
    R.featureLoss Φ n x ≤ B ^ 2 *
      ∫ y, windowOccupation R Φ κ t n (joinedPath x y) ∂(continuation (R.future n) x) +
        (κ * t + B ^ 2 / κ) := by
  have h1 := integral_mono (integrable_windowDeficit (R := R) hΦ hB hκ n x)
    ((integrable_const (κ * t)).add
      ((integrable_windowOccupation (R := R) (t := t) hΦ hκ n x).const_mul (B ^ 2)))
    fun y => windowDeficit_le R hΦ hB hκ ht n (joinedPath x y)
  simp only [Pi.add_apply] at h1
  rw [integral_add (integrable_const _)
    ((integrable_windowOccupation (R := R) (t := t) hΦ hκ n x).const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_windowDeficit hΦ hB] at h1
  have h2 := featureLoss_le_window (R := R) ha hΦ hB hκ hn x
  have h3 : (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊κ * n⌋₊, meanDeficit R Φ n j x ≤
      (n : ℝ)⁻¹ * ∑ j ∈ Icc n ⌊κ * n⌋₊, meanDeficit R Φ n j x :=
    mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
      fun j _ _ => meanDeficit_nonneg hΦ hB n j x) (by positivity)
  linarith

end History

section Equivalence

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}
  {B : ℝ} {P : Measure E} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in





theorem featureLoss_tfae_occupation (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (S : Measure (ℕ → E)) :
    List.TFAE [
      TendstoInMeasure S (fun n ω => R.featureLoss Φ n (samplePrefix n ω)) atTop 0,
      ∀ κ t : ℝ, 1 < κ → 0 < t → TendstoInMeasure S (fun n ω =>
        ∫ y, windowOccupation R Φ κ t n (joinedPath (samplePrefix n ω) y)
          ∂(continuation (R.future n) (samplePrefix n ω))) atTop 0,
      ∀ (κ : ℕ) (t : ℚ), 2 ≤ κ → 0 < t → TendstoInMeasure S (fun n ω =>
        ∫ y, windowOccupation R Φ κ t n (joinedPath (samplePrefix n ω) y)
          ∂(continuation (R.future n) (samplePrefix n ω))) atTop 0] := by
  have h0 (κ t : ℝ) (n : ℕ) (x : Fin n → E) :
      0 ≤ ∫ y, windowOccupation R Φ κ t n (joinedPath x y) ∂(continuation (R.future n) x) :=
    integral_nonneg fun y => windowOccupation_nonneg R n _
  tfae_have 1 → 2 := by
    intro h κ t hκ ht
    refine tendstoInMeasure_of_norm_le_mul_add (c := fun _ => 0)
      (D := t⁻¹ * ((a + κ + 1) * (a + κ + 2))) tendsto_const_nhds h ?_
    filter_upwards [eventually_gt_atTop 0] with n hn ω
    have h1 := mul_mean_windowOccupation_le (R := R) (t := t) ha hΦ hB hκ.le hn (samplePrefix n ω)
    rw [add_zero, Real.norm_of_nonneg (h0 _ _ _ _),
      Real.norm_of_nonneg (featureLoss_nonneg ha hΦ hB _ _), mul_assoc, le_inv_mul_iff₀ ht]
    exact h1
  tfae_have 2 → 3 := fun h κ t hκ ht =>
    h κ t (by exact_mod_cast hκ) (by exact_mod_cast ht)
  tfae_have 3 → 1 := by
    intro h
    refine tendstoInMeasure_of_forall_le fun ε hε => ?_
    obtain ⟨κ, hκ⟩ := exists_nat_ge (2 + 2 * B ^ 2 / ε)
    have hκ2 : 0 ≤ 2 * B ^ 2 / ε := by positivity
    have hκ1 : (2 : ℝ) ≤ κ := by linarith
    have hκ0 : (0 : ℝ) < κ := by linarith
    obtain ⟨t, ht0, ht⟩ := exists_rat_btwn (show (0 : ℝ) < ε / (2 * κ) by positivity)
    refine ⟨_, B ^ 2, h κ t (by exact_mod_cast hκ1) (by exact_mod_cast ht0), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn ω
    have h2 := featureLoss_le_occupation (R := R) (t := t) ha hΦ hB (by linarith : (1 : ℝ) ≤ κ)
      ht0.le hn (samplePrefix n ω)
    rw [abs_of_nonneg (featureLoss_nonneg ha hΦ hB _ _), abs_of_nonneg (h0 _ _ _ _)]
    refine h2.trans (add_le_add le_rfl ?_)
    have h3 : κ * (t : ℝ) ≤ ε / 2 := by
      calc κ * (t : ℝ) ≤ κ * (ε / (2 * κ)) := mul_le_mul_of_nonneg_left ht.le hκ0.le
        _ = ε / 2 := by field_simp
    have h4 : B ^ 2 / κ ≤ ε / 2 := by
      rw [div_le_iff₀ hκ0]
      have h5 : 2 * B ^ 2 / ε ≤ κ := by linarith
      rw [div_le_iff₀ hε] at h5
      linarith
    linarith
  tfae_finish

omit [IsProbabilityMeasure P] in
 
theorem featureLoss_tendsto_iff_occupation (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (S : Measure (ℕ → E)) :
    TendstoInMeasure S (fun n ω => R.featureLoss Φ n (samplePrefix n ω)) atTop 0 ↔
      ∀ κ t : ℝ, 1 < κ → 0 < t → TendstoInMeasure S (fun n ω =>
        ∫ y, windowOccupation R Φ κ t n (joinedPath (samplePrefix n ω) y)
          ∂(continuation (R.future n) (samplePrefix n ω))) atTop 0 :=
  (featureLoss_tfae_occupation ha hΦ hB S).out 1 2

omit [IsProbabilityMeasure P] in




theorem featureLoss_vanishes_iff_occupation (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ConvergesInProbability P (R.featureLoss Φ) 0 ↔ ∀ κ t : ℝ, 1 < κ → 0 < t →
      ConvergesInProbability P (fun n x =>
        ∫ y, windowOccupation R Φ κ t n (joinedPath x y) ∂(continuation (R.future n) x)) 0 := by
  simp only [convergesInProbability_iff]
  exact featureLoss_tendsto_iff_occupation ha hΦ hB _

variable [Fintype E] [MeasurableSingletonClass E] [Nonempty E]

omit [CompleteSpace H] in
 
theorem occupation_iff_external (ha : 0 ≤ a) (hP : ∀ y, 0 < P.real {y})
    (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖) {κ t : ℝ}
    (hκ : 1 ≤ κ) :
    ConvergesInProbability P (fun n x =>
        ∫ y, windowOccupation R Φ κ t n (joinedPath x y) ∂(continuation (R.future n) x)) 0 ↔
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun n ω => windowOccupation R Φ κ t n ω) atTop 0 := by
  have hΦ : StronglyMeasurable Φ := .of_discrete
  have h1 := mutual_contiguity (R := R) (P := P) (τ := κ) (b := κ)
    (F := fun n z => windowOccupation R Φ κ t n (joinedPath z fun _ => Classical.arbitrary E))
    ha hP hκ ht (fun n z => windowOccupation_nonneg R n _) fun n z => windowOccupation_le R hκ n _
  simp only [windowOccupation_joinedPath] at h1
  rw [h1]
  exact (tendstoInMeasure_zero_iff_integral
    (fun n => (stronglyMeasurable_windowOccupation R hΦ n).aestronglyMeasurable)
    (fun n ω => windowOccupation_nonneg R n ω) fun n ω => windowOccupation_le R hκ n ω).symm

omit [Fintype E] [MeasurableSingletonClass E] [Nonempty E] in


theorem occupation_iff_average (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    (∀ κ t : ℝ, 1 < κ → 0 < t → TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun n ω => windowOccupation R Φ κ t n ω) atTop 0) ↔
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, deficit R Φ i (samplePrefix i ω))
          atTop 0 := by
  have hm (i : ℕ) : StronglyMeasurable fun ω : ℕ → E => deficit R Φ i (samplePrefix i ω) :=
    (stronglyMeasurable_deficit R hΦ i).comp_measurable (measurable_samplePrefix i)
  have hi (i : ℕ) : Integrable (fun ω : ℕ → E => deficit R Φ i (samplePrefix i ω))
      (Measure.infinitePi fun _ : ℕ => P) :=
    Integrable.of_bound (hm i).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (deficit_nonneg R hΦ hB i _)]
      exact deficit_le R hΦ hB i _)
  have hA0 (n : ℕ) (ω : ℕ → E) :
      0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, deficit R Φ i (samplePrefix i ω) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => deficit_nonneg R hΦ hB i _)
  constructor
  · intro h
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Icc n (2 * n),
        ∫ ω, deficit R Φ i (samplePrefix i ω) ∂(Measure.infinitePi fun _ : ℕ => P))
          atTop (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun u hu => Eventually.of_forall fun n => hu.trans_le
        (mul_nonneg (by positivity) (sum_nonneg fun i _ => integral_nonneg fun ω =>
          deficit_nonneg R hΦ hB i _)), fun u hu => ?_⟩
      have h2 := (tendstoInMeasure_zero_iff_integral (C := 2) (fun n =>
        (stronglyMeasurable_windowOccupation R hΦ n).aestronglyMeasurable)
        (fun n ω => windowOccupation_nonneg R n ω)
        fun n ω => windowOccupation_le R one_le_two n ω).mp
          (h 2 (u / 4) one_lt_two (by positivity))
      have h3 := h2.const_mul (B ^ 2)
      rw [mul_zero] at h3
      filter_upwards [h3.eventually_lt_const (half_pos hu)] with n hn
      have h4 : ⌊(2 : ℝ) * n⌋₊ = 2 * n := by
        rw [show (2 : ℝ) * n = ((2 * n : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      have hiO : Integrable (fun ω => windowOccupation R Φ 2 (u / 4) n ω)
          (Measure.infinitePi fun _ : ℕ => P) :=
        Integrable.of_bound (stronglyMeasurable_windowOccupation R hΦ n).aestronglyMeasurable 2
          (ae_of_all _ fun ω => by
            rw [Real.norm_of_nonneg (windowOccupation_nonneg R n _)]
            exact windowOccupation_le R one_le_two n _)
      have hiW : Integrable (fun ω => windowDeficit R Φ 2 n ω)
          (Measure.infinitePi fun _ : ℕ => P) :=
        (integrable_finsetSum _ fun i _ => hi i).const_mul _
      have h5 := integral_mono hiW ((integrable_const (2 * (u / 4))).add (hiO.const_mul (B ^ 2)))
        fun ω => windowDeficit_le R hΦ hB one_le_two (by positivity) n ω
      simp only [Pi.add_apply] at h5
      rw [integral_add (integrable_const _) (hiO.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul] at h5
      have h6 : ∫ ω, windowDeficit R Φ 2 n ω ∂(Measure.infinitePi fun _ : ℕ => P) =
          (n : ℝ)⁻¹ * ∑ i ∈ Icc n (2 * n),
            ∫ ω, deficit R Φ i (samplePrefix i ω) ∂(Measure.infinitePi fun _ : ℕ => P) := by
        unfold windowDeficit
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i, h4]
      rw [h6] at h5
      linarith
    have h7 := tendsto_average_of_window
      (fun i => integral_nonneg fun ω => deficit_nonneg R hΦ hB i _) h1
    refine (tendstoInMeasure_zero_iff_integral (C := B ^ 2) (fun n =>
      ((Finset.stronglyMeasurable_fun_sum _ fun i _ => hm i).const_mul _).aestronglyMeasurable)
      hA0 fun n ω => ?_).mpr ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using sq_nonneg B
      · rw [inv_mul_le_iff₀ (by exact_mod_cast hn)]
        refine (sum_le_card_nsmul _ _ (B ^ 2) fun i _ => deficit_le R hΦ hB i _).trans_eq ?_
        rw [card_range, nsmul_eq_mul]
    · refine h7.congr fun n => ?_
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  · intro h κ t hκ ht
    have h1 : Tendsto (fun n : ℕ => ⌊κ * n⌋₊ + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp (tendsto_floor_mul hκ.le)
    refine tendstoInMeasure_of_norm_le_mul_add (c := fun _ => 0) (D := t⁻¹ * (κ + 1))
      tendsto_const_nhds (tendstoInMeasure_comp h h1) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn ω
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 := mul_windowOccupation_le R (κ := κ) (t := t) hΦ hB n ω
    have h3 := floor_mul_le hκ.le n
    have h4 := hA0 (⌊κ * n⌋₊ + 1) ω
    rw [add_zero, Real.norm_of_nonneg (windowOccupation_nonneg R n ω), Real.norm_of_nonneg h4,
      mul_assoc, le_inv_mul_iff₀ ht]
    refine h2.trans ?_
    have h5 : ∑ i ∈ Icc n ⌊κ * n⌋₊, deficit R Φ i (samplePrefix i ω) ≤
        ∑ i ∈ range (⌊κ * n⌋₊ + 1), deficit R Φ i (samplePrefix i ω) :=
      sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr
        (Nat.lt_succ_of_le (mem_Icc.mp hi).2)) fun i _ _ => deficit_nonneg R hΦ hB i _
    set S := ∑ i ∈ range (⌊κ * n⌋₊ + 1), deficit R Φ i (samplePrefix i ω) with hS
    have hS0 : 0 ≤ S := sum_nonneg fun i _ => deficit_nonneg R hΦ hB i _
    have h6 : (0 : ℝ) < ((⌊κ * n⌋₊ + 1 : ℕ) : ℝ) := by positivity
    calc windowDeficit R Φ κ n ω ≤ (n : ℝ)⁻¹ * S :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ (κ + 1) * ((⌊κ * n⌋₊ + 1 : ℕ) : ℝ)⁻¹ * S := by
          refine mul_le_mul_of_nonneg_right ?_ hS0
          rw [← div_eq_mul_inv, le_div_iff₀ h6, inv_mul_le_iff₀ (by linarith)]
          push_cast
          nlinarith
      _ = _ := by ring







theorem occupation_tfae (ha : 0 ≤ a) (hP : ∀ y, 0 < P.real {y})
    (ht : BoundedInProbability P fun n x => √n * ‖R.stateVec n x - massVec P‖) (Φ : E → H) :
    List.TFAE [
      ConvergesInProbability P (R.featureLoss Φ) 0,
      ∀ κ t : ℝ, 1 < κ → 0 < t → ConvergesInProbability P (fun n x =>
        ∫ y, windowOccupation R Φ κ t n (joinedPath x y) ∂(continuation (R.future n) x)) 0,
      ∀ κ t : ℝ, 1 < κ → 0 < t → TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun n ω => windowOccupation R Φ κ t n ω) atTop 0,
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, deficit R Φ i (samplePrefix i ω))
          atTop 0] := by
  have hΦ : StronglyMeasurable Φ := .of_discrete
  obtain ⟨y₀, hy₀⟩ := Finite.exists_max fun y => ‖Φ y‖
  tfae_have 1 ↔ 2 := featureLoss_vanishes_iff_occupation ha hΦ hy₀
  tfae_have 2 ↔ 3 := forall₄_congr fun κ t hκ _ => occupation_iff_external ha hP ht hκ.le
  tfae_have 3 ↔ 4 := occupation_iff_average hΦ hy₀
  tfae_finish

end Equivalence

end CovarianceLoss.Interior
