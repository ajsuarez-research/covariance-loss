import CovarianceLoss.Interior.Occupation

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped Topology

namespace CovarianceLoss.Interior

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H}
  {B κ t : ℝ}

variable {r b : ℕ → ℝ} {D : ℝ} {A : ℕ → Set (ℕ → E)}

noncomputable def scheduleCount (A : ℕ → Set (ℕ → E)) (m : ℕ) (ω : ℕ → E) : ℝ :=
  ∑ i ∈ range m, (A i).indicator (fun _ ↦ (1 : ℝ)) ω

noncomputable def scheduleWindow (A : ℕ → Set (ℕ → E)) (κ : ℝ) (n : ℕ) (ω : ℕ → E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Icc n ⌊κ * n⌋₊, (A i).indicator (fun _ ↦ (1 : ℝ)) ω

omit [CompleteSpace H] in
theorem windowOccupation_le_scheduleWindow (hr : Tendsto r atTop (𝓝 0)) (ht : 0 < t)
    (hd : ∀ i ω, deficit R Φ i (samplePrefix i ω) ≤ r i + (A i).indicator (fun _ ↦ D) ω)
    (κ : ℝ) :
    ∀ᶠ n in atTop, ∀ ω, windowOccupation R Φ κ t n ω ≤ scheduleWindow A κ n ω := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds ht))
  filter_upwards [eventually_ge_atTop N] with n hn ω
  rw [windowOccupation, scheduleWindow]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi ↦ ?_) (by positivity)
  by_cases h : ω ∈ A i
  · rw [Set.indicator_of_mem h]
    split <;> norm_num
  · have hx := hd i ω
    rw [Set.indicator_of_notMem h, add_zero] at hx
    rw [ite_eq_right (not_lt.mpr (hx.trans (hN i (hn.trans (mem_Icc.1 hi).1)).le)),
      Set.indicator_of_notMem h]

omit [MeasurableSpace E] in
theorem scheduleWindow_le_count (A : ℕ → Set (ℕ → E)) (κ : ℝ) (n : ℕ) (ω : ℕ → E) :
    scheduleWindow A κ n ω ≤ (n : ℝ)⁻¹ * scheduleCount A (⌊κ * n⌋₊ + 1) ω := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
    fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (by positivity)
  exact fun i hi ↦ mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 hi).2)

theorem tendsto_sparse_count_window (hκ : 1 ≤ κ)
    (hb : Tendsto (fun m ↦ b m / m) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * b (⌊κ * n⌋₊ + 1)) atTop (𝓝 0) := by
  let M (n : ℕ) := ⌊κ * n⌋₊ + 1
  have hM : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ _) (tendsto_floor_mul hκ)
  have h1 : Tendsto (fun n : ℕ ↦ (M n : ℝ) / n) atTop (𝓝 κ) := by
    have h := ((tendsto_nat_floor_mul_div_atTop (by linarith : 0 ≤ κ)).comp
      tendsto_natCast_atTop_atTop).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [M, Function.comp_def, Nat.cast_add, Nat.cast_one, add_div, add_zero] using h
  have h := (hb.comp hM).mul h1
  rw [zero_mul] at h
  refine h.congr fun n ↦ ?_
  have h0 : (M n : ℝ) ≠ 0 := by
    unfold M
    positivity
  change b (M n) / M n * ((M n : ℝ) / n) = (n : ℝ)⁻¹ * b (M n)
  rw [div_mul_div_cancel₀ h0, div_eq_inv_mul]

theorem tendsto_featureLoss_of_sparse (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hr : Tendsto r atTop (𝓝 0))
    (hd : ∀ i ω, deficit R Φ i (samplePrefix i ω) ≤ r i + (A i).indicator (fun _ ↦ D) ω)
    (hs : ∀ m ω, scheduleCount A m ω ≤ b m) (hb : Tendsto (fun m ↦ b m / m) atTop (𝓝 0))
    (S : Measure (ℕ → E)) :
    TendstoInMeasure S (fun n ω ↦ R.featureLoss Φ n (samplePrefix n ω)) atTop 0 := by
  refine (featureLoss_tendsto_iff_occupation ha hΦ hB S).2 fun κ t hκ ht ↦ ?_
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have h0 := (tendsto_sparse_count_window hκ.le hb).eventually (gt_mem_nhds hε)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h0, windowOccupation_le_scheduleWindow hr ht hd κ] with n hn h
  refine Eq.symm (measure_mono_null ?_ (measure_empty (μ := S)))
  intro ω hω
  have hu : ∫ y, windowOccupation R Φ κ t n (joinedPath (samplePrefix n ω) y)
      ∂(continuation (R.future n) (samplePrefix n ω)) ≤
        (n : ℝ)⁻¹ * b (⌊κ * n⌋₊ + 1) := by
    refine (integral_mono (integrable_windowOccupation hΦ hκ.le n (samplePrefix n ω))
      (integrable_const _) fun y ↦ ((h _).trans (scheduleWindow_le_count A κ n _)).trans
        (mul_le_mul_of_nonneg_left (hs _ _) (by positivity))).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hl : 0 ≤ ∫ y, windowOccupation R Φ κ t n (joinedPath (samplePrefix n ω) y)
      ∂(continuation (R.future n) (samplePrefix n ω)) :=
    integral_nonneg fun _ ↦ windowOccupation_nonneg R n _
  simp only [Pi.zero_apply, sub_zero, Real.norm_of_nonneg hl, Set.mem_ofPred_eq] at hω
  exact (hn.not_ge (hω.trans hu)).elim

theorem integrable_scheduleWindow (hA : ∀ i, MeasurableSet (A i)) (κ : ℝ) (n : ℕ)
    (x : Fin n → E) : Integrable (fun y ↦ scheduleWindow A κ n (joinedPath x y))
      (continuation (R.future n) x) := by
  refine (integrable_finsetSum (μ := continuation (R.future n) x) (Icc n ⌊κ * n⌋₊)
    (f := fun i y ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) (joinedPath x y))
    (fun i _ ↦ ?_)).const_mul (n : ℝ)⁻¹
  have h : MeasurableSet ((joinedPath x) ⁻¹' A i) := measurable_joinedPath_right x (hA i)
  exact ((integrable_const (1 : ℝ)).indicator h).congr
    (ae_of_all _ fun y ↦ Set.indicator_comp_right (g := fun _ ↦ (1 : ℝ)) (joinedPath x))

theorem tendsto_featureLoss_of_conditional_sparse (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hr : Tendsto r atTop (𝓝 0))
    (hd : ∀ i ω, deficit R Φ i (samplePrefix i ω) ≤ r i + (A i).indicator (fun _ ↦ D) ω)
    (hA : ∀ i, MeasurableSet (A i)) (S : Measure (ℕ → E))
    (hs : ∀ κ : ℝ, 1 < κ → TendstoInMeasure S (fun n ω ↦
      ∫ y, scheduleWindow A κ n (joinedPath (samplePrefix n ω) y)
        ∂(continuation (R.future n) (samplePrefix n ω))) atTop 0) :
    TendstoInMeasure S (fun n ω ↦ R.featureLoss Φ n (samplePrefix n ω)) atTop 0 := by
  refine (featureLoss_tendsto_iff_occupation ha hΦ hB S).2 fun κ t hκ ht ↦ ?_
  refine tendstoInMeasure_of_norm_le_mul_add (c := fun _ ↦ 0) (D := 1)
    tendsto_const_nhds (hs κ hκ) ?_
  filter_upwards [windowOccupation_le_scheduleWindow hr ht hd κ] with n hn ω
  have hl : 0 ≤ ∫ y, windowOccupation R Φ κ t n (joinedPath (samplePrefix n ω) y)
      ∂(continuation (R.future n) (samplePrefix n ω)) :=
    integral_nonneg fun _ ↦ windowOccupation_nonneg R n _
  rw [one_mul, add_zero, Real.norm_of_nonneg hl, Real.norm_eq_abs]
  exact (integral_mono (integrable_windowOccupation hΦ hκ.le n (samplePrefix n ω))
    (integrable_scheduleWindow hA κ n (samplePrefix n ω)) fun _ ↦ hn _).trans (le_abs_self _)

end CovarianceLoss.Interior
