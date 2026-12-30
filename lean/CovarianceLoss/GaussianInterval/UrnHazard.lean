import CovarianceLoss.GaussianInterval.SingleLevelNumbers
import CovarianceLoss.GaussianInterval.TriggerNumbers
import CovarianceLoss.GaussianInterval.TriggerTime
import CovarianceLoss.GaussianInterval.UrnClockLimit
import CovarianceLoss.GaussianInterval.UrnState

















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet SingleLevel HarmonicRule
open scoped ENNReal Topology

universe u

section Stop

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E} (hA : MeasurableSet A)
  [IsProbabilityMeasure Q₀[|A]] [IsProbabilityMeasure Q₀[|Aᶜ]] (hη : 0 < a * Q₀.real A)
  (hb : 0 < a * Q₀.real Aᶜ) {n : ℕ} (x : Fin n → E)

include hA in



theorem smul_stopped_opinion {ξ : ℕ → Bool} (hξ : {l | ξ l = true}.Infinite) (u v : ℕ → E)
    (j : ℕ) :
    ENNReal.ofReal (a + (n + (misses ξ j + (j + 1)) : ℕ)) •
        (polyaRule Q₀ ha).opinion (n + (misses ξ j + (j + 1)))
          (joinedHistory x (misses ξ j + (j + 1)) (interleave ξ u v)) =
      ENNReal.ofReal (a * Q₀.real Aᶜ + (n + misses ξ j : ℕ)) •
          (polyaRule Q₀[|Aᶜ] hb).opinion (n + misses ξ j) (joinedHistory x (misses ξ j) v) +
        ENNReal.ofReal (a * Q₀.real A + (j + 1 : ℕ)) •
          (polyaRule Q₀[|A] hη).opinion (j + 1) (fun r => u r) := by
  obtain ⟨h3, h4⟩ := count_misses hξ j
  rw [smul_opinion_polyaRule, smul_opinion_polyaRule, smul_opinion_polyaRule, sum_joinedHistory,
    sum_joinedHistory, sum_interleave, h3, h4, smul_eq_add_cond Q₀ hA ha.le,
    Fin.sum_univ_eq_sum_range fun r => Measure.dirac (u r)]
  abel

omit [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₀[|Aᶜ]] in
include hA in
 
theorem opinion_hits_apply (j : ℕ) {u : ℕ → E} (hu : ∀ i, u i ∈ A) :
    (polyaRule Q₀[|A] hη).opinion (j + 1) (fun r => u r) Aᶜ = 0 := by
  classical
  refine (measureReal_eq_zero_iff (measure_ne_top _ _)).1 ?_
  have h1 : (Q₀[|A]).real Aᶜ = 0 := by
    rw [measureReal_def, cond_apply hA, inter_compl_self, measure_empty, mul_zero,
      ENNReal.toReal_zero]
  have h2 : hitCount Aᶜ (fun r : Fin (j + 1) => u r) = 0 := by
    rw [hitCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ h => h (hu i)
  rw [polyaRule_real _ hη hA.compl, h1, h2]
  simp

end Stop

section Hazard



theorem le_misses_zero_iff {ξ : ℕ → Bool} (h : {l | ξ l = true}.Infinite) (r : ℕ) :
    r ≤ misses ξ 0 ↔ ∀ i < r, ξ i = false := by
  rw [misses, Nat.sub_zero, ← Nat.count_eq_zero (p := fun l => ξ l = true) h.nonempty,
    Nat.count_iff_forall_not]
  simp

 
theorem real_coinSequence_unselected {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (r : ℕ) :
    (coinSequence w).real {ξ | ∀ i < r, ξ i = false} = (1 - w) ^ r := by
  have h1 : {ξ : ℕ → Bool | ∀ i < r, ξ i = false} =
      Set.pi (Finset.range r : Set ℕ) fun _ => {false} := by
    ext ξ
    simp [Set.mem_pi]
  have h2 : (coin w : Measure Bool) {false} = ENNReal.ofReal (1 - w) := by
    have h3 : ({false} : Set Bool) = {true}ᶜ := by
      ext b
      cases b <;> simp
    rw [h3, prob_compl_eq_one_sub (measurableSet_singleton true), coin_true, retained,
      min_eq_left (ENNReal.ofReal_le_one.2 hw.2), ENNReal.ofReal_sub _ hw.1, ENNReal.ofReal_one]
  rw [measureReal_def, coinSequence_apply, h1,
    Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton false]
  simp only [h2, Finset.prod_const, Finset.card_range]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.2 hw.2)]

variable {η s : ℝ} (hη : 0 < η) (hs : 0 < s)

include hη hs

theorem ascPochhammer_ratio_eq_prod (r : ℕ) :
    (ascPochhammer ℝ r).eval s / (ascPochhammer ℝ r).eval (s + η) =
      ∏ m ∈ Finset.range r, (1 - η / (s + η + m)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h4 : s + η + r ≠ 0 := by positivity
    have h5 : (s + r) / (s + η + r) = 1 - η / (s + η + r) := by
      rw [one_sub_div h4]
      congr 1
      ring
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, ih, h5,
      Finset.prod_range_succ]

 
theorem real_clockLaw_first (r : ℕ) :
    (clockLaw η s 0).real {m | r ≤ m} = ∏ m ∈ Finset.range r, (1 - η / (s + η + m)) := by
  have := isProbabilityMeasureBeta hη hs
  have hm : Measurable ({m : ℕ | r ≤ m}.indicator fun _ => (1 : ℝ)) := measurable_of_countable _
  have h1 (μ : Measure ℕ) : ∫ m, {m : ℕ | r ≤ m}.indicator (fun _ => (1 : ℝ)) m ∂μ =
      μ.real {m | r ≤ m} := by
    rw [integral_indicator_const _ .of_discrete, smul_eq_mul, mul_one]
  have h2 : ∀ᵐ w ∂(betaMeasure η s), (missesLaw w 0).real {m | r ≤ m} = (1 - w) ^ r := by
    filter_upwards [beta_open_interval η s] with w hw
    rw [← real_coinSequence_unselected ⟨hw.1.le, hw.2.le⟩ r, missesLaw,
      map_measureReal_apply (measurable_misses 0) .of_discrete]
    refine measureReal_congr ?_
    filter_upwards [ae_infinite_coinSequence hw.1] with ξ hξ
    exact le_misses_zero_iff hξ r
  rw [← h1, integral_clockLaw s 0 (C := 1) fun m => by
    by_cases h : m ∈ {m : ℕ | r ≤ m} <;> simp [h]]
  simp only [h1]
  rw [integral_congr_ae h2]
  have h3 : ∫ w, (1 - w) ^ r ∂(betaMeasure η s) = ∫ v, v ^ r ∂(betaMeasure s η) := by
    rw [← map_one_sub_betaMeasure η s, integral_map (by fun_prop) (by fun_prop)]
  rw [h3, integral_pow_betaMeasure hs hη, ascPochhammer_ratio_eq_prod hη hs]

omit hs in
 
theorem tendsto_real_clockLaw_first {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs' : Tendsto s atTop atTop)
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => (clockLaw η (s n) 0).real {m | ⌊s n * x⌋₊ ≤ m}) atTop
      (𝓝 ((1 + x) ^ (-η))) := by
  simp only [real_clockLaw_first hη (hs _)]
  have h1 : Tendsto (fun n => (⌊s n * x⌋₊ : ℝ) / s n) atTop (𝓝 x) := by
    simpa only [Function.comp_def, mul_comm] using (tendsto_nat_floor_mul_div_atTop hx).comp hs'
  have h2 : Tendsto (fun n => η / s n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs'
  refine tendsto_prod_one_sub_div hη.le (tendsto_atTop_add_const_right _ η hs')
    (by positivity) ?_
  have h3 := (h1.div (h2.const_add 1) (by norm_num)).const_add 1
  rw [add_zero, div_one] at h3
  refine h3.congr fun n => ?_
  have h4 := (hs n).ne'
  have h5 : s n + η ≠ 0 := (add_pos (hs n) hη).ne'
  have h6 : 1 + η / s n ≠ 0 := by
    have := hs n
    positivity
  simp only [Pi.div_apply]
  field_simp

end Hazard




theorem matched_cutoff_lt_95 {η c : ℝ} (h : η = 1 / 4 ∨ η = 1 / 2 ∨ η = 1 ∨ η = 2)
    (hc : (triggerLaw 1 η 1).real (Iic c) = 1 - 1 / 20 / 2) :
    barrier (1 / 20) / √(1 + η) < c := by
  have hz := barrier_mem
  have hz0 : 0 < barrier (1 / 20) := by linarith [hz.1]
  have key {lo η : ℝ} (hη : 0 < η) (h0 : 0 < lo) (hlo : lo < c)
      (h1 : (1.959967 : ℝ) ^ 2 ≤ lo ^ 2 * (1 + η)) : barrier (1 / 20) / √(1 + η) < c := by
    have h2 : 0 < √(1 + η) := Real.sqrt_pos.2 (by linarith)
    refine lt_of_le_of_lt ?_ hlo
    rw [div_le_iff₀ h2]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [hz.2]
  rcases h with rfl | rfl | rfl | rfl
  · exact key (by norm_num) (by norm_num) (cutoff_mem_of_check (by norm_num) (by norm_num)
      (by constructor <;> norm_num) (by constructor <;> norm_num) check_quarter hc).1 (by norm_num)
  · exact key (by norm_num) (by norm_num) (cutoff_mem_of_check (by norm_num) (by norm_num)
      (by constructor <;> norm_num) (by constructor <;> norm_num) check_half hc).1 (by norm_num)
  · exact key (by norm_num) (by norm_num) (cutoff_mem_of_check (by norm_num) (by norm_num)
      (by constructor <;> norm_num) (by constructor <;> norm_num) check_one hc).1 (by norm_num)
  · exact key (by norm_num) (by norm_num) (cutoff_mem_of_check (by norm_num) (by norm_num)
      (by constructor <;> norm_num) (by constructor <;> norm_num) check_two hc).1 (by norm_num)

end CovarianceLoss.GaussianInterval
