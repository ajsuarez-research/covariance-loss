import CovarianceLoss.GaussianInterval.TriggerClock











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath HarmonicRule
open scoped ENNReal NNReal Topology

universe u

section Product

theorem rpow_neg_mul_one_sub_le {c u : ℝ} (hc : 0 ≤ c) (hu : 0 < u) :
    u ^ (-c) * (1 - c / u) ≤ (u + 1) ^ (-c) := by
  have h1 : (u / (u + 1)) ^ c = (u + 1) ^ (-c) / u ^ (-c) := by
    rw [Real.div_rpow hu.le (by positivity), Real.rpow_neg hu.le, Real.rpow_neg (by positivity),
      div_inv_eq_mul, mul_comm, div_eq_mul_inv]
  have h2 : 1 - c / u ≤ (u / (u + 1)) ^ c := by
    have h3 := Real.one_sub_inv_le_log_of_pos (show 0 < u / (u + 1) by positivity)
    have h4 : 1 - (u / (u + 1))⁻¹ = -(1 / u) := by
      field_simp
      ring
    rw [h4] at h3
    rw [Real.rpow_def_of_pos (by positivity)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h5 := mul_le_mul_of_nonneg_right h3 hc
    have h6 : -(1 / u) * c = -(c / u) := by ring
    linarith
  rw [h1, le_div_iff₀ (Real.rpow_pos_of_pos hu _), mul_comm] at h2
  exact h2

theorem le_rpow_neg_mul_one_sub {c u : ℝ} (hc : 0 ≤ c) (hu : c + 1 < u) :
    (u - c - 1 + 1) ^ (-c) ≤ (u - c - 1) ^ (-c) * (1 - c / u) := by
  have hw : 0 < u - c - 1 := by linarith
  have hu0 : 0 < u := by linarith
  have h0 : u - c - 1 + 1 = u - c := by ring
  have h1 : ((u - c - 1) / (u - c)) ^ c = (u - c) ^ (-c) / (u - c - 1) ^ (-c) := by
    rw [Real.div_rpow hw.le (by linarith), Real.rpow_neg hw.le, Real.rpow_neg (by linarith),
      div_inv_eq_mul, mul_comm, div_eq_mul_inv]
  have h2 : ((u - c - 1) / (u - c)) ^ c ≤ 1 - c / u := by
    have hd : 0 < u - c := by linarith
    have h3 := Real.log_le_sub_one_of_pos (show 0 < (u - c - 1) / (u - c) by positivity)
    have h4 : (u - c - 1) / (u - c) - 1 = -(1 / (u - c)) := by
      field_simp
      ring
    rw [h4] at h3
    rw [Real.rpow_def_of_pos (by positivity)]
    have h5 := mul_le_mul_of_nonneg_right h3 hc
    refine (Real.exp_le_exp.2 h5).trans ?_
    have h6 : 1 - c / u = (1 + c / (u - c))⁻¹ := by
      field_simp
      ring
    have h7 : -(1 / (u - c)) * c = -(c / (u - c)) := by ring
    rw [h6, h7, Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    have h8 := Real.add_one_le_exp (c / (u - c))
    linarith
  rw [h1, div_le_iff₀ (Real.rpow_pos_of_pos hw _), mul_comm] at h2
  rw [h0]
  exact h2

theorem prod_one_sub_div_le {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (hcs : c ≤ s) (j : ℕ) :
    0 ≤ ∏ m ∈ Finset.range j, (1 - c / (s + m)) ∧
      ∏ m ∈ Finset.range j, (1 - c / (s + m)) ≤ ((s + j) / s) ^ (-c) := by
  have hf (m : ℕ) : 0 ≤ 1 - c / (s + m) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  refine ⟨Finset.prod_nonneg fun m _ => hf m, ?_⟩
  induction j with
  | zero => rw [Finset.prod_range_zero, Nat.cast_zero, add_zero, div_self hs.ne', Real.one_rpow]
  | succ j ih =>
    have hj : 0 < s + j := by positivity
    have h1 := rpow_neg_mul_one_sub_le hc hj
    have h3 : (0 : ℝ) < s ^ (-c) := Real.rpow_pos_of_pos hs _
    rw [Real.div_rpow hj.le hs.le, le_div_iff₀ h3] at ih
    have h2 : ((j + 1 : ℕ) : ℝ) = j + 1 := by push_cast; ring
    rw [Finset.prod_range_succ, h2, ← add_assoc, Real.div_rpow (by positivity) hs.le,
      le_div_iff₀ h3]
    calc (∏ m ∈ Finset.range j, (1 - c / (s + m))) * (1 - c / (s + j)) * s ^ (-c)
        = (∏ m ∈ Finset.range j, (1 - c / (s + m))) * s ^ (-c) * (1 - c / (s + j)) := by ring
      _ ≤ (s + j) ^ (-c) * (1 - c / (s + j)) := mul_le_mul_of_nonneg_right ih (hf j)
      _ ≤ (s + j + 1) ^ (-c) := h1

theorem le_prod_one_sub_div {c s : ℝ} (hc : 0 ≤ c) (hs : c + 1 < s) (j : ℕ) :
    ((s - c - 1 + j) / (s - c - 1)) ^ (-c) ≤ ∏ m ∈ Finset.range j, (1 - c / (s + m)) := by
  have hw : 0 < s - c - 1 := by linarith
  induction j with
  | zero => rw [Finset.prod_range_zero, Nat.cast_zero, add_zero, div_self hw.ne', Real.one_rpow]
  | succ j ih =>
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 := le_rpow_neg_mul_one_sub hc (show c + 1 < s + j by linarith)
    have h3 : (0 : ℝ) < (s - c - 1) ^ (-c) := Real.rpow_pos_of_pos hw _
    have hf : 0 ≤ 1 - c / (s + j) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    have h2 : ((j + 1 : ℕ) : ℝ) = j + 1 := by push_cast; ring
    have h4 : s + j - c - 1 = s - c - 1 + j := by ring
    rw [h4] at h1
    rw [Real.div_rpow (by linarith) hw.le, div_le_iff₀ h3] at ih
    rw [Finset.prod_range_succ, h2, ← add_assoc, Real.div_rpow (by linarith) hw.le,
      div_le_iff₀ h3]
    calc (s - c - 1 + j + 1) ^ (-c) ≤ (s - c - 1 + j) ^ (-c) * (1 - c / (s + j)) := h1
      _ ≤ (∏ m ∈ Finset.range j, (1 - c / (s + m))) * (s - c - 1) ^ (-c) * (1 - c / (s + j)) :=
          mul_le_mul_of_nonneg_right ih hf
      _ = _ := by ring



theorem tendsto_prod_one_sub_div {ι : Type*} {l : Filter ι} {s : ι → ℝ} {j : ι → ℕ} {c t : ℝ}
    (hc : 0 ≤ c) (hs : Tendsto s l atTop) (ht : 0 < t)
    (hj : Tendsto (fun i => (s i + j i) / s i) l (𝓝 t)) :
    Tendsto (fun i => ∏ m ∈ Finset.range (j i), (1 - c / (s i + m))) l (𝓝 (t ^ (-c))) := by
  have h1 : Tendsto (fun i => (c + 1) / s i) l (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have h2 : Tendsto (fun i => (s i - c - 1 + j i) / (s i - c - 1)) l (𝓝 t) := by
    have h3 := (hj.sub h1).div (h1.const_sub 1) (by norm_num)
    rw [sub_zero, sub_zero, div_one] at h3
    refine h3.congr' ?_
    filter_upwards [hs.eventually_gt_atTop (c + 1)] with i hi
    have h4 : s i ≠ 0 := by linarith
    have h5 : s i - c - 1 ≠ 0 := by linarith
    simp only [Pi.div_apply]
    rw [← sub_div, one_sub_div h4, div_div_div_cancel_right₀ h4]
    congr 1 <;> ring
  have hcont : ContinuousAt (fun x : ℝ => x ^ (-c)) t :=
    Real.continuousAt_rpow_const _ _ (Or.inl ht.ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hcont.tendsto.comp h2)
    (hcont.tendsto.comp hj) ?_ ?_
  · filter_upwards [hs.eventually_gt_atTop (c + 1)] with i hi
    exact le_prod_one_sub_div hc hi (j i)
  · filter_upwards [hs.eventually_gt_atTop (c + 1)] with i hi
    exact (prod_one_sub_div_le hc (by linarith) (by linarith) (j i)).2

end Product

section Visits

variable {E : Type u} {A : Set E} {n : ℕ}

 
noncomputable def visitTime (A : Set E) (n : ℕ) (p : ℕ → E) : ℕ∞ :=
  ⨅ (i : ℕ) (_ : p i ∈ A), ((n + i + 1 : ℕ) : ℕ∞)

theorem lt_visitTime_iff {p : ℕ → E} {j : ℕ} :
    ((n + j : ℕ) : ℕ∞) < visitTime A n p ↔ ∀ i < j, p i ∉ A := by
  rw [← ENat.add_one_le_iff (ENat.natCast_ne_top _), visitTime, le_iInf₂_iff]
  constructor
  · intro h i hi hp
    have h1 := h i hp
    have h2 : n + j + 1 ≤ n + i + 1 := by exact_mod_cast h1
    omega
  · intro h i hp
    have h1 : j ≤ i := not_lt.1 fun hi => h i hi hp
    exact_mod_cast (by omega : n + j + 1 ≤ n + i + 1)

 
theorem ofReal_lt_visitTime_iff {p : ℕ → E} {t : ℝ} (ht : 1 ≤ t) :
    ENNReal.ofReal (t * n) < (visitTime A n p : ℝ≥0∞) ↔ ∀ i < ⌊t * n⌋₊ - n, p i ∉ A := by
  have h0 : 0 ≤ t * n := by positivity
  have h1 : n ≤ ⌊t * n⌋₊ := Nat.le_floor (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith)
  rw [← lt_visitTime_iff (n := n), Nat.add_sub_cancel' h1]
  rcases eq_or_ne (visitTime A n p) ⊤ with h | h
  · rw [h]
    simp
  · lift visitTime A n p to ℕ using h with m
    rw [ENat.toENNReal_coe, Nat.cast_lt, ← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff',
      Nat.floor_lt h0]
    exact ⟨fun h => h.1, fun h => ⟨h, h0.trans_lt h⟩⟩

variable [DecidablePred (· ∈ A)] {x : Fin n → E}

theorem hitCount_joinedHistory_of_forall {p : ℕ → E} {K : ℕ} (h : ∀ i < K, p i ∉ A) :
    hitCount A (joinedHistory x K p) = hitCount A x := by
  induction K with
  | zero => rw [joinedHistory_zero]
  | succ K ih =>
    rw [joinedHistory_succ]
    refine (hitCount_snoc A _ _).trans ?_
    rw [ih fun i hi => h i (hi.trans K.lt_succ_self), ite_eq_right (h K K.lt_succ_self), add_zero]

theorem hitCount_joinedHistory_mono (p : ℕ → E) :
    Monotone fun K => hitCount A (joinedHistory x K p) := by
  refine monotone_nat_of_le_succ fun K => ?_
  rw [joinedHistory_succ]
  exact (Nat.le_add_right _ _).trans (hitCount_snoc A _ _).ge

theorem lt_hitCount_joinedHistory {p : ℕ → E} {i K : ℕ} (hi : i < K) (hp : p i ∈ A) :
    hitCount A x < hitCount A (joinedHistory x K p) := by
  have h0 : hitCount A x ≤ hitCount A (joinedHistory x i p) := by
    have h1 := hitCount_joinedHistory_mono (A := A) (x := x) p (Nat.zero_le i)
    simp only [joinedHistory_zero] at h1
    exact h1
  have h2 : hitCount A (joinedHistory x (i + 1) p) = hitCount A (joinedHistory x i p) + 1 := by
    rw [joinedHistory_succ]
    refine (hitCount_snoc A _ _).trans ?_
    rw [ite_eq_left hp]
  have h3 := hitCount_joinedHistory_mono (A := A) (x := x) p (Nat.succ_le_of_lt hi)
  exact lt_of_lt_of_le (Nat.lt_succ_of_le h0) (h2.ge.trans h3)

end Visits

namespace HarmonicRule

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {A : Set E} [DecidablePred (· ∈ A)]
  (hA : MeasurableSet A) {k n : ℕ} {x : Fin n → E}

omit [StandardBorelSpace E] [Nonempty E] [DecidablePred (· ∈ A)] in
include hA in
theorem measurableSet_avoids (j : ℕ) : MeasurableSet {p : ℕ → E | ∀ i < j, p i ∉ A} := by
  have h1 : {p : ℕ → E | ∀ i < j, p i ∉ A} = ⋂ (i : ℕ) (_ : i < j), {p | p i ∉ A} := by
    ext p
    simp
  rw [h1]
  have h2 (i : ℕ) : MeasurableSet ((fun p : ℕ → E => p i) ⁻¹' Aᶜ) :=
    measurable_pi_apply i hA.compl
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => h2 i

 
theorem real_avoids (hx : hitCount A x < k) (j : ℕ) :
    (continuation ((triggerRule Q₀ ha hA k).future n) x).real {p | ∀ i < j, p i ∉ A} =
      ∏ m ∈ Finset.range j, (1 - (a * Q₀.real A + hitCount A x) / (a + n + m)) := by
  classical
  set T := triggerRule Q₀ ha hA k with hT
  set Ψ : ∀ j, History (Fin n → E) E j → ℝ := fun j w => if ∀ i : Fin j, w.2 i ∉ A then 1 else 0
    with hΨdef
  have hm (j : ℕ) : Measurable (Ψ j) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have h1 : {w : History (Fin n → E) E j | ∀ i : Fin j, w.2 i ∉ A} =
        ⋂ i : Fin j, {w | w.2 i ∉ A} := by
      ext w
      simp
    rw [h1]
    have h2 (i : Fin j) : MeasurableSet ((fun w : History (Fin n → E) E j => w.2 i) ⁻¹' Aᶜ) :=
      ((measurable_pi_apply i).comp measurable_snd) hA.compl
    exact MeasurableSet.iInter h2
  have hb (j : ℕ) (w : History (Fin n → E) E j) : |Ψ j w| ≤ 1 := by
    simp only [hΨdef]
    split_ifs <;> simp
  have hreal (j : ℕ) : (continuation (T.future n) x).real {p | ∀ i < j, p i ∉ A} =
      ∫ p, Ψ j (withStart x j p) ∂(continuation (T.future n) x) := by
    rw [← integral_indicator_one (measurableSet_avoids hA j)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have h1 : (∀ i : Fin j, (withStart x j p).2 i ∉ A) ↔ ∀ i < j, p i ∉ A :=
      ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩
    by_cases h : ∀ i < j, p i ∉ A
    · rw [indicator_of_mem h]
      simp only [hΨdef, h1]
      rw [ite_eq_left h]
      rfl
    · rw [indicator_of_notMem h]
      simp only [hΨdef, h1]
      rw [ite_eq_right h]
  induction j with
  | zero =>
    rw [Finset.prod_range_zero]
    simp
  | succ j ih =>
    rw [hreal, integral_withStart_succ (T.future n) x j (hm (j + 1)) (hb (j + 1)),
      Finset.prod_range_succ, ← ih, hreal, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hS : (T.future n j) (withStart x j p) = T.opinion (n + j) (joinedHistory x j p) := rfl
    have hsplit (y : E) : Ψ (j + 1) (append (withStart x j p, y)) =
        Ψ j (withStart x j p) * Aᶜ.indicator 1 y := by
      have h1 : (∀ i : Fin (j + 1), (append (withStart x j p, y)).2 i ∉ A) ↔
          (∀ i : Fin j, (withStart x j p).2 i ∉ A) ∧ y ∉ A := by
        rw [Fin.forall_fin_succ']
        refine and_congr (forall_congr' fun i => ?_) ?_
        · simp [append]
        · simp [append]
      simp only [hΨdef, h1]
      by_cases h2 : ∀ i : Fin j, (withStart x j p).2 i ∉ A <;> by_cases h3 : y ∈ A <;>
        simp [h2, h3]
    simp only [hsplit]
    rw [integral_const_mul, integral_indicator_one hA.compl, hS]
    by_cases h : ∀ i < j, p i ∉ A
    · have := T.markov_opinion (n + j)
      have h1 := hitCount_joinedHistory_of_forall (x := x) h
      rw [probReal_compl_eq_one_sub hA, hT, triggerRule_real Q₀ ha hA (h1.trans_lt hx), h1]
      push_cast
      rw [add_assoc]
    · have h1 : Ψ j (withStart x j p) = 0 := by
        simp only [hΨdef]
        rw [ite_eq_right]
        exact fun h2 => h fun i hi => h2 ⟨i, hi⟩
      rw [h1, zero_mul, zero_mul]



theorem real_lt_visitTime (hx : hitCount A x < k) (j : ℕ) :
    (continuation ((triggerRule Q₀ ha hA k).future n) x).real
        {p | ((n + j : ℕ) : ℕ∞) < visitTime A n p} =
      ∏ m ∈ Finset.range j, (1 - (a * Q₀.real A + hitCount A x) / (a + n + m)) := by
  simp only [lt_visitTime_iff]
  exact real_avoids Q₀ ha hA hx j



theorem tendsto_real_visitTime {l : Filter (Σ n, Fin n → E)}
    (hN : Tendsto (fun p : Σ n, Fin n → E => p.1) l atTop) {i : ℕ} (hik : i < k)
    (hi : ∀ᶠ p : Σ n, Fin n → E in l, hitCount A p.2 = i) {t : ℝ} (ht : 1 ≤ t) :
    Tendsto (fun p : Σ n, Fin n → E =>
      (continuation ((triggerRule Q₀ ha hA k).future p.1) p.2).real
        {ω | ENNReal.ofReal (t * p.1) < (visitTime A p.1 ω : ℝ≥0∞)}) l
      (𝓝 (t ^ (-(a * Q₀.real A + i)))) := by
  have ht0 : 0 < t := one_pos.trans_le ht
  have hs : Tendsto (fun p : Σ n, Fin n → E => a + (p.1 : ℝ)) l atTop :=
    tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.comp hN)
  have hj : Tendsto (fun p : Σ n, Fin n → E =>
      ((a + p.1) + (⌊t * p.1⌋₊ - p.1 : ℕ)) / (a + p.1)) l (𝓝 t) := by
    have h1 : Tendsto (fun n : ℕ => (a + ⌊t * n⌋₊) / (a + n)) atTop (𝓝 t) := by
      have h2 : Tendsto (fun n : ℕ => (⌊t * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 t) :=
        (tendsto_nat_floor_mul_div_atTop ht0.le).comp tendsto_natCast_atTop_atTop
      have h3 : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h4 := (h3.add h2).div (h3.add_const 1) (by norm_num)
      rw [zero_add, zero_add, div_one] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp only [Pi.div_apply]
      rw [← add_div, div_add_one hn0, div_div_div_cancel_right₀ hn0]
    refine (h1.comp hN).congr fun p => ?_
    have h5 : p.1 ≤ ⌊t * p.1⌋₊ := Nat.le_floor (by
      have : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
      nlinarith)
    simp only [Function.comp_apply]
    rw [Nat.cast_sub h5]
    congr 1
    ring
  refine (tendsto_prod_one_sub_div (by positivity) hs ht0 hj).congr' ?_
  filter_upwards [hi] with p hp
  have h1 := real_avoids Q₀ ha hA (hp.trans_lt hik) (⌊t * p.1⌋₊ - p.1)
  rw [hp] at h1
  simp only [ofReal_lt_visitTime_iff ht]
  exact h1.symm

 
theorem ae_exists_visit (hx : hitCount A x < k) (hη : 0 < a * Q₀.real A + hitCount A x) :
    ∀ᵐ p ∂(continuation ((triggerRule Q₀ ha hA k).future n) x), ∃ i, p i ∈ A := by
  have hs : 0 < a + n := by positivity
  have hcs : a * Q₀.real A + hitCount A x ≤ a + n := by
    have h1 : Q₀.real A ≤ 1 := measureReal_le_one
    have h2 : (hitCount A x : ℝ) ≤ n := by exact_mod_cast hitCount_le x
    nlinarith
  have h1 : Tendsto (fun j : ℕ => ((a + n + j) / (a + n)) ^ (-(a * Q₀.real A + hitCount A x)))
      atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop hη).comp ?_
    exact (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).atTop_div_const hs
  have h2 (j : ℕ) : (continuation ((triggerRule Q₀ ha hA k).future n) x).real
      {p | ∀ i, p i ∉ A} ≤ ((a + n + j) / (a + n)) ^ (-(a * Q₀.real A + hitCount A x)) := by
    have h3 : {p : ℕ → E | ∀ i, p i ∉ A} ⊆ {p | ∀ i < j, p i ∉ A} := fun p hp i _ => hp i
    refine (measureReal_mono h3).trans ?_
    rw [real_avoids Q₀ ha hA hx]
    exact (prod_one_sub_div_le hη.le hs hcs j).2
  have h3 : (continuation ((triggerRule Q₀ ha hA k).future n) x).real {p | ∀ i, p i ∉ A} = 0 :=
    le_antisymm (ge_of_tendsto' h1 h2) measureReal_nonneg
  rw [ae_iff]
  rw [measureReal_eq_zero_iff] at h3
  simpa using h3

end HarmonicRule

end CovarianceLoss.GaussianInterval
