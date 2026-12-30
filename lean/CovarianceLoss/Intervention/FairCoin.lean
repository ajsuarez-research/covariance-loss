import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Probability.ProductMeasure









namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

 
theorem inv_sqrt_le_centralBinom {k : ℕ} (hk : 1 ≤ k) :
    (√(4 * k))⁻¹ ≤ (Nat.centralBinom k : ℝ) / 4 ^ k := by
  have h : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) ≤ 4 * k * ((Nat.centralBinom k : ℝ) / 4 ^ k) ^ 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num [Nat.centralBinom]
    | succ k hk ih =>
      have h1 : ((k : ℝ) + 1) * Nat.centralBinom (k + 1) =
          2 * (2 * k + 1) * Nat.centralBinom k := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ k
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      set c := (Nat.centralBinom k : ℝ) / 4 ^ k with hc
      have h2 : (Nat.centralBinom (k + 1) : ℝ) / 4 ^ (k + 1) = c * (2 * k + 1) / (2 * (k + 1)) := by
        rw [hc, pow_succ]
        field_simp
        linarith
      have h3 : 4 * ((k + 1 : ℕ) : ℝ) * (c * (2 * k + 1) / (2 * (k + 1))) ^ 2 =
          4 * k * c ^ 2 * ((2 * k + 1) ^ 2 / (4 * k * (k + 1))) := by
        push_cast
        field_simp
        ring
      have h4 : (1 : ℝ) ≤ (2 * k + 1) ^ 2 / (4 * k * (k + 1)) := by
        rw [one_le_div (by positivity)]
        nlinarith
      rw [h2, h3]
      nlinarith [mul_le_mul ih h4 zero_le_one (by positivity)]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (0 : ℝ) < √(4 * k) := Real.sqrt_pos.2 (by positivity)
  rw [inv_le_iff_one_le_mul₀' h1]
  have h2 : 0 ≤ √(4 * k) * ((Nat.centralBinom k : ℝ) / 4 ^ k) := by positivity
  refine le_of_sq_le_sq ?_ h2
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
  exact h k hk

 
noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true

instance : IsProbabilityMeasure fairCoin := by
  refine ⟨?_⟩
  simp [fairCoin, ENNReal.inv_two_add_inv_two]

theorem map_not_fairCoin : fairCoin.map (!·) = fairCoin := by
  have hm : Measurable fun b : Bool => !b := measurable_of_countable _
  rw [fairCoin, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hm, Measure.map_dirac' hm]
  · exact add_comm _ _
  · exact hm.aemeasurable
  · exact hm.aemeasurable

 
def coinValue (b : Bool) : ℝ :=
  if b then 1 else 0

theorem coinValue_not (b : Bool) : coinValue (!b) = 1 - coinValue b := by
  cases b <;> simp [coinValue]

theorem abs_coinValue_le (b : Bool) : |coinValue b| ≤ 1 := by
  cases b <;> simp [coinValue]

theorem integral_coinValue : ∫ b, coinValue b ∂fairCoin = 1 / 2 := by
  have h (b : Bool) : Integrable coinValue ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
    Integrable.of_finite.smul_measure (by simp)
  rw [fairCoin, integral_add_measure (h _) (h _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num [coinValue]

 
noncomputable abbrev coinLaw : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => fairCoin

 
def flipCoins (A : Finset ℕ) (ω : ℕ → Bool) (i : ℕ) : Bool :=
  if i ∈ A then !(ω i) else ω i

theorem flipCoins_of_mem {A : Finset ℕ} {i : ℕ} (hi : i ∈ A) (ω : ℕ → Bool) :
    flipCoins A ω i = !(ω i) :=
  ite_eq_left hi

theorem flipCoins_of_notMem {A : Finset ℕ} {i : ℕ} (hi : i ∉ A) (ω : ℕ → Bool) :
    flipCoins A ω i = ω i :=
  ite_eq_right hi

 
theorem measurePreserving_flipCoins (A : Finset ℕ) :
    MeasurePreserving (flipCoins A) coinLaw coinLaw := by
  have hm (i : ℕ) : Measurable fun b : Bool => if i ∈ A then !b else b := measurable_of_countable _
  have hm' (i : ℕ) : Measurable fun ω : ℕ → Bool => flipCoins A ω i :=
    (hm i).comp (measurable_pi_apply (X := fun _ : ℕ => Bool) i)
  refine ⟨Measurable.of_eval hm', ?_⟩
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => fairCoin)
    (f := fun i b => if i ∈ A then !b else b) hm
  refine h.trans ?_
  congr 1
  funext i
  by_cases hi : i ∈ A
  · simp only [hi, ite_true]
    exact map_not_fairCoin
  · simp only [hi, ite_false]
    exact Measure.map_id

 
theorem integral_flipCoins (A : Finset ℕ) {g : (ℕ → Bool) → ℝ}
    (hg : AEStronglyMeasurable g coinLaw) :
    ∫ ω, g (flipCoins A ω) ∂coinLaw = ∫ ω, g ω ∂coinLaw := by
  have h := measurePreserving_flipCoins A
  rw [← h.map_eq] at hg
  have h1 := integral_map h.measurable.aemeasurable hg
  rw [h.map_eq] at h1
  exact h1.symm

 
noncomputable def coinSum (A : Finset ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ i ∈ A, (coinValue (ω i) - 1 / 2)

 
def coinCount (A : Finset ℕ) (ω : ℕ → Bool) : ℕ :=
  #{i ∈ A | ω i = true}

theorem coinSum_eq (A : Finset ℕ) (ω : ℕ → Bool) : coinSum A ω = coinCount A ω - (#A : ℝ) / 2 := by
  rw [coinSum, sum_sub_distrib, sum_const, nsmul_eq_mul, coinCount, card_filter]
  push_cast
  simp only [coinValue]
  ring

theorem coinSum_insert {A : Finset ℕ} {j : ℕ} (hj : j ∉ A) (ω : ℕ → Bool) :
    coinSum (insert j A) ω = coinValue (ω j) - 1 / 2 + coinSum A ω :=
  sum_insert hj

theorem coinCount_insert {A : Finset ℕ} {j : ℕ} (hj : j ∉ A) (ω : ℕ → Bool) :
    coinCount (insert j A) ω = coinCount A ω + if ω j = true then 1 else 0 := by
  rw [coinCount, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem fun h1 => hj (mem_of_mem_filter _ h1), coinCount]
  · rw [coinCount, add_zero]

 
theorem coinSum_flipCoins (A : Finset ℕ) (ω : ℕ → Bool) :
    coinSum A (flipCoins A ω) = -coinSum A ω := by
  rw [coinSum, coinSum, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [flipCoins_of_mem hi, coinValue_not]
  ring

theorem coinSum_flipCoins_of_disjoint {A : Finset ℕ} {j : ℕ} (hj : j ∉ A) (ω : ℕ → Bool) :
    coinSum A (flipCoins {j} ω) = coinSum A ω := by
  refine sum_congr rfl fun i hi => ?_
  rw [flipCoins_of_notMem]
  rw [mem_singleton]
  rintro rfl
  exact hj hi

theorem coinCount_flipCoins_of_disjoint {A : Finset ℕ} {j : ℕ} (hj : j ∉ A) (ω : ℕ → Bool) :
    coinCount A (flipCoins {j} ω) = coinCount A ω := by
  refine congrArg card (filter_congr fun i hi => ?_)
  rw [flipCoins_of_notMem]
  rw [mem_singleton]
  rintro rfl
  exact hj hi

theorem measurable_coinValue_eval (i : ℕ) : Measurable fun ω : ℕ → Bool => coinValue (ω i) :=
  (measurable_of_countable coinValue).comp (measurable_pi_apply i)

theorem measurable_coinSum (A : Finset ℕ) : Measurable (coinSum A) :=
  Finset.measurable_fun_sum _ fun i _ => (measurable_coinValue_eval i).sub_const _

theorem measurable_coinCount (A : Finset ℕ) : Measurable (coinCount A) := by
  have h (ω : ℕ → Bool) : coinCount A ω = ∑ i ∈ A, if ω i = true then 1 else 0 := card_filter _ _
  rw [funext h]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_of_countable fun b : Bool => if b = true then 1 else 0).comp (measurable_pi_apply i)

theorem abs_coinSum_le (A : Finset ℕ) (ω : ℕ → Bool) : |coinSum A ω| ≤ #A := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : ℕ) : |coinValue (ω i) - 1 / 2| ≤ 1 := by
    cases ω i <;> norm_num [coinValue, abs_le]
  simpa using sum_le_sum fun i (_ : i ∈ A) => h i

theorem integrable_abs_coinSum (A : Finset ℕ) : Integrable (fun ω => |coinSum A ω|) coinLaw :=
  Integrable.of_bound (measurable_coinSum A).norm.aestronglyMeasurable #A (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_coinSum_le A ω)

 
theorem measureReal_coinCount (A : Finset ℕ) (k : ℕ) :
    coinLaw.real {ω | coinCount A ω = k} = (#A).choose k / 2 ^ #A := by
  induction A using Finset.induction_on generalizing k with
  | empty =>
    rcases k with _ | k
    · simp [coinCount]
    · simp [coinCount]
  | insert j A hj ih =>
    have hs (B : Finset ℕ) (l : ℕ) : MeasurableSet {ω | coinCount B ω = l} :=
      measurable_coinCount B (measurableSet_singleton l)
    have hi (B : Finset ℕ) (l : ℕ) : coinLaw.real {ω | coinCount B ω = l} =
        ∫ ω, (if coinCount B ω = l then 1 else 0 : ℝ) ∂coinLaw := by
      rw [← integral_indicator_one (hs B l)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp [Set.indicator_apply]
    have hm (B : Finset ℕ) (l : ℕ) :
        Integrable (fun ω => (if coinCount B ω = l then 1 else 0 : ℝ)) coinLaw := by
      refine Integrable.of_bound (Measurable.ite (hs B l) measurable_const
        measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
      split_ifs <;> simp
    have hm1 : Integrable (fun ω => (if coinCount A ω + 1 = k then 1 else 0 : ℝ)) coinLaw := by
      refine Integrable.of_bound (Measurable.ite (measurable_coinCount A
        (measurableSet_eq_fun (measurable_id.add_const 1) measurable_const)) measurable_const
        measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
      split_ifs <;> simp
    have h1 : ∫ ω, (if coinCount (insert j A) (flipCoins {j} ω) = k then 1 else 0 : ℝ) ∂coinLaw =
        ∫ ω, (if coinCount (insert j A) ω = k then 1 else 0 : ℝ) ∂coinLaw :=
      integral_flipCoins {j} (hm _ k).aestronglyMeasurable
    have hm2 : Integrable (fun ω =>
        (if coinCount (insert j A) (flipCoins {j} ω) = k then 1 else 0 : ℝ)) coinLaw :=
      (measurePreserving_flipCoins {j}).integrable_comp_of_integrable (hm (insert j A) k)
    have h2 (ω : ℕ → Bool) : (if coinCount (insert j A) ω = k then 1 else 0 : ℝ) +
        (if coinCount (insert j A) (flipCoins {j} ω) = k then 1 else 0) =
          (if coinCount A ω = k then 1 else 0) + if coinCount A ω + 1 = k then 1 else 0 := by
      rw [coinCount_insert hj, coinCount_insert hj, coinCount_flipCoins_of_disjoint hj,
        flipCoins_of_mem (mem_singleton_self j)]
      cases ω j <;> simp [add_comm]
    have h3 : 2 * coinLaw.real {ω | coinCount (insert j A) ω = k} =
        ∫ ω, (if coinCount A ω = k then 1 else 0 : ℝ) ∂coinLaw +
          ∫ ω, (if coinCount A ω + 1 = k then 1 else 0 : ℝ) ∂coinLaw := by
      rw [← integral_add (hm A k) hm1, ← integral_congr_ae (ae_of_all _ h2),
        integral_add (hm _ k) hm2, h1, hi]
      ring
    have h4 : ∫ ω, (if coinCount A ω = k then 1 else 0 : ℝ) ∂coinLaw =
        (#A).choose k / 2 ^ #A := by
      rw [← hi, ih]
    rw [card_insert_of_notMem hj]
    rcases k with _ | k
    · have h5 : ∫ ω, (if coinCount A ω + 1 = 0 then 1 else 0 : ℝ) ∂coinLaw = 0 := by simp
      rw [h4, h5] at h3
      rw [pow_succ]
      simp only [Nat.choose_zero_right] at h3 ⊢
      field_simp at h3 ⊢
      linarith
    · have h5 : ∫ ω, (if coinCount A ω + 1 = k + 1 then 1 else 0 : ℝ) ∂coinLaw =
          (#A).choose k / 2 ^ #A := by
        simp only [Nat.add_right_cancel_iff]
        rw [← hi, ih]
      rw [h4, h5] at h3
      rw [pow_succ, Nat.choose_succ_succ]
      push_cast
      field_simp at h3 ⊢
      linarith

 
theorem integral_abs_coinSum_insert {A : Finset ℕ} {j : ℕ} (hj : j ∉ A) :
    ∫ ω, |coinSum (insert j A) ω| ∂coinLaw =
      ∫ ω, |coinSum A ω| ∂coinLaw + coinLaw.real {ω | 2 * coinCount A ω = #A} / 2 := by
  have hs : MeasurableSet {ω | 2 * coinCount A ω = #A} :=
    measurableSet_eq_fun ((measurable_coinCount A).const_mul 2) measurable_const
  have hi : Integrable (fun ω => (if 2 * coinCount A ω = #A then 1 else 0 : ℝ)) coinLaw := by
    refine Integrable.of_bound (Measurable.ite hs measurable_const
      measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    split_ifs <;> simp
  have h0 : coinLaw.real {ω | 2 * coinCount A ω = #A} =
      ∫ ω, (if 2 * coinCount A ω = #A then 1 else 0 : ℝ) ∂coinLaw := by
    rw [← integral_indicator_one hs]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [Set.indicator_apply]
  have h1 : ∫ ω, |coinSum (insert j A) (flipCoins {j} ω)| ∂coinLaw =
      ∫ ω, |coinSum (insert j A) ω| ∂coinLaw :=
    integral_flipCoins {j} (integrable_abs_coinSum _).aestronglyMeasurable
  have hi1 : Integrable (fun ω => |coinSum (insert j A) (flipCoins {j} ω)|) coinLaw :=
    (measurePreserving_flipCoins {j}).integrable_comp_of_integrable (integrable_abs_coinSum _)
  have h2 (ω : ℕ → Bool) : |coinSum (insert j A) ω| + |coinSum (insert j A) (flipCoins {j} ω)| =
      2 * |coinSum A ω| + if 2 * coinCount A ω = #A then 1 else 0 := by
    have h3 : |coinSum (insert j A) ω| + |coinSum (insert j A) (flipCoins {j} ω)| =
        |coinSum A ω + 1 / 2| + |coinSum A ω - 1 / 2| := by
      rw [coinSum_insert hj, coinSum_insert hj, coinSum_flipCoins_of_disjoint hj,
        flipCoins_of_mem (mem_singleton_self j), coinValue_not]
      cases ω j
      · rw [add_comm]
        congr 2 <;> (simp only [coinValue]; norm_num; ring)
      · congr 2 <;> (simp only [coinValue]; norm_num; ring)
    rw [h3, coinSum_eq]
    split_ifs with h
    · have h4 : (coinCount A ω : ℝ) = (#A : ℝ) / 2 := by
        rw [← h]
        push_cast
        ring
      rw [h4]
      norm_num
    · rcases lt_or_gt_of_ne h with h4 | h4
      · have h5 : 2 * (coinCount A ω : ℝ) + 1 ≤ #A := by exact_mod_cast h4
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
      · have h5 : (#A : ℝ) + 1 ≤ 2 * coinCount A ω := by exact_mod_cast h4
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
  have h3 : 2 * ∫ ω, |coinSum (insert j A) ω| ∂coinLaw =
      2 * ∫ ω, |coinSum A ω| ∂coinLaw + coinLaw.real {ω | 2 * coinCount A ω = #A} := by
    have h4 := integral_congr_ae (ae_of_all coinLaw h2)
    rw [integral_add (integrable_abs_coinSum _) hi1, h1,
      integral_add ((integrable_abs_coinSum A).const_mul 2) hi, integral_const_mul, ← h0] at h4
    linarith
  linarith

 
theorem measureReal_half (A : Finset ℕ) : coinLaw.real {ω | 2 * coinCount A ω = #A} =
    if Even #A then (Nat.centralBinom (#A / 2) : ℝ) / 4 ^ (#A / 2) else 0 := by
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    have h1 : {ω | 2 * coinCount A ω = #A} = {ω | coinCount A ω = k} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      omega
    have h2 : #A / 2 = k := by omega
    rw [h1, measureReal_coinCount, h2, Nat.centralBinom, hk, ← two_mul, pow_mul]
    norm_num
  · have h1 : {ω | 2 * coinCount A ω = #A} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h2 => h (even_iff_two_dvd.2 ⟨_, h2.symm⟩)
    rw [h1, measureReal_empty]

 
theorem integral_abs_coinSum_eq (A : Finset ℕ) : ∫ ω, |coinSum A ω| ∂coinLaw =
    (#A : ℝ) / 2 * ((Nat.centralBinom (#A / 2) : ℝ) / 4 ^ (#A / 2)) := by
  induction A using Finset.induction_on with
  | empty => simp [coinSum]
  | insert j A hj ih =>
    rw [integral_abs_coinSum_insert hj, ih, measureReal_half, card_insert_of_notMem hj]
    rcases Nat.even_or_odd' #A with ⟨k, hk | hk⟩
    · have h1 : #A / 2 = k := by omega
      have h2 : (#A + 1) / 2 = k := by omega
      rw [ite_eq_left (even_iff_two_dvd.2 ⟨k, hk⟩), h1, h2]
      push_cast
      ring
    · have h1 : #A / 2 = k := by omega
      have h2 : (#A + 1) / 2 = k + 1 := by omega
      have h3 : ¬ Even #A := by
        rw [Nat.not_even_iff_odd]
        exact ⟨k, hk⟩
      have h4 : ((k : ℝ) + 1) * Nat.centralBinom (k + 1) =
          2 * (2 * k + 1) * Nat.centralBinom k := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ k
      rw [ite_eq_right h3, h1, h2, hk, pow_succ]
      push_cast
      field_simp
      linarith



theorem integral_abs_coinSum (A : Finset ℕ) : ∫ ω, |coinSum A ω| ∂coinLaw =
    #A * (2 ^ #A)⁻¹ * (#A - 1).choose ((#A - 1) / 2) := by
  rw [integral_abs_coinSum_eq]
  rcases Nat.even_or_odd' #A with ⟨k, hk | hk⟩
  · rcases k with _ | k
    · simp [hk]
    · have h1 : #A / 2 = k + 1 := by omega
      have h2 : #A - 1 = 2 * k + 1 := by omega
      have h3 : (#A - 1) / 2 = k := by omega
      have h4 : (Nat.centralBinom (k + 1) : ℝ) = 2 * (2 * k + 1).choose k := by
        have h5 : Nat.centralBinom (k + 1) = 2 * (2 * k + 1).choose k := by
          rw [Nat.centralBinom, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.choose_succ_succ,
            Nat.choose_symm_half]
          ring
        exact_mod_cast h5
      rw [h1, h3, h2, h4, hk, pow_mul]
      push_cast
      field_simp
      norm_num
  · have h1 : #A / 2 = k := by omega
    have h2 : #A - 1 = 2 * k := by omega
    have h3 : (#A - 1) / 2 = k := by omega
    rw [h1, h3, h2, hk, Nat.centralBinom, pow_succ, pow_mul]
    push_cast
    field_simp
    norm_num

 
theorem sqrt_le_integral_abs_coinSum (A : Finset ℕ) :
    (2 * √2)⁻¹ * √(#A : ℝ) ≤ ∫ ω, |coinSum A ω| ∂coinLaw := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hkey (k : ℕ) : √((k : ℝ) + 1) / 2 ≤
      ((k : ℝ) + 1) * ((Nat.centralBinom (k + 1) : ℝ) / 4 ^ (k + 1)) := by
    have h3 := inv_sqrt_le_centralBinom (Nat.le_add_left 1 k)
    have h4 : √(4 * ((k + 1 : ℕ) : ℝ)) = 2 * √((k : ℝ) + 1) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      push_cast
      ring
    have h5 : (0 : ℝ) < √((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h6 : √((k : ℝ) + 1) * √((k : ℝ) + 1) = k + 1 := Real.mul_self_sqrt (by positivity)
    rw [h4] at h3
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by positivity))
    field_simp
    linarith
  have hscale (x : ℝ) : (2 * √2)⁻¹ * √(2 * x) = √x / 2 := by
    rw [Real.sqrt_mul (by norm_num)]
    field_simp
  rw [integral_abs_coinSum_eq]
  rcases Nat.even_or_odd' #A with ⟨k, hk | hk⟩
  · rcases k with _ | k
    · simp [hk]
    · have h1 : #A / 2 = k + 1 := by omega
      have h3 : (#A : ℝ) = 2 * ((k : ℝ) + 1) := by
        rw [hk]
        push_cast
        ring
      rw [h1, h3, hscale]
      refine (hkey k).trans_eq ?_
      ring
  · have h1 : #A / 2 = k := by omega
    have h3 : (#A : ℝ) = 2 * k + 1 := by
      rw [hk]
      push_cast
      ring
    have h4 : ((k : ℝ) + 1) * Nat.centralBinom (k + 1) = 2 * (2 * k + 1) * Nat.centralBinom k := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have h5 : (#A : ℝ) / 2 * ((Nat.centralBinom k : ℝ) / 4 ^ k) =
        ((k : ℝ) + 1) * ((Nat.centralBinom (k + 1) : ℝ) / 4 ^ (k + 1)) := by
      rw [h3, pow_succ]
      field_simp
      linarith
    rw [h1, h5]
    refine le_trans ?_ (hkey k)
    rw [← hscale, h3]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)

end CovarianceLoss.Intervention
