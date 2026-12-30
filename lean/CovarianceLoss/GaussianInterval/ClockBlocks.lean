import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order













namespace CovarianceLoss.GaussianInterval

open Finset

 
noncomputable def inBlock (η : ℝ) (j : ℕ) : ℝ → ℝ :=
  (Set.Ico (j * η) ((j + 1) * η)).indicator fun _ => 1

theorem measurable_inBlock (η : ℝ) (j : ℕ) : Measurable (inBlock η j) :=
  measurable_const.indicator measurableSet_Ico

variable {η : ℝ} {j : ℕ} {x : ℝ}

theorem inBlock_of_mem (h1 : j * η ≤ x) (h2 : x < (j + 1) * η) : inBlock η j x = 1 :=
  Set.indicator_of_mem (s := Set.Ico (j * η) ((j + 1) * η)) ⟨h1, h2⟩ _

theorem inBlock_of_lt (h : x < j * η) : inBlock η j x = 0 :=
  Set.indicator_of_notMem (s := Set.Ico (j * η) ((j + 1) * η))
    (fun h1 => absurd h1.1 (not_le.2 h)) _

theorem inBlock_of_le (h : (j + 1) * η ≤ x) : inBlock η j x = 0 :=
  Set.indicator_of_notMem (s := Set.Ico (j * η) ((j + 1) * η))
    (fun h1 => absurd h1.2 (not_lt.2 h)) _

theorem inBlock_nonneg : 0 ≤ inBlock η j x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

theorem inBlock_le_one : inBlock η j x ≤ 1 :=
  Set.indicator_le_self' (s := Set.Ico (j * η) ((j + 1) * η)) (f := fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) x

theorem abs_inBlock_le_one : |inBlock η j x| ≤ 1 := by
  rw [abs_of_nonneg inBlock_nonneg]
  exact inBlock_le_one

theorem inBlock_sq : inBlock η j x ^ 2 = inBlock η j x := by
  rcases lt_or_ge x (j * η) with h | h
  · rw [inBlock_of_lt h, zero_pow two_ne_zero]
  · rcases lt_or_ge x ((j + 1) * η) with h1 | h1
    · rw [inBlock_of_mem h h1, one_pow]
    · rw [inBlock_of_le h1, zero_pow two_ne_zero]

 
theorem inBlock_floor (hη : 0 < η) (hx : 0 ≤ x) : inBlock η ⌊x / η⌋₊ x = 1 := by
  have h1 := Nat.floor_le (div_nonneg hx hη.le)
  have h2 := Nat.lt_floor_add_one (x / η)
  exact inBlock_of_mem ((le_div_iff₀ hη).1 h1) ((div_lt_iff₀ hη).1 h2)

 
theorem inBlock_eq_zero_of_ne (hη : 0 < η) {l : ℕ} (h : inBlock η l x = 1) (hj : j ≠ l) :
    inBlock η j x = 0 := by
  have h1 : l * η ≤ x := by
    by_contra h2
    rw [inBlock_of_lt (not_le.1 h2)] at h
    exact zero_ne_one h
  have h2 : x < (l + 1) * η := by
    by_contra h2
    rw [inBlock_of_le (not_lt.1 h2)] at h
    exact zero_ne_one h
  rcases lt_or_gt_of_ne hj with h3 | h3
  · refine inBlock_of_le (le_trans ?_ h1)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h3) hη.le
  · refine inBlock_of_lt (h2.trans_le ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h3) hη.le

 
theorem sum_inBlock (hη : 0 < η) (hx : 0 ≤ x) {N : ℕ} (hN : x < N * η) :
    ∑ i ∈ range N, inBlock η i x = 1 := by
  have h1 : ⌊x / η⌋₊ < N :=
    (Nat.floor_lt (div_nonneg hx hη.le)).2 ((div_lt_iff₀ hη).2 hN)
  rw [sum_eq_single_of_mem _ (mem_range.2 h1) fun i _ hi =>
    inBlock_eq_zero_of_ne hη (inBlock_floor hη hx) hi, inBlock_floor hη hx]

 
theorem sq_sum_inBlock (hη : 0 < η) (hx : 0 ≤ x) {N : ℕ} (θ : Fin N → ℝ) :
    (∑ i, θ i * inBlock η i x) ^ 2 = ∑ i, θ i ^ 2 * inBlock η i x := by
  by_cases h : ∃ l : Fin N, inBlock η l x = 1
  · obtain ⟨l, hl⟩ := h
    have h1 (i : Fin N) (hi : i ≠ l) : inBlock η i x = 0 :=
      inBlock_eq_zero_of_ne hη hl fun h2 => hi (Fin.ext h2)
    rw [Fintype.sum_eq_single l fun i hi => by rw [h1 i hi, mul_zero],
      Fintype.sum_eq_single l fun i hi => by rw [h1 i hi, mul_zero], hl, mul_one, mul_one]
  · have h1 (i : Fin N) : inBlock η i x = 0 :=
      inBlock_eq_zero_of_ne hη (inBlock_floor hη hx) fun h2 =>
        h ⟨i, by rw [h2]; exact inBlock_floor hη hx⟩
    simp [h1]

theorem abs_sum_inBlock_le {N : ℕ} (θ : Fin N → ℝ) :
    |∑ i, θ i * inBlock η i x| ≤ ∑ i, |θ i| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) abs_inBlock_le_one

variable {a : ℕ → ℝ} {δ : ℝ}

 
theorem sum_block_le (ha : Monotone a) (hδ : ∀ i, a (i + 1) ≤ a i + δ) (hη : 0 < η) (hδ0 : 0 ≤ δ)
    (K j : ℕ) : ∑ i ∈ range K, inBlock η j (a (i + 1)) * (a (i + 1) - a i) ≤ η + δ := by
  set r := j * η
  set u := (j + 1) * η
  have hu : u = r + η := by ring
  let f : ℝ → ℝ := fun x => min (max x (r - δ)) u
  have hf : Monotone f := fun x y h => min_le_min_right _ (max_le_max_right _ h)
  have h1 (i : ℕ) : inBlock η j (a (i + 1)) * (a (i + 1) - a i) ≤ f (a (i + 1)) - f (a i) := by
    have h2 := ha i.le_succ
    have h0 : 0 ≤ f (a (i + 1)) - f (a i) := sub_nonneg.2 (hf h2)
    rcases lt_or_ge (a (i + 1)) r with h3 | h3
    · rwa [inBlock_of_lt h3, zero_mul]
    · rcases lt_or_ge (a (i + 1)) u with h4 | h4
      · have h5 := hδ i
        have h6 : f (a (i + 1)) = a (i + 1) := by
          simp only [f]
          rw [max_eq_left (by linarith), min_eq_left h4.le]
        have h7 : f (a i) = a i := by
          simp only [f]
          rw [max_eq_left (by linarith), min_eq_left (h2.trans h4.le)]
        rw [inBlock_of_mem h3 h4, one_mul, h6, h7]
      · rwa [inBlock_of_le h4, zero_mul]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_range_sub fun i => f (a i)]
  have h8 : f (a K) ≤ u := min_le_right _ _
  have h9 : r - δ ≤ f (a 0) := le_min (le_max_right _ _) (by linarith)
  linarith

 
theorem le_sum_block (ha : Monotone a) (h0 : a 0 = 0) (hδ : ∀ i, a (i + 1) ≤ a i + δ)
    (hη : 0 < η) (hδ0 : 0 ≤ δ) {K j : ℕ} (hK : (j + 1) * η ≤ a K) :
    η - δ ≤ ∑ i ∈ range K, inBlock η j (a (i + 1)) * (a (i + 1) - a i) := by
  have hnn (i : ℕ) : 0 ≤ inBlock η j (a (i + 1)) * (a (i + 1) - a i) :=
    mul_nonneg inBlock_nonneg (sub_nonneg.2 (ha i.le_succ))
  rcases le_or_gt η δ with h | h
  · exact (sub_nonpos.2 h).trans (sum_nonneg fun i _ => hnn i)
  set r := j * η
  set u := (j + 1) * η
  have hu : u = r + η := by ring
  have hr : 0 ≤ r := by positivity
  let g : ℝ → ℝ := fun x => min (max x r) (u - δ)
  have h1 (i : ℕ) : g (a (i + 1)) - g (a i) ≤ inBlock η j (a (i + 1)) * (a (i + 1) - a i) := by
    have h2 := ha i.le_succ
    rcases lt_or_ge (a (i + 1)) r with h3 | h3
    · have h4 : g (a (i + 1)) = g (a i) := by
        simp only [g]
        rw [max_eq_right h3.le, max_eq_right (h2.trans h3.le)]
      rw [inBlock_of_lt h3, zero_mul, h4, sub_self]
    · rcases lt_or_ge (a (i + 1)) u with h4 | h4
      · rw [inBlock_of_mem h3 h4, one_mul]
        simp only [g]
        rcases le_total (max (a i) r) (u - δ) with h5 | h5
        · rw [min_eq_left h5]
          have h6 := min_le_left (max (a (i + 1)) r) (u - δ)
          rw [max_eq_left h3] at h6 ⊢
          have h7 := le_max_left (a i) r
          linarith
        · rw [min_eq_right h5]
          have h6 := min_le_right (max (a (i + 1)) r) (u - δ)
          linarith
      · have h5 := hδ i
        have h6 : u - δ ≤ a i := by linarith
        have h7 : g (a (i + 1)) = g (a i) := by
          simp only [g]
          rw [min_eq_right (h6.trans (h2.trans (le_max_left _ _))),
            min_eq_right (h6.trans (le_max_left _ _))]
        rw [inBlock_of_le h4, zero_mul, h7, sub_self]
  refine le_trans ?_ (sum_le_sum fun i _ => h1 i)
  rw [sum_range_sub fun i => g (a i)]
  have h8 : g (a K) = u - δ := min_eq_right ((by linarith : u - δ ≤ a K).trans (le_max_left _ _))
  have h9 : g (a 0) = r := by
    simp only [g]
    rw [h0, max_eq_right hr, min_eq_left (by linarith)]
  rw [h8, h9]
  linarith




theorem sum_eq_blocks (ha : Monotone a) (h0 : a 0 = 0) (hη : 0 < η) (d : ℕ → ℝ) {k K J : ℕ}
    (hk : k ≤ K) (h1 : J * η ≤ a k) (h2 : a k < (J + 1) * η) :
    ∑ i ∈ range k, d i = ∑ j ∈ range J, ∑ i ∈ range K, inBlock η j (a (i + 1)) * d i +
      ∑ i ∈ range k, inBlock η J (a (i + 1)) * d i := by
  have h3 : ∀ j ∈ range J, ∑ i ∈ range K, inBlock η j (a (i + 1)) * d i =
      ∑ i ∈ range k, inBlock η j (a (i + 1)) * d i := by
    intro j hj
    symm
    refine sum_subset (range_mono hk) fun i _ hi => ?_
    have h4 : k ≤ i := not_lt.1 fun h => hi (mem_range.2 h)
    have h5 : ((j : ℝ) + 1) * η ≤ J * η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast mem_range.1 hj) hη.le
    rw [inBlock_of_le (h5.trans (h1.trans (ha (h4.trans i.le_succ)))), zero_mul]
  rw [sum_congr rfl h3, ← sum_range_succ (fun j => ∑ i ∈ range k, inBlock η j (a (i + 1)) * d i),
    sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have h4 : 0 ≤ a (i + 1) := by
    rw [← h0]
    exact ha (Nat.zero_le _)
  rw [← sum_mul, sum_inBlock hη h4 (N := J + 1) (by
    push_cast
    exact (ha (mem_range.1 hi)).trans_lt h2), one_mul]

end CovarianceLoss.GaussianInterval
