import CovarianceLoss.Intervention.FairCoin
import Mathlib.Probability.Independence.InfinitePi









namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.Intervention
open scoped ENNReal Topology

 
theorem centralBinom_div_le (k : ℕ) :
    (Nat.centralBinom k : ℝ) / 4 ^ k ≤ (√(2 * k + 1))⁻¹ := by
  have h : ∀ k : ℕ, (2 * k + 1 : ℝ) * ((Nat.centralBinom k : ℝ) / 4 ^ k) ^ 2 ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ((k : ℝ) + 1) * Nat.centralBinom (k + 1) =
          2 * (2 * k + 1) * Nat.centralBinom k := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ k
      set c := (Nat.centralBinom k : ℝ) / 4 ^ k with hc
      have h2 : (Nat.centralBinom (k + 1) : ℝ) / 4 ^ (k + 1) = c * (2 * k + 1) / (2 * (k + 1)) := by
        rw [hc, pow_succ]
        field_simp
        linarith
      have h3 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * (c * (2 * k + 1) / (2 * (k + 1))) ^ 2 =
          (2 * k + 1) * c ^ 2 * ((2 * k + 1) * (2 * k + 3) / (4 * (k + 1) ^ 2)) := by
        push_cast
        field_simp
        ring
      have h4 : (2 * (k : ℝ) + 1) * (2 * k + 3) / (4 * (k + 1) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      rw [h2, h3]
      exact (mul_le_of_le_one_left (by positivity) ih).trans h4
  have h1 : (0 : ℝ) < √(2 * k + 1) := Real.sqrt_pos.2 (by positivity)
  rw [← one_div, le_div_iff₀ h1]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow, mul_comm]
  exact h k

 
theorem choose_div_le (r j : ℕ) : (r.choose j : ℝ) / 2 ^ r ≤ (√(r + 1))⁻¹ := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · have h1 : ((2 * k).choose j : ℝ) ≤ Nat.centralBinom k := by
      exact_mod_cast Nat.choose_le_centralBinom j k
    have h2 := centralBinom_div_le k
    have h3 : (2 : ℝ) ^ (2 * k) = 4 ^ k := by
      rw [pow_mul]
      norm_num
    rw [h3]
    push_cast
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans h2
  · have h1 : 2 * (2 * k + 1).choose j ≤ Nat.centralBinom (k + 1) := by
      have h3 := Nat.choose_le_middle j (2 * k + 1)
      have h4 : (2 * k + 1) / 2 = k := by omega
      have h5 : Nat.centralBinom (k + 1) = 2 * (2 * k + 1).choose k := by
        rw [Nat.centralBinom, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.choose_succ_succ,
          Nat.choose_symm_half]
        ring
      rw [h4] at h3
      omega
    have h1' : 2 * ((2 * k + 1).choose j : ℝ) ≤ Nat.centralBinom (k + 1) := by exact_mod_cast h1
    have h2 := centralBinom_div_le (k + 1)
    have h3 : (4 : ℝ) ^ (k + 1) = 2 * 2 ^ (2 * k + 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
        pow_succ]
      ring
    calc ((2 * k + 1).choose j : ℝ) / 2 ^ (2 * k + 1)
        = 2 * ((2 * k + 1).choose j : ℝ) / 4 ^ (k + 1) := by
          rw [h3]
          field_simp
      _ ≤ Nat.centralBinom (k + 1) / 4 ^ (k + 1) := div_le_div_of_nonneg_right h1' (by positivity)
      _ ≤ (√(2 * ((k + 1 : ℕ) : ℝ) + 1))⁻¹ := h2
      _ ≤ (√(((2 * k + 1 : ℕ) : ℝ) + 1))⁻¹ := by
          refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
          push_cast
          linarith

theorem measureReal_coinCount_le (A : Finset ℕ) (j : ℕ) :
    coinLaw.real {ω | coinCount A ω = j} ≤ (√(#A + 1))⁻¹ := by
  rw [measureReal_coinCount]
  exact choose_div_le _ _

 
theorem measureReal_coinCount_mem_le (A : Finset ℕ) (u : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    coinLaw.real {ω | u ≤ coinCount A ω ∧ (coinCount A ω : ℝ) ≤ u + L} ≤
      (L + 1) / √(#A + 1) := by
  rcases lt_or_ge (u + L) 0 with h | h
  · have h1 : {ω | u ≤ coinCount A ω ∧ (coinCount A ω : ℝ) ≤ u + L} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _
      exact h.trans_le (Nat.cast_nonneg _)
    rw [h1, measureReal_empty]
    positivity
  · set s := Finset.Icc ⌈u⌉₊ ⌊u + L⌋₊ with hs
    have h1 : {ω | u ≤ coinCount A ω ∧ (coinCount A ω : ℝ) ≤ u + L} ⊆
        ⋃ j ∈ s, {ω | coinCount A ω = j} := fun ω hω =>
      Set.mem_biUnion (Finset.mem_Icc.2 ⟨Nat.ceil_le.2 hω.1, Nat.le_floor hω.2⟩) rfl
    have h2 : (#s : ℝ) ≤ L + 1 := by
      rw [hs, Nat.card_Icc]
      have h3 := Nat.le_ceil u
      have h4 := Nat.floor_le h
      rcases le_total ⌈u⌉₊ (⌊u + L⌋₊ + 1) with h5 | h5
      · rw [Nat.cast_sub h5]
        push_cast
        linarith
      · rw [Nat.sub_eq_zero_of_le h5]
        push_cast
        linarith
    calc _ ≤ coinLaw.real (⋃ j ∈ s, {ω | coinCount A ω = j}) :=
          measureReal_mono h1 (measure_ne_top _ _)
      _ ≤ ∑ j ∈ s, coinLaw.real {ω | coinCount A ω = j} := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ s, (√(#A + 1))⁻¹ := sum_le_sum fun j _ => measureReal_coinCount_le A j
      _ = #s * (√(#A + 1))⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (L + 1) / √(#A + 1) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)

 
theorem indepFun_coinCount {A T : Finset ℕ} (h : Disjoint T A) :
    IndepFun (fun (ω : ℕ → Bool) (i : T) => ω i) (coinCount A) coinLaw := by
  have h1 : iIndepFun (fun (i : ℕ) (ω : ℕ → Bool) => ω i) coinLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => fairCoin) (X := fun _ => id) fun _ => measurable_id
  have h2 := h1.indepFun_finset T A h fun i => measurable_pi_apply i
  have h3 : coinCount A =
      (fun x : A → Bool => ∑ i, if x i = true then 1 else 0) ∘ fun ω i => ω i := by
    funext ω
    rw [coinCount, card_filter, Function.comp_apply]
    exact (Finset.sum_coe_sort A fun i => if ω i = true then 1 else 0).symm
  rw [h3]
  exact h2.comp measurable_id (measurable_of_countable _)



theorem measureReal_inter_coinCount_le {A T : Finset ℕ} (h : Disjoint T A) {D : Set (ℕ → Bool)}
    {u : (ℕ → Bool) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hD : DependsOn (· ∈ D) (T : Set ℕ))
    (hu : DependsOn u (T : Set ℕ)) :
    coinLaw.real {ω | ω ∈ D ∧ u ω ≤ coinCount A ω ∧ (coinCount A ω : ℝ) ≤ u ω + L} ≤
      coinLaw.real D * ((L + 1) / √(#A + 1)) := by
  classical
  set X : (ℕ → Bool) → T → Bool := fun ω i => ω i with hX
  set e : (T → Bool) → ℕ → Bool := fun t i => if hi : i ∈ T then t ⟨i, hi⟩ else false with he
  have hXm : Measurable X := Measurable.of_eval fun i => measurable_pi_apply _
  have heX (ω : ℕ → Bool) : ∀ i ∈ (T : Set ℕ), ω i = e (X ω) i := fun i hi => by
    simp [he, hX, Finset.mem_coe.1 hi]
  have hmem (ω : ℕ → Bool) : ω ∈ D ↔ e (X ω) ∈ D := (hD (heX ω)).to_iff
  have hval (ω : ℕ → Bool) : u ω = u (e (X ω)) := hu (heX ω)
  set s : Finset (T → Bool) := {t | e t ∈ D} with hs
  have hDs : D = ⋃ t ∈ s, X ⁻¹' {t} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop, hs,
      mem_filter, mem_univ, true_and, exists_eq_right']
    exact hmem ω
  have hPD : coinLaw.real D = ∑ t ∈ s, coinLaw.real (X ⁻¹' {t}) := by
    conv_lhs => rw [hDs]
    refine measureReal_biUnion_finset (fun t _ t' _ htt => ?_) fun t _ =>
      hXm (measurableSet_singleton t)
    exact Disjoint.preimage X (Set.disjoint_singleton.2 htt)
  set I : (T → Bool) → Set ℕ := fun t => {j | u (e t) ≤ j ∧ (j : ℝ) ≤ u (e t) + L} with hI
  have hsub : {ω | ω ∈ D ∧ u ω ≤ coinCount A ω ∧ (coinCount A ω : ℝ) ≤ u ω + L} ⊆
      ⋃ t ∈ s, X ⁻¹' {t} ∩ coinCount A ⁻¹' I t := by
    rintro ω ⟨h1, h2⟩
    refine Set.mem_biUnion (x := X ω) ?_ ⟨rfl, ?_⟩
    · simp only [hs, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact (hmem ω).1 h1
    · rw [hval ω] at h2
      exact h2
  calc _ ≤ coinLaw.real (⋃ t ∈ s, X ⁻¹' {t} ∩ coinCount A ⁻¹' I t) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ t ∈ s, coinLaw.real (X ⁻¹' {t} ∩ coinCount A ⁻¹' I t) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ s, coinLaw.real (X ⁻¹' {t}) * ((L + 1) / √(#A + 1)) := by
        refine sum_le_sum fun t _ => ?_
        have h1 := (indepFun_coinCount h).measure_inter_preimage_eq_mul {t} (I t)
          (measurableSet_singleton t) (Set.to_countable _).measurableSet
        rw [measureReal_def, h1, ENNReal.toReal_mul]
        exact mul_le_mul_of_nonneg_left (measureReal_coinCount_mem_le A (u (e t)) hL)
          ENNReal.toReal_nonneg
    _ = coinLaw.real D * ((L + 1) / √(#A + 1)) := by rw [hPD, sum_mul]

end CovarianceLoss.Interior
