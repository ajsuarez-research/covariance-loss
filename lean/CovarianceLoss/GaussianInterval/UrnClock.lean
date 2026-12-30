import CovarianceLoss.GaussianInterval.UrnInterleave
import Mathlib.Data.Nat.Nth
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Geometric











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet
open scoped ENNReal

section First

variable {X : Type*}

 
def firstThen (x : X) (ω : ℕ → X) : ℕ → X
  | 0 => x
  | i + 1 => ω i

variable [MeasurableSpace X]

theorem measurable_firstThen : Measurable fun w : X × (ℕ → X) => firstThen w.1 w.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

 
theorem map_firstThen (μ : Measure X) [IsProbabilityMeasure μ] :
    (μ.prod (Measure.infinitePi fun _ : ℕ => μ)).map (fun w => firstThen w.1 w.2) =
      Measure.infinitePi fun _ : ℕ => μ := by
  set P := Measure.infinitePi fun _ : ℕ => μ with hP
  let σ : ℕ → ℕ ⊕ ℕ := fun i => Nat.casesOn i (Sum.inl 0) Sum.inr
  have hσ : Function.Injective σ := by
    intro i j h
    cases i <;> cases j <;> simp_all [σ]
  have h1 := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun i : ℕ ⊕ ℕ => (Sum.elim (fun _ => μ) (fun _ => μ) i : Measure X)) hσ
  have h2 : (fun i => (Sum.elim (fun _ => μ) (fun _ => μ) (σ i) : Measure X)) = fun _ => μ :=
    funext fun i => by cases i <;> rfl
  have hm : Measurable fun w : (ℕ → X) × (ℕ → X) => (Sum.elim w.1 w.2 : ℕ ⊕ ℕ → X) := by
    refine measurable_pi_iff.2 fun i => ?_
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd
  rw [h2, ← map_sumElim_infinitePi μ μ, Measure.map_map (by fun_prop) hm] at h1
  have h3 : ((fun (ω : ℕ ⊕ ℕ → X) i => ω (σ i)) ∘
      fun w : (ℕ → X) × (ℕ → X) => (Sum.elim w.1 w.2 : ℕ ⊕ ℕ → X)) =
        (fun w : X × (ℕ → X) => firstThen w.1 w.2) ∘ Prod.map (fun ω : ℕ → X => ω 0) id :=
    funext fun w => funext fun i => by cases i <;> rfl
  have h4 := Measure.map_prod_map P P (measurable_pi_apply (X := fun _ : ℕ => X) 0) measurable_id
  rw [Measure.map_id, hP, Measure.infinitePi_map_eval (fun _ : ℕ => μ) 0] at h4
  rw [h4, Measure.map_map measurable_firstThen
    ((measurable_pi_apply (X := fun _ : ℕ => X) 0).prodMap measurable_id), ← h3]
  exact h1

 
theorem lintegral_coinSequence_first (w : ℝ) {f : (ℕ → Bool) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, f ξ ∂(coinSequence w) =
      (1 - retained w) * ∫⁻ ξ, f (firstThen false ξ) ∂(coinSequence w) +
        retained w * ∫⁻ ξ, f (firstThen true ξ) ∂(coinSequence w) := by
  have h1 := map_firstThen (coin w : Measure Bool)
  rw [← coinSequence_apply] at h1
  conv_lhs => rw [← h1]
  have h2 : Measurable fun a : Bool × (ℕ → Bool) => f (firstThen a.1 a.2) :=
    hf.comp measurable_firstThen
  rw [lintegral_map hf measurable_firstThen, lintegral_prod _ h2.aemeasurable, lintegral_coin]

end First

section Misses

 
noncomputable def misses (ξ : ℕ → Bool) (j : ℕ) : ℕ := Nat.nth (fun l => ξ l = true) j - j

variable {ξ : ℕ → Bool}

theorem infinite_firstThen {b : Bool} (h : {l | ξ l = true}.Infinite) :
    {l | firstThen b ξ l = true}.Infinite := by
  refine (h.image (f := Nat.succ) Nat.succ_injective.injOn).mono ?_
  rintro _ ⟨l, hl, rfl⟩
  exact hl

theorem nth_firstThen_false (h : {l | ξ l = true}.Infinite) (j : ℕ) :
    Nat.nth (fun l => firstThen false ξ l = true) j = Nat.nth (fun l => ξ l = true) j + 1 := by
  have h1 : ¬firstThen false ξ 0 = true := Bool.false_ne_true
  refine (Nat.nth_add_one (p := fun l => firstThen false ξ l = true) h1 fun h2 => h1 ?_).symm
  have h3 := Nat.nth_mem_of_infinite (infinite_firstThen (b := false) h) j
  rw [h2] at h3
  exact h3

theorem nth_firstThen_true_zero : Nat.nth (fun l => firstThen true ξ l = true) 0 = 0 :=
  Nat.nth_zero_of_zero rfl

theorem nth_firstThen_true_succ (h : {l | ξ l = true}.Infinite) (j : ℕ) :
    Nat.nth (fun l => firstThen true ξ l = true) (j + 1) = Nat.nth (fun l => ξ l = true) j + 1 := by
  set m := Nat.nth (fun l => ξ l = true) j with hm
  have h1 : ξ m = true := Nat.nth_mem_of_infinite h j
  have h2 : Nat.count (fun l => firstThen true ξ l = true) (m + 1) = j + 1 := by
    rw [Nat.count_succ']
    have h3 : Nat.count (fun l => firstThen true ξ (l + 1) = true) m = j :=
      Nat.count_nth_of_infinite h j
    rw [h3]
    simp [firstThen]
  rw [← h2]
  exact Nat.nth_count (p := fun l => firstThen true ξ l = true) h1

theorem le_nth_of_infinite (h : {l | ξ l = true}.Infinite) (j : ℕ) :
    j ≤ Nat.nth (fun l => ξ l = true) j :=
  Nat.le_nth fun hf => (h hf).elim

theorem misses_firstThen_false (h : {l | ξ l = true}.Infinite) (j : ℕ) :
    misses (firstThen false ξ) j = misses ξ j + 1 := by
  have h1 := le_nth_of_infinite h j
  rw [misses, misses, nth_firstThen_false h]
  omega

theorem misses_firstThen_true_zero : misses (firstThen true ξ) 0 = 0 := by
  rw [misses, nth_firstThen_true_zero]

theorem misses_firstThen_true_succ (h : {l | ξ l = true}.Infinite) (j : ℕ) :
    misses (firstThen true ξ) (j + 1) = misses ξ j := by
  rw [misses, misses, nth_firstThen_true_succ h]
  omega

 
theorem count_misses (h : {l | ξ l = true}.Infinite) (j : ℕ) :
    Nat.count (fun l => ξ l = true) (misses ξ j + (j + 1)) = j + 1 ∧
      Nat.count (fun l => ξ l = false) (misses ξ j + (j + 1)) = misses ξ j := by
  have h1 := le_nth_of_infinite h j
  have h2 : misses ξ j + (j + 1) = Nat.nth (fun l => ξ l = true) j + 1 := by
    rw [misses]
    omega
  have h3 : Nat.count (fun l => ξ l = true) (misses ξ j + (j + 1)) = j + 1 := by
    rw [h2]
    exact Nat.count_nth_succ_of_infinite h j
  have h4 := count_false_eq ξ (misses ξ j + (j + 1))
  exact ⟨h3, by omega⟩

 
theorem count_le_of_lt (h : {l | ξ l = true}.Infinite) {i j : ℕ} (hi : i < misses ξ j + (j + 1)) :
    Nat.count (fun l => ξ l = true) i ≤ j := by
  have h1 := le_nth_of_infinite h j
  refine Nat.le_nth_of_count_le ?_
  rw [misses] at hi
  omega

theorem nth_eq_iff_of_ne_zero {j m : ℕ} (hm : m ≠ 0) :
    Nat.nth (fun l => ξ l = true) j = m ↔ ξ m = true ∧ Nat.count (fun l => ξ l = true) m = j := by
  constructor
  · intro h
    have h1 : Nat.nth (fun l => ξ l = true) j ≠ 0 := by rwa [h]
    have h2 := Nat.nth_mem_of_ne_zero h1
    have h3 := Nat.count_nth (p := fun l => ξ l = true)
      fun hf => Nat.lt_card_toFinset_of_nth_ne_zero h1 hf
    rw [h] at h2 h3
    exact ⟨h2, h3⟩
  · rintro ⟨h1, rfl⟩
    exact Nat.nth_count (p := fun l => ξ l = true) h1

theorem measurable_nth (j : ℕ) :
    Measurable fun ξ : ℕ → Bool => Nat.nth (fun l => ξ l = true) j := by
  have h1 (m : ℕ) (hm : m ≠ 0) :
      MeasurableSet {ξ : ℕ → Bool | Nat.nth (fun l => ξ l = true) j = m} := by
    simp only [nth_eq_iff_of_ne_zero hm]
    exact (measurableSet_apply_eq true m).inter
      (measurable_count_eq true m (measurableSet_singleton j))
  refine measurable_to_countable' fun m => ?_
  rcases eq_or_ne m 0 with rfl | hm
  · have h2 : (fun ξ : ℕ → Bool => Nat.nth (fun l => ξ l = true) j) ⁻¹' {0} =
        (⋃ m : ℕ, {ξ | Nat.nth (fun l => ξ l = true) j = m + 1})ᶜ := by
      ext ξ
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        not_exists]
      exact ⟨fun h m => by omega, fun h => by
        by_contra h3
        exact h (Nat.nth (fun l => ξ l = true) j - 1) (by omega)⟩
    rw [h2]
    exact (MeasurableSet.iUnion fun m => h1 (m + 1) m.succ_ne_zero).compl
  · exact h1 m hm

theorem measurable_misses (j : ℕ) : Measurable fun ξ : ℕ → Bool => misses ξ j :=
  (measurable_nth j).sub measurable_const

end Misses

section Law

variable {w : ℝ}

theorem coin_true (w : ℝ) : (coin w : Measure Bool) {true} = retained w := by
  rw [coin, combine_apply]
  change (1 - retained w) * Measure.dirac false {true} + retained w * Measure.dirac true {true} = _
  simp

theorem retained_pos (hw : 0 < w) : retained w ≠ 0 := by
  rw [retained]
  exact (lt_min (ENNReal.ofReal_pos.2 hw) one_pos).ne'

 
theorem ae_infinite_coinSequence (hw : 0 < w) :
    ∀ᵐ ξ ∂(coinSequence w), {l | ξ l = true}.Infinite := by
  have h1 (l : ℕ) : MeasurableSet {ξ : ℕ → Bool | ξ l = true} := measurableSet_apply_eq true l
  have h2 (l : ℕ) : coinSequence w {ξ : ℕ → Bool | ξ l = true} = retained w := by
    have h3 := Measure.infinitePi_map_eval (fun _ : ℕ => (coin w : Measure Bool)) l
    have h5 := congrArg (fun μ : Measure Bool => μ {true}) h3
    rw [Measure.map_apply (measurable_pi_apply l) (measurableSet_singleton true), coin_true] at h5
    rw [coinSequence_apply]
    exact h5
  have h4 : iIndepSet (fun l => {ξ : ℕ → Bool | ξ l = true}) (coinSequence w) := by
    rw [iIndepSet_iff_meas_biInter h1]
    intro s
    have h5 : ⋂ l ∈ s, {ξ : ℕ → Bool | ξ l = true} = Set.pi (s : Set ℕ) fun _ => {true} := by
      ext ξ
      simp [Set.mem_pi]
    rw [h5]
    simp only [h2]
    rw [coinSequence_apply, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton true]
    simp only [coin_true]
  have h6 : ∑' l, coinSequence w {ξ : ℕ → Bool | ξ l = true} = ∞ := by
    simp only [h2]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (retained_pos hw)
  have h7 := measure_limsup_eq_one h1 h4 h6
  have h8 : MeasurableSet (limsup (fun l => {ξ : ℕ → Bool | ξ l = true}) atTop) :=
    MeasurableSet.measurableSet_limsup h1
  have h9 := (prob_compl_eq_zero_iff h8).2 h7
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h9] with ξ hξ
  rw [notMem_compl_iff, mem_limsup_iff_frequently_mem] at hξ
  exact Nat.frequently_atTop_iff_infinite.1 hξ

variable (w) in
 
noncomputable def missesLaw (j : ℕ) : Measure ℕ := (coinSequence w).map fun ξ => misses ξ j

instance isProbabilityMeasure_missesLaw (j : ℕ) : IsProbabilityMeasure (missesLaw w j) := by
  unfold missesLaw
  infer_instance

theorem missesLaw_apply (j n : ℕ) :
    missesLaw w j {n} = ∫⁻ ξ, (if misses ξ j = n then 1 else 0) ∂(coinSequence w) := by
  rw [missesLaw, Measure.map_apply (measurable_misses j) (measurableSet_singleton n),
    ← lintegral_indicator_one (measurable_misses j (measurableSet_singleton n))]
  refine lintegral_congr fun ξ => ?_
  by_cases h : misses ξ j = n
  · rw [indicator_of_mem (show ξ ∈ (fun ξ => misses ξ j) ⁻¹' {n} from h), ite_eq_left h]
    rfl
  · rw [indicator_of_notMem (show ξ ∉ (fun ξ => misses ξ j) ⁻¹' {n} from h), ite_eq_right h]

 
theorem missesLaw_first (hw : 0 < w) (j n : ℕ) :
    missesLaw w j {n} =
      (1 - retained w) * ∫⁻ ξ, (if misses ξ j + 1 = n then 1 else 0) ∂(coinSequence w) +
        retained w * ∫⁻ ξ, (if misses (firstThen true ξ) j = n then 1 else 0)
          ∂(coinSequence w) := by
  have hf : Measurable fun ξ : ℕ → Bool => if misses ξ j = n then (1 : ℝ≥0∞) else 0 :=
    (measurable_of_countable fun m : ℕ => if m = n then (1 : ℝ≥0∞) else 0).comp
      (measurable_misses j)
  rw [missesLaw_apply, lintegral_coinSequence_first w hf]
  congr 2
  refine lintegral_congr_ae ?_
  filter_upwards [ae_infinite_coinSequence hw] with ξ hξ
  rw [misses_firstThen_false hξ]

theorem missesLaw_zero_zero (hw : 0 < w) : missesLaw w 0 {0} = retained w := by
  rw [missesLaw_first hw]
  simp [misses_firstThen_true_zero]

theorem missesLaw_zero_succ (hw : 0 < w) (n : ℕ) :
    missesLaw w 0 {n + 1} = (1 - retained w) * missesLaw w 0 {n} := by
  rw [missesLaw_first hw, missesLaw_apply 0 n]
  simp [misses_firstThen_true_zero]

theorem lintegral_misses_true_succ (hw : 0 < w) (j n : ℕ) :
    ∫⁻ ξ, (if misses (firstThen true ξ) (j + 1) = n then 1 else 0) ∂(coinSequence w) =
      missesLaw w j {n} := by
  rw [missesLaw_apply]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_infinite_coinSequence hw] with ξ hξ
  rw [misses_firstThen_true_succ hξ]

theorem missesLaw_succ_zero (hw : 0 < w) (j : ℕ) :
    missesLaw w (j + 1) {0} = retained w * missesLaw w j {0} := by
  rw [missesLaw_first hw, lintegral_misses_true_succ hw]
  simp

theorem missesLaw_succ_succ (hw : 0 < w) (j n : ℕ) :
    missesLaw w (j + 1) {n + 1} =
      (1 - retained w) * missesLaw w (j + 1) {n} + retained w * missesLaw w j {n + 1} := by
  rw [missesLaw_first hw, lintegral_misses_true_succ hw, missesLaw_apply (j + 1) n]
  simp

end Law

section Geometric

variable {w : ℝ}

 
theorem geometricMeasure_zero_apply {p : unitInterval} (hp : p ≠ 0) :
    geometricMeasure p {0} = ENNReal.ofReal p := by
  rw [geometricMeasure_singleton hp, pow_zero, one_mul]

theorem geometricMeasure_succ_apply {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    geometricMeasure p {n + 1} = ENNReal.ofReal (1 - p) * geometricMeasure p {n} := by
  rw [geometricMeasure_singleton hp, geometricMeasure_singleton hp,
    ← ENNReal.ofReal_mul (sub_nonneg.2 p.2.2)]
  congr 1
  ring

 
theorem geometric_add_zero {p : unitInterval} (hp : p ≠ 0) (ν : Measure ℕ) [SFinite ν] :
    ((geometricMeasure p).prod ν).map (fun q => q.1 + q.2) {0} = ENNReal.ofReal p * ν {0} := by
  have h1 : (fun q : ℕ × ℕ => q.1 + q.2) ⁻¹' {0} = {0} ×ˢ {0} := by
    ext q
    simp [Prod.ext_iff]
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0), h1, Measure.prod_prod,
    geometricMeasure_zero_apply hp]

 
theorem geometric_add_succ {p : unitInterval} (hp : p ≠ 0) (ν : Measure ℕ) [SFinite ν] (n : ℕ) :
    ((geometricMeasure p).prod ν).map (fun q => q.1 + q.2) {n + 1} =
      ENNReal.ofReal (1 - p) * ((geometricMeasure p).prod ν).map (fun q => q.1 + q.2) {n} +
        ENNReal.ofReal p * ν {n + 1} := by
  have h1 (n : ℕ) : ((geometricMeasure p).prod ν).map (fun q => q.1 + q.2) {n} =
      ∑' i, ν {m | i + m = n} * geometricMeasure p {i} := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton n),
      Measure.prod_apply (measurable_of_countable (fun q : ℕ × ℕ => q.1 + q.2)
        (measurableSet_singleton n)), lintegral_countable']
    rfl
  have h2 (i : ℕ) : {m : ℕ | i + 1 + m = n + 1} = {m | i + m = n} := by
    ext m
    simp only [mem_ofPred_eq]
    omega
  have h3 : {m : ℕ | 0 + m = n + 1} = {n + 1} := by
    ext m
    simp
  rw [h1, h1, tsum_eq_zero_add' CompleteLattice.summable, h3, geometricMeasure_zero_apply hp,
    ← ENNReal.tsum_mul_left, add_comm, mul_comm (ν _)]
  congr 1
  refine tsum_congr fun i => ?_
  rw [h2, geometricMeasure_succ_apply hp]
  ring




theorem missesLaw_eq_geometric_sum (hw : w ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    missesLaw w j = (Measure.pi fun _ : Fin (j + 1) =>
      geometricMeasure ⟨w, hw.1.le, hw.2.le⟩).map (fun g => ∑ i, g i) := by
  set p : unitInterval := ⟨w, hw.1.le, hw.2.le⟩ with hp
  have hp0 : p ≠ 0 := fun h => hw.1.ne' (congrArg Subtype.val h)
  have hr : retained w = ENNReal.ofReal w := min_eq_left (ENNReal.ofReal_le_one.2 hw.2.le)
  have hr1 : 1 - retained w = ENNReal.ofReal (1 - w) := by
    rw [hr, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hw.1.le]
  induction j with
  | zero =>
    have h1 : missesLaw w 0 = geometricMeasure p := by
      refine Measure.ext_of_singleton fun n => ?_
      induction n with
      | zero => rw [missesLaw_zero_zero hw.1, geometricMeasure_zero_apply hp0, hr]
      | succ n ih => rw [missesLaw_zero_succ hw.1, geometricMeasure_succ_apply hp0, ih, hr1]
    have h2 : (fun g : Fin 1 → ℕ => ∑ i, g i) = fun g => g 0 := funext fun g => by simp
    rw [h1, h2]
    exact ((measurePreserving_eval (fun _ : Fin 1 => geometricMeasure p) 0).map_eq).symm
  | succ j ih =>
    have h1 : missesLaw w (j + 1) =
        ((geometricMeasure p).prod (missesLaw w j)).map (fun q => q.1 + q.2) := by
      refine Measure.ext_of_singleton fun n => ?_
      induction n with
      | zero => rw [missesLaw_succ_zero hw.1, geometric_add_zero hp0, hr]
      | succ n ihn => rw [missesLaw_succ_succ hw.1, geometric_add_succ hp0, ihn, hr1, hr]
    have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (j + 2) => geometricMeasure p) 0)
    have h3 : (fun g : Fin (j + 2) → ℕ => ∑ i, g i) =
        (fun q : ℕ × (Fin (j + 1) → ℕ) => q.1 + ∑ i, q.2 i) ∘
          MeasurableEquiv.piFinSuccAbove (fun _ => ℕ) 0 := by
      funext g
      rw [Fin.sum_univ_succ]
      rfl
    have h4 := Measure.map_prod_map (geometricMeasure p)
      (Measure.pi fun _ : Fin (j + 1) => geometricMeasure p) measurable_id
        (measurable_of_countable fun g : Fin (j + 1) → ℕ => ∑ i, g i)
    rw [Measure.map_id] at h4
    rw [h1, ih, h4, Measure.map_map (by fun_prop) (by fun_prop), h3,
      ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), h2.map_eq]
    rfl

 
theorem integral_exp_missesLaw (hw : w ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    ∫ n : ℕ, Real.exp (-(u * n)) ∂(missesLaw w j) =
      (w / (1 - (1 - w) * Real.exp (-u))) ^ (j + 1) := by
  set p : unitInterval := ⟨w, hw.1.le, hw.2.le⟩ with hp
  have hp0 : p ≠ 0 := fun h => hw.1.ne' (congrArg Subtype.val h)
  have h1 : ∫ n : ℕ, Real.exp (-(u * n)) ∂(geometricMeasure p) =
      w / (1 - (1 - w) * Real.exp (-u)) := by
    have h2 : 0 ≤ (1 - w) * Real.exp (-u) := mul_nonneg (by linarith [hw.2]) (Real.exp_pos _).le
    have h3 : (1 - w) * Real.exp (-u) < 1 := by
      have h4 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hu)
      nlinarith [hw.1, hw.2, Real.exp_pos (-u)]
    rw [integral_geometricMeasure hp0, div_eq_mul_inv, ← tsum_geometric_of_lt_one h2 h3,
      ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [smul_eq_mul, mul_pow, ← Real.exp_natCast_mul, show -(u * n) = n * -u by ring]
    change (1 - w) ^ n * w * _ = _
    ring
  have h5 : (fun g : Fin (j + 1) → ℕ => Real.exp (-(u * (∑ i, g i : ℕ)))) =
      fun g => ∏ i, Real.exp (-(u * g i)) := by
    funext g
    rw [← Real.exp_sum]
    push_cast
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  rw [missesLaw_eq_geometric_sum hw, ← hp, integral_map (by fun_prop) (by fun_prop), h5,
    integral_fintype_prod_eq_prod (fun _ : Fin (j + 1) => fun n : ℕ => Real.exp (-(u * n)))]
  simp only [h1]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Geometric

end CovarianceLoss.GaussianInterval
