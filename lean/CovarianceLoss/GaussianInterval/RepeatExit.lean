import CovarianceLoss.GaussianInterval.FreezeRule











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

universe u

variable {E : Type u}



def FirstRepeat {k n : ℕ} (hk : k < n) (x : Fin n → E) : Prop :=
  Function.Injective (restrictHistory hk.le x) ∧ ∃ i : Fin k, restrictHistory hk.le x i = x ⟨k, hk⟩

theorem not_firstRepeat_of_injective {k n : ℕ} (hk : k < n) {x : Fin n → E}
    (hx : Function.Injective x) : ¬FirstRepeat hk x := by
  rintro ⟨-, i, hi⟩
  have h := congrArg Fin.val (hx hi)
  exact absurd h i.isLt.ne

theorem FirstRepeat.not_index_lt {k l n : ℕ} {hk : k < n} {hl : l < n} {x : Fin n → E}
    (h1 : FirstRepeat hk x) (h2 : FirstRepeat hl x) : ¬k < l := by
  intro hkl
  obtain ⟨-, i, hi⟩ := h1
  have h : restrictHistory hl.le x ⟨i, i.isLt.trans hkl⟩ = restrictHistory hl.le x ⟨k, hkl⟩ := hi
  have h3 := congrArg Fin.val (h2.1 h)
  exact absurd h3 i.isLt.ne

theorem FirstRepeat.unique {k l n : ℕ} {hk : k < n} {hl : l < n} {x : Fin n → E}
    (h1 : FirstRepeat hk x) (h2 : FirstRepeat hl x) : k = l :=
  le_antisymm (not_lt.1 (h2.not_index_lt h1)) (not_lt.1 (h1.not_index_lt h2))

theorem injective_restrictHistory {m n : ℕ} (h : m ≤ n) {x : Fin n → E}
    (hx : Function.Injective x) : Function.Injective (restrictHistory h x) :=
  hx.comp (Fin.castLE_injective h)



def exitEvent (m : ∀ n, (Fin n → E) → ℝ) (z : ℝ) (n : ℕ) : Set (Fin n → E) :=
  {x | ∃ k, ∃ hk : k < n, FirstRepeat hk x ∧ z ≤ √k * |m n x - m k (restrictHistory hk.le x)|}

theorem mem_exitEvent_iff {m : ∀ n, (Fin n → E) → ℝ} {z : ℝ} {k n : ℕ} {hk : k < n}
    {x : Fin n → E} (h : FirstRepeat hk x) :
    x ∈ exitEvent m z n ↔ z ≤ √k * |m n x - m k (restrictHistory hk.le x)| := by
  constructor
  · rintro ⟨l, hl, h1, h2⟩
    obtain rfl := h.unique h1
    exact h2
  · exact fun h1 => ⟨k, hk, h, h1⟩

 
theorem notMem_stoppedBy_of_injective {m : ∀ n, (Fin n → E) → ℝ} {z : ℝ} {n : ℕ} {x : Fin n → E}
    (hx : Function.Injective x) : x ∉ stoppedBy (exitEvent m z) n := by
  rw [mem_stoppedBy_iff]
  rintro ⟨l, hl, k, hk, h, -⟩
  exact not_firstRepeat_of_injective hk (injective_restrictHistory hl hx) h

variable [MeasurableSpace E]

theorem measurableSet_firstRepeat [MeasurableEq E] {k n : ℕ} (hk : k < n) :
    MeasurableSet {x : Fin n → E | FirstRepeat hk x} := by
  have h1 : {x : Fin n → E | Function.Injective (restrictHistory hk.le x)} =
      ⋂ i : Fin k, ⋂ j : Fin k, ⋂ _ : i ≠ j,
        {x : Fin n → E | restrictHistory hk.le x i = restrictHistory hk.le x j}ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, Function.Injective]
    exact ⟨fun h i j hij h2 => hij (h h2), fun h i j h2 => by_contra fun h3 => h i j h3 h2⟩
  have h2 : {x : Fin n → E | ∃ i : Fin k, restrictHistory hk.le x i = x ⟨k, hk⟩} =
      ⋃ i : Fin k, {x : Fin n → E | restrictHistory hk.le x i = x ⟨k, hk⟩} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
  have h3 (i : Fin k) : Measurable fun x : Fin n → E => restrictHistory hk.le x i :=
    measurable_pi_apply _
  change MeasurableSet ({x : Fin n → E | Function.Injective (restrictHistory hk.le x)} ∩
    {x : Fin n → E | ∃ i : Fin k, restrictHistory hk.le x i = x ⟨k, hk⟩})
  refine MeasurableSet.inter ?_ ?_
  · rw [h1]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (h3 i) (h3 j)).compl
  · rw [h2]
    exact MeasurableSet.iUnion fun i => measurableSet_eq_fun (h3 i) (measurable_pi_apply _)

theorem measurableSet_exitEvent [MeasurableEq E] {m : ∀ n, (Fin n → E) → ℝ}
    (hm : ∀ n, Measurable (m n)) (z : ℝ) (n : ℕ) : MeasurableSet (exitEvent m z n) := by
  have h : exitEvent m z n = ⋃ k, ⋃ hk : k < n, {x : Fin n → E | FirstRepeat hk x} ∩
      {x | z ≤ √k * |m n x - m k (restrictHistory hk.le x)|} := by
    ext x
    simp only [exitEvent, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
  rw [h]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    (measurableSet_firstRepeat hk).inter (measurableSet_le measurable_const ?_)
  exact (continuous_abs.measurable.comp ((hm n).sub
    ((hm k).comp (measurable_restrictHistory hk.le)))).const_mul _

namespace HarmonicRule

variable {a : ℝ} (R : HarmonicRule E a) {g : E → ℝ}

 
noncomputable def predictiveMean (g : E → ℝ) (n : ℕ) (x : Fin n → E) : ℝ :=
  ∫ y, g y ∂(R.opinion n x)

theorem measurable_predictiveMean (hg : Measurable g) (n : ℕ) :
    Measurable (R.predictiveMean g n) :=
  (hg.stronglyMeasurable.integral_kernel (κ := R.opinion n)).measurable

 
theorem predictiveMean_snoc (ha : 0 ≤ a) (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) (n : ℕ)
    (x : Fin n → E) (y : E) :
    R.predictiveMean g (n + 1) (Fin.snoc (α := fun _ => E) x y) =
      R.predictiveMean g n x +
        (a + n + 1)⁻¹ * (∫ t, g t ∂(R.smoothing n (x, y)) - R.predictiveMean g n x) := by
  have := R.markov_opinion n
  have := R.markov_smoothing n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (0 : ℝ) ≤ (a + n + 1)⁻¹ := by positivity
  have h2 : 0 ≤ 1 - (a + n + 1)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))
  have h3 (μ : Measure E) [IsProbabilityMeasure μ] : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  rw [predictiveMean, R.update, integral_add_measure
    ((h3 _).smul_measure ENNReal.ofReal_ne_top) ((h3 _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal h2,
    ENNReal.toReal_ofReal h1, smul_eq_mul, smul_eq_mul, predictiveMean]
  ring

variable [MeasurableEq E]



noncomputable def exitRule (ha : 0 ≤ a) (hg : Measurable g) (z : ℝ) : HarmonicRule E a :=
  R.freeze (measurableSet_exitEvent (R.measurable_predictiveMean hg) z) ha

variable (ha : 0 ≤ a) (hg : Measurable g) {z : ℝ}

theorem exitRule_opinion_of_notMem {n : ℕ} {x : Fin n → E}
    (hx : x ∉ stoppedBy (exitEvent (R.predictiveMean g) z) n) :
    (R.exitRule ha hg z).opinion n x = R.opinion n x :=
  R.frozenOpinion_of_notMem _ hx

theorem exitRule_opinion_of_injective {n : ℕ} {x : Fin n → E} (hx : Function.Injective x) :
    (R.exitRule ha hg z).opinion n x = R.opinion n x :=
  R.exitRule_opinion_of_notMem ha hg (notMem_stoppedBy_of_injective hx)

theorem exitRule_opinion_succ_of_notMem {n : ℕ} {x : Fin (n + 1) → E}
    (hx : initHistory n x ∉ stoppedBy (exitEvent (R.predictiveMean g) z) n) :
    (R.exitRule ha hg z).opinion (n + 1) x = R.opinion (n + 1) x :=
  R.frozenOpinion_succ_of_notMem _ hx

theorem exitRule_opinion_succ_of_mem {n : ℕ} {x : Fin (n + 1) → E}
    (hx : initHistory n x ∈ stoppedBy (exitEvent (R.predictiveMean g) z) n) :
    (R.exitRule ha hg z).opinion (n + 1) x =
      (R.exitRule ha hg z).opinion n (initHistory n x) :=
  R.frozenOpinion_succ_of_mem _ hx

theorem exitRule_smoothing_of_mem {n : ℕ} {x : Fin n → E}
    (hx : x ∈ stoppedBy (exitEvent (R.predictiveMean g) z) n) (y : E) :
    (R.exitRule ha hg z).smoothing n (x, y) = (R.exitRule ha hg z).opinion n x :=
  R.frozenSmoothing_of_mem _ hx y

theorem exitRule_smoothing_of_notMem {n : ℕ} {x : Fin n → E}
    (hx : x ∉ stoppedBy (exitEvent (R.predictiveMean g) z) n) (y : E) :
    (R.exitRule ha hg z).smoothing n (x, y) = R.smoothing n (x, y) :=
  R.frozenSmoothing_of_notMem _ hx y




theorem exitRule_stopped_iff {n : ℕ} {x : Fin n → E} :
    x ∈ stoppedBy (exitEvent (R.predictiveMean g) z) n ↔ ∃ i, ∃ hi : i ≤ n,
      restrictHistory hi x ∈ exitEvent ((R.exitRule ha hg z).predictiveMean g) z i := by
  classical
  constructor
  · intro hx
    have hex := mem_stoppedBy_iff.1 hx
    obtain ⟨hi, hmem⟩ := Nat.find_spec hex
    have hmin (l : ℕ) (hl : l < Nat.find hex) (hln : l ≤ n) :
        restrictHistory hln x ∉ stoppedBy (exitEvent (R.predictiveMean g) z) l := by
      rw [mem_stoppedBy_iff]
      rintro ⟨r, hr, h⟩
      exact Nat.find_min hex (hr.trans_lt hl) ⟨hr.trans hln, h⟩
    refine ⟨Nat.find hex, hi, ?_⟩
    generalize Nat.find hex = i at hi hmem hmin ⊢
    obtain ⟨k, hk, hrep, hz⟩ := hmem
    refine ⟨k, hk, hrep, ?_⟩
    have h1 : (R.exitRule ha hg z).predictiveMean g i (restrictHistory hi x) =
        R.predictiveMean g i (restrictHistory hi x) := by
      cases i with
      | zero => exact absurd hk (Nat.not_lt_zero k)
      | succ i =>
        rw [predictiveMean, predictiveMean, R.exitRule_opinion_succ_of_notMem ha hg]
        exact hmin i i.lt_succ_self (i.le_succ.trans hi)
    have h2 : (R.exitRule ha hg z).predictiveMean g k (restrictHistory hk.le (restrictHistory hi x))
        = R.predictiveMean g k (restrictHistory hk.le (restrictHistory hi x)) := by
      rw [predictiveMean, predictiveMean, R.exitRule_opinion_of_injective ha hg hrep.1]
    rw [h1, h2]
    exact hz
  · rintro ⟨i, hi, k, hk, hrep, hz⟩
    by_contra hx
    have hnot (l : ℕ) (hl : l ≤ n) :
        restrictHistory hl x ∉ stoppedBy (exitEvent (R.predictiveMean g) z) l := by
      intro h
      obtain ⟨r, hr, h⟩ := mem_stoppedBy_iff.1 h
      exact hx (mem_stoppedBy_iff.2 ⟨r, hr.trans hl, h⟩)
    refine hnot i hi (mem_stoppedBy_iff.2 ⟨i, le_rfl, k, hk, hrep, ?_⟩)
    have h1 : (R.exitRule ha hg z).predictiveMean g i (restrictHistory hi x) =
        R.predictiveMean g i (restrictHistory hi x) := by
      rw [predictiveMean, predictiveMean, R.exitRule_opinion_of_notMem ha hg (hnot i hi)]
    have h2 : (R.exitRule ha hg z).predictiveMean g k (restrictHistory hk.le (restrictHistory hi x))
        = R.predictiveMean g k (restrictHistory hk.le (restrictHistory hi x)) := by
      rw [predictiveMean, predictiveMean, R.exitRule_opinion_of_injective ha hg hrep.1]
    rw [h1, h2] at hz
    exact hz




theorem exitRule_stopped_iff_of_repeat {n m : ℕ} (hn : n < m) {x : Fin m → E}
    (hx : FirstRepeat hn x) :
    x ∈ stoppedBy (exitEvent (R.predictiveMean g) z) m ↔
      z ≤ √n * |(R.exitRule ha hg z).predictiveMean g m x -
        (R.exitRule ha hg z).predictiveMean g n (restrictHistory hn.le x)| := by
  induction m with
  | zero => exact absurd hn (Nat.not_lt_zero n)
  | succ m ih =>
    by_cases h0 : initHistory m x ∈ stoppedBy (exitEvent (R.predictiveMean g) z) m
    · have h1 : n < m := by
        refine lt_of_le_of_ne (Nat.lt_succ_iff.1 hn) ?_
        rintro rfl
        exact notMem_stoppedBy_of_injective hx.1 h0
      have h2 := (ih h1 (x := initHistory m x) hx).1 h0
      refine iff_of_true (Or.inl h0) ?_
      rw [predictiveMean, R.exitRule_opinion_succ_of_mem ha hg h0]
      exact h2
    · rw [mem_stoppedBy_succ, or_iff_right h0, mem_exitEvent_iff hx]
      have h1 : (R.exitRule ha hg z).predictiveMean g (m + 1) x = R.predictiveMean g (m + 1) x := by
        rw [predictiveMean, predictiveMean, R.exitRule_opinion_succ_of_notMem ha hg h0]
      have h2 : (R.exitRule ha hg z).predictiveMean g n (restrictHistory hn.le x) =
          R.predictiveMean g n (restrictHistory hn.le x) := by
        rw [predictiveMean, predictiveMean, R.exitRule_opinion_of_injective ha hg hx.1]
      rw [h1, h2]

end HarmonicRule

end CovarianceLoss.GaussianInterval
