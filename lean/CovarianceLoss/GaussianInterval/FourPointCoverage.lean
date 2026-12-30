import CovarianceLoss.GaussianInterval.FiniteCoverage
import CovarianceLoss.GaussianInterval.FourPoint
import CovarianceLoss.GaussianInterval.PolyaExit











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

 
theorem binomial_half_apply (n : ℕ) {p : unitInterval} (hp : (p : ℝ) = 1 / 2) (G : Set ℕ)
    [DecidablePred (· ∈ G)] : binomial n p G =
      ENNReal.ofReal (((∑ k ∈ Finset.range (n + 1) with k ∈ G, n.choose k : ℕ) : ℝ) / 2 ^ n) := by
  rw [← ofReal_measureReal, ← integral_indicator_one (to_countable G).measurableSet,
    integral_binomial, ← Nat.range_succ_eq_Iic, Finset.sum_filter, Nat.cast_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : k + (n - k) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  rw [hp, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add, h1, one_div, inv_pow,
    smul_eq_mul]
  by_cases h2 : k ∈ G
  · rw [indicator_of_mem h2, ite_eq_left h2, Pi.one_apply, mul_one, div_eq_mul_inv]
  · rw [indicator_of_notMem h2, ite_eq_right h2, mul_zero, Nat.cast_zero, zero_div]

 
def upperCount (n k : ℕ) : ℕ := ∑ j ∈ Finset.Ico (k + 1) (n + 2), (n + 1).choose j

namespace FourPoint

variable {t : ℝ} [ht : Fact (1 < t)] {a : ℝ} (ha : 0 < a)

noncomputable instance decidableMemPos :
    DecidablePred (· ∈ (isPos ⁻¹' {true} : Set (FourPoint t))) :=
  fun x => decEq (isPos x) true

omit ht in
theorem hitCount_eq_posCount {n : ℕ} (x : Fin n → FourPoint t) :
    hitCount (isPos ⁻¹' {true}) x = posCount x :=
  rfl

theorem keeps_rule : (rule t ha).Keeps (isPos (t := t)) :=
  HarmonicRule.keeps_ofCellKernel ha (isCellKernel (t := t)) fun x =>
    HarmonicRule.partitionKernel_ae_cell x

theorem initialWeight_rule : (rule t ha).initialWeight (isPos ⁻¹' {true}) = 1 / 2 := by
  have h1 := opinion_pos ha 0 (Fin.elim0 : Fin 0 → FourPoint t)
  have h2 : posCount (Fin.elim0 : Fin 0 → FourPoint t) = 0 := by simp [posCount]
  rw [posMass, h2, Nat.cast_zero, add_zero, add_zero, div_div, mul_comm, ← div_div,
    div_self ha.ne'] at h1
  exact h1

theorem cellMean_value_eq (y : FourPoint t) : cellMean (kernel t) value y =
    -((t + 1) / 2) + (t + 1) * (isPos ⁻¹' {true}).indicator 1 y := by
  rw [cellMean_value]
  by_cases h : isPos y = true
  · rw [ite_eq_left h, indicator_of_mem (show y ∈ isPos ⁻¹' {true} from h), Pi.one_apply]
    ring
  · rw [ite_eq_right h, indicator_of_notMem (show y ∉ isPos ⁻¹' {true} from h)]
    ring

 
theorem terminalLaw_value_eq (n : ℕ) (x : Fin n → FourPoint t) :
    (rule t ha).terminalLaw value n x =
      ((rule t ha).terminalLaw ((isPos ⁻¹' {true}).indicator 1) n x).map
        fun z => -((t + 1) / 2) + (t + 1) * z := by
  have hbound (y : FourPoint t) : |(isPos ⁻¹' {true}).indicator (1 : FourPoint t → ℝ) y| ≤ 1 := by
    by_cases hy : y ∈ isPos ⁻¹' {true}
    · rw [indicator_of_mem hy, Pi.one_apply, abs_one]
    · rw [indicator_of_notMem hy, abs_zero]
      exact zero_le_one
  have h1 := HarmonicRule.terminalLaw_cellMean ha (isCellKernel (t := t)) measurable_value
    abs_value_le n x
  rw [show cellMean (kernel t) value = fun y => -((t + 1) / 2) +
    (t + 1) * (isPos ⁻¹' {true}).indicator 1 y from funext cellMean_value_eq] at h1
  exact h1.symm.trans (HarmonicRule.terminalLaw_affine _ ha (measurable_of_countable _) hbound _ _
    n x)



theorem terminalLaw_isPos (n : ℕ) (x : Fin n → FourPoint t) :
    (rule t ha).terminalLaw ((isPos ⁻¹' {true}).indicator 1) n x =
      betaMeasure (a / 2 + posCount x) (a / 2 + (n - posCount x : ℕ)) := by
  have h1 := initialWeight_rule (t := t) ha
  have h2 := (keeps_rule (t := t) ha).terminalLaw_cell_eq ha measurable_isPos true
    (by rw [h1]; norm_num) (by rw [h1]; norm_num) x
  rw [h2, h1, hitCount_eq_posCount, show a * (1 / 2) = a / 2 by ring,
    show a * (1 - 1 / 2) = a / 2 by ring]



theorem terminalLaw_value (n : ℕ) (x : Fin n → FourPoint t) :
    (rule t ha).terminalLaw value n x =
      (betaMeasure (a / 2 + posCount x) (a / 2 + (n - posCount x : ℕ))).map
        fun u => (t + 1) / 2 * (2 * u - 1) := by
  rw [terminalLaw_value_eq, terminalLaw_isPos]
  congr 1
  funext u
  ring

 
theorem zero_mem_equalTailed_iff {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ)
    (x : Fin n → FourPoint t) :
    ∫ y, value y ∂(law t) ∈ equalTailed ((rule t ha).terminalLaw value n x) α ↔
      α / 2 ≤ (betaMeasure (a / 2 + posCount x) (a / 2 + (n - posCount x : ℕ))).real
          (Iic (1 / 2)) ∧
        (betaMeasure (a / 2 + posCount x) (a / 2 + (n - posCount x : ℕ))).real (Iic (1 / 2)) ≤
          1 - α / 2 := by
  have h1 : (0 : ℝ) < t + 1 := by linarith [ht.out]
  have h2 := mem_equalTailed_map_betaMeasure (a := a / 2 + posCount x)
    (b := a / 2 + (n - posCount x : ℕ)) (by positivity) (by positivity)
    (u := 1 / 2) (m := -((t + 1) / 2)) ⟨by norm_num, by norm_num⟩ hα h1
  rw [← h2, terminalLaw_value_eq, terminalLaw_isPos, integral_value.1,
    show -((t + 1) / 2) + (t + 1) * (1 / 2) = 0 by ring]

 
theorem coverageProb_zero {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    coverageProb (law t) value ((rule t ha).terminalLaw value) n 0 α =
      binomial n ⟨(law t).real (isPos ⁻¹' {true}), measureReal_nonneg, measureReal_le_one⟩ {k : ℕ |
        α / 2 ≤ (betaMeasure (a / 2 + k) (a / 2 + (n - k : ℕ))).real (Iic (1 / 2)) ∧
        (betaMeasure (a / 2 + k) (a / 2 + (n - k : ℕ))).real (Iic (1 / 2)) ≤ 1 - α / 2} := by
  have h1 := initialWeight_rule (t := t) ha
  have h2 := (keeps_rule (t := t) ha).coverageProb_zero ha measurable_isPos true
    (by rw [h1]; norm_num) (by rw [h1]; norm_num) (by linarith [ht.out]) (terminalLaw_value_eq ha)
    (law t) (u := 1 / 2) ⟨by norm_num, by norm_num⟩ (by rw [integral_value.1]; ring) hα n
  rw [h2, h1, show a * (1 / 2) = a / 2 by ring, show a * (1 - 1 / 2) = a / 2 by ring]




theorem coverageProb_two {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    coverageProb (law t) value ((rule t two_pos).terminalLaw value) n 0 α =
      ENNReal.ofReal (((∑ k ∈ Finset.range (n + 1) with
        α / 2 ≤ (upperCount n k : ℝ) / 2 ^ (n + 1) ∧
          (upperCount n k : ℝ) / 2 ^ (n + 1) ≤ 1 - α / 2, n.choose k : ℕ) : ℝ) / 2 ^ n) := by
  classical
  rw [coverageProb_zero two_pos hα n,
    binomial_half_apply n (p := ⟨(law t).real (isPos ⁻¹' {true}), measureReal_nonneg,
      measureReal_le_one⟩) law_description.2.1]
  congr 4
  refine Finset.filter_congr fun k hk => ?_
  have h1 : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h2 := betaMeasure_real_Iic_half h1
  rw [mem_ofPred_eq, div_self two_ne_zero, add_comm (1 : ℝ), add_comm (1 : ℝ), h2]
  rfl

section PlainUrn

 
noncomputable def fairCoin : Measure Bool := uniformOn univ

instance : IsProbabilityMeasure fairCoin := instIsProbabilityMeasure_uniformOn_univ

 
def coinSign (b : Bool) : ℝ := if b then 1 else -1

theorem integral_fairCoin (g : Bool → ℝ) : ∫ b, g b ∂fairCoin = (g true + g false) / 2 := by
  have h := integral_uniformOn (Finset.univ : Finset Bool) g
  rw [Finset.coe_univ] at h
  rw [fairCoin, h, Finset.card_univ, Fintype.card_bool, Fintype.sum_bool]
  push_cast
  ring

theorem fairCoin_real_true : fairCoin.real (id ⁻¹' {true}) = 1 / 2 := by
  rw [← integral_indicator_one (toFinite _).measurableSet, integral_fairCoin,
    indicator_of_mem (by simp), indicator_of_notMem (by simp), Pi.one_apply, add_zero]

 
noncomputable abbrev plainUrn (ha : 0 < a) : HarmonicRule Bool a :=
  HarmonicRule.polyaRule fairCoin ha

theorem keeps_plainUrn : (plainUrn ha).Keeps (id : Bool → Bool) :=
  HarmonicRule.keeps_ofCellKernel ha (isCellKernel_id fairCoin) fun x => by
    rw [Kernel.id_apply, ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)]

theorem coinSign_eq (b : Bool) :
    coinSign b = -1 + 2 * (id ⁻¹' {true} : Set Bool).indicator 1 b := by
  cases b
  · rw [indicator_of_notMem (by simp), coinSign]
    norm_num
  · rw [indicator_of_mem (by simp), coinSign, Pi.one_apply]
    norm_num



theorem coverageProb_eq_plainUrn {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    coverageProb (law t) value ((rule t ha).terminalLaw value) n 0 α =
      coverageProb fairCoin coinSign ((plainUrn ha).terminalLaw coinSign) n 0 α := by
  have h1 : (plainUrn ha).initialWeight (id ⁻¹' {true}) = 1 / 2 :=
    (HarmonicRule.initialWeight_ofCellKernel ha (isCellKernel_id fairCoin) _).trans
      fairCoin_real_true
  have hbound (b : Bool) : |(id ⁻¹' {true} : Set Bool).indicator (1 : Bool → ℝ) b| ≤ 1 := by
    cases b
    · rw [indicator_of_notMem (by simp), abs_zero]
      exact zero_le_one
    · rw [indicator_of_mem (by simp), Pi.one_apply, abs_one]
  have h2 (n : ℕ) (x : Fin n → Bool) : (plainUrn ha).terminalLaw coinSign n x =
      ((plainUrn ha).terminalLaw ((id ⁻¹' {true}).indicator 1) n x).map fun z => -1 + 2 * z := by
    rw [show coinSign = fun b => -1 + 2 * (id ⁻¹' {true} : Set Bool).indicator 1 b from
      funext coinSign_eq]
    exact HarmonicRule.terminalLaw_affine _ ha (measurable_of_countable _) hbound _ _ n x
  have h3 := (keeps_plainUrn ha).coverageProb_zero ha measurable_id true (by rw [h1]; norm_num)
    (by rw [h1]; norm_num) two_pos h2 fairCoin (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    (by rw [integral_fairCoin, coinSign, coinSign]; norm_num) hα n
  have h4 : (⟨(law t).real (isPos ⁻¹' {true}), measureReal_nonneg, measureReal_le_one⟩ :
      unitInterval) = ⟨fairCoin.real (id ⁻¹' {true}), measureReal_nonneg, measureReal_le_one⟩ :=
    Subtype.ext ((law_description.2.1).trans fairCoin_real_true.symm)
  rw [coverageProb_zero ha hα n, h3, h1, h4, show a * (1 / 2) = a / 2 by ring,
    show a * (1 - 1 / 2) = a / 2 by ring]

end PlainUrn

end FourPoint

end CovarianceLoss.GaussianInterval
