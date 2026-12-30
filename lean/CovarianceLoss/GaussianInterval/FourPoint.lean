import CovarianceLoss.GaussianInterval.PartitionKernel













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

 
abbrev FourPoint (t : ℝ) : Type := {x : ℝ // x ∈ ({-t, -1, 1, t} : Finset ℝ)}

namespace FourPoint

variable {t : ℝ}

 
def negFar (t : ℝ) : FourPoint t := ⟨-t, by simp⟩

 
def negNear (t : ℝ) : FourPoint t := ⟨-1, by simp⟩

 
def posNear (t : ℝ) : FourPoint t := ⟨1, by simp⟩

 
def posFar (t : ℝ) : FourPoint t := ⟨t, by simp⟩

instance : Nonempty (FourPoint t) := ⟨posNear t⟩

theorem cases (x : FourPoint t) :
    x = negFar t ∨ x = negNear t ∨ x = posNear t ∨ x = posFar t := by
  obtain ⟨x, hx⟩ := x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

 
def value (x : FourPoint t) : ℝ := x

theorem measurable_value : Measurable (value (t := t)) :=
  measurable_subtypeVal

 
noncomputable def isPos (x : FourPoint t) : Bool := decide (0 < (x : ℝ))

variable [ht : Fact (1 < t)]

theorem isPos_eq_true_iff (x : FourPoint t) : isPos x = true ↔ x = posNear t ∨ x = posFar t := by
  have h1 := ht.out
  rw [isPos, decide_eq_true_iff]
  constructor
  · intro hx
    rcases x.cases with rfl | rfl | rfl | rfl
    · exact absurd hx (not_lt.2 (by simp only [negFar]; linarith))
    · exact absurd hx (not_lt.2 (by simp only [negNear]; linarith))
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · simp only [posNear]
      exact zero_lt_one
    · simp only [posFar]
      linarith

theorem isPos_eq_false_iff (x : FourPoint t) : isPos x = false ↔ x = negNear t ∨ x = negFar t := by
  have h1 := ht.out
  rw [isPos, decide_eq_false_iff_not, not_lt]
  constructor
  · intro hx
    rcases x.cases with rfl | rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact absurd hx (not_le.2 (by simp only [posNear]; exact zero_lt_one))
    · exact absurd hx (not_le.2 (by simp only [posFar]; linarith))
  · rintro (rfl | rfl)
    · simp only [negNear]
      linarith
    · simp only [negFar]
      linarith

theorem abs_value_le (x : FourPoint t) : |value x| ≤ t := by
  have h1 := ht.out
  rcases x.cases with rfl | rfl | rfl | rfl <;>
    simp only [value, negFar, negNear, posNear, posFar, abs_neg, abs_one] <;>
    first
      | exact (abs_of_pos (by linarith)).le
      | exact h1.le

theorem negNear_ne_negFar : negNear t ≠ negFar t := fun h => by
  have h1 := ht.out
  have h2 : (-1 : ℝ) = -t := congrArg Subtype.val h
  linarith

theorem posNear_ne_posFar : posNear t ≠ posFar t := fun h => by
  have h1 := ht.out
  have h2 : (1 : ℝ) = t := congrArg Subtype.val h
  linarith

theorem isPos_posNear : isPos (posNear t) = true := (isPos_eq_true_iff _).2 (Or.inl rfl)

theorem isPos_posFar : isPos (posFar t) = true := (isPos_eq_true_iff _).2 (Or.inr rfl)

theorem isPos_negNear : isPos (negNear t) = false := (isPos_eq_false_iff _).2 (Or.inl rfl)

theorem isPos_negFar : isPos (negFar t) = false := (isPos_eq_false_iff _).2 (Or.inr rfl)

omit ht in
theorem univ_eq : (Finset.univ : Finset (FourPoint t)) =
    {posNear t, posFar t} ∪ {negNear t, negFar t} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases x.cases with h | h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)

theorem sum_univ (g : FourPoint t → ℝ) :
    ∑ x, g x = g (posNear t) + g (posFar t) + (g (negNear t) + g (negFar t)) := by
  have h1 : Disjoint ({posNear t, posFar t} : Finset (FourPoint t)) {negNear t, negFar t} := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h2 := (isPos_eq_true_iff x).2 (by simpa using hx)
    have h3 := (isPos_eq_false_iff x).2 (by simpa using hx')
    rw [h2] at h3
    exact Bool.noConfusion h3
  rw [univ_eq, Finset.sum_union h1, Finset.sum_pair posNear_ne_posFar,
    Finset.sum_pair negNear_ne_negFar]

omit ht in
 
noncomputable def base (t : ℝ) : Measure (FourPoint t) := uniformOn univ

omit ht in
instance : IsProbabilityMeasure (base t) := instIsProbabilityMeasure_uniformOn_univ

 
noncomputable def magnitudeMass (t : ℝ) (x : FourPoint t) : ℝ :=
  if |(x : ℝ)| = t then 1 / (t + 1) else t / (t + 1)

 
noncomputable def law (t : ℝ) : Measure (FourPoint t) :=
  ∑ x, ENNReal.ofReal (1 / 2 * magnitudeMass t x) • Measure.dirac x

omit ht in
theorem abs_negFar (h : 1 < t) : |((negFar t : FourPoint t) : ℝ)| = t := by
  simp only [negFar, abs_neg]
  exact abs_of_pos (by linarith)

theorem magnitudeMass_eq : magnitudeMass t (posNear t) = t / (t + 1) ∧
    magnitudeMass t (posFar t) = 1 / (t + 1) ∧ magnitudeMass t (negNear t) = t / (t + 1) ∧
      magnitudeMass t (negFar t) = 1 / (t + 1) := by
  have h1 := ht.out
  refine ⟨ite_eq_right ?_, ite_eq_left ?_, ite_eq_right ?_, ite_eq_left (abs_negFar h1)⟩
  · simp only [posNear, abs_one]
    exact h1.ne
  · simp only [posFar]
    exact abs_of_pos (by linarith)
  · simp only [negNear, abs_neg, abs_one]
    exact h1.ne

theorem magnitudeMass_pos (x : FourPoint t) : 0 < magnitudeMass t x := by
  have h1 := ht.out
  have h2 : 0 < t := by linarith
  rw [magnitudeMass]
  split_ifs <;> positivity

theorem integral_law (g : FourPoint t → ℝ) :
    ∫ y, g y ∂(law t) = (t * (g (posNear t) + g (negNear t)) + (g (posFar t) + g (negFar t))) /
      (2 * (t + 1)) := by
  have h1 := ht.out
  have h2 : t + 1 ≠ 0 := by linarith
  have hi (x : FourPoint t) : Integrable g
      (ENNReal.ofReal (1 / 2 * magnitudeMass t x) • Measure.dirac x) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [law, integral_finsetSum_measure fun x _ => hi x]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [sum_univ]
  have h3 (x : FourPoint t) : (ENNReal.ofReal (1 / 2 * magnitudeMass t x)).toReal =
      1 / 2 * magnitudeMass t x :=
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (magnitudeMass_pos x).le)
  obtain ⟨h4, h5, h6, h7⟩ := magnitudeMass_eq (t := t)
  rw [h3, h3, h3, h3, h4, h5, h6, h7]
  field_simp
  ring

omit ht in
theorem law_singleton (x : FourPoint t) :
    law t {x} = ENNReal.ofReal (1 / 2 * magnitudeMass t x) := by
  rw [law, sum_apply, Finset.sum_eq_single x]
  · rw [smul_apply, Measure.dirac_apply_of_mem (mem_singleton x), smul_eq_mul, mul_one]
  · intro y _ hy
    rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton x),
      indicator_of_notMem (by simpa using hy), smul_eq_mul, mul_zero]
  · exact fun h => absurd (Finset.mem_univ x) h

instance : IsProbabilityMeasure (law t) := by
  refine ⟨?_⟩
  have h1 := ht.out
  have h2 : t + 1 ≠ 0 := by linarith
  have h3 (x : FourPoint t) : 0 ≤ 1 / 2 * magnitudeMass t x :=
    mul_nonneg (by norm_num) (magnitudeMass_pos x).le
  rw [law, sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => h3 x, sum_univ]
  obtain ⟨h4, h5, h6, h7⟩ := magnitudeMass_eq (t := t)
  rw [h4, h5, h6, h7, ← ENNReal.ofReal_one]
  congr 1
  field_simp
  ring



theorem law_description : (isPos (t := t)) ⟂ᵢ[law t] (fun x : FourPoint t => |(x : ℝ)|) ∧
    (law t).real {x | isPos x = true} = 1 / 2 ∧ (law t).real {x | |(x : ℝ)| = t} = 1 / (t + 1) ∧
      (law t).real {x | |(x : ℝ)| = 1} = t / (t + 1) := by
  have h1 := ht.out
  have h2 : t + 1 ≠ 0 := by linarith
  have h3 : |((posNear t : FourPoint t) : ℝ)| = 1 := abs_one
  have h4 : |((negNear t : FourPoint t) : ℝ)| = 1 := by simp only [negNear, abs_neg, abs_one]
  have h5 : |((posFar t : FourPoint t) : ℝ)| = t := abs_of_pos (by simp only [posFar]; linarith)
  have h6 := abs_negFar h1
  have hi (S : Set (FourPoint t)) : (law t).real S = ∫ y, S.indicator 1 y ∂(law t) :=
    (integral_indicator_one (toFinite S).measurableSet).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (indepFun_iff_integral_comp_mul (hfm := measurable_of_countable _)
      (hgm := measurable_of_countable _)).2 fun {φ ψ} _ _ _ _ => ?_
    rw [integral_law, integral_law, integral_law]
    simp only [Pi.mul_apply, Function.comp_apply, h3, h4, h5, h6, isPos_posNear, isPos_posFar,
      isPos_negNear, isPos_negFar]
    field_simp
    ring
  · rw [hi, integral_law]
    simp only [indicator_apply, mem_ofPred_eq, isPos_posNear, isPos_posFar, isPos_negNear,
      isPos_negFar, Bool.false_eq_true, ite_true, ite_false, Pi.one_apply]
    field_simp
    ring
  · rw [hi, integral_law]
    simp only [indicator_apply, mem_ofPred_eq, h3, h4, h5, h6, h1.ne, ite_true, ite_false,
      Pi.one_apply]
    field_simp
    ring
  · rw [hi, integral_law]
    simp only [indicator_apply, mem_ofPred_eq, h3, h4, h5, h6, h1.ne', ite_true, ite_false,
      Pi.one_apply]
    field_simp
    ring

 
theorem full_support (x : FourPoint t) : base t {x} ≠ 0 ∧ law t {x} ≠ 0 := by
  constructor
  · rw [base, Ne, uniformOn_eq_zero_iff finite_univ, univ_inter]
    exact Nonempty.ne_empty (singleton_nonempty x)
  · rw [law_singleton]
    exact (ENNReal.ofReal_pos.2 (mul_pos (by norm_num) (magnitudeMass_pos x))).ne'

omit ht in
theorem measurable_isPos : Measurable (isPos (t := t)) :=
  measurable_of_countable _

instance : PositiveCells (base t) (isPos (t := t)) where
  measurable := measurable_isPos
  ne_zero j := by
    rw [base, Ne, uniformOn_eq_zero_iff finite_univ, univ_inter]
    cases j
    · exact Nonempty.ne_empty ⟨negNear t, isPos_negNear⟩
    · exact Nonempty.ne_empty ⟨posNear t, isPos_posNear⟩

 
noncomputable def kernel (t : ℝ) [Fact (1 < t)] : Kernel (FourPoint t) (FourPoint t) :=
  partitionKernel (base t) isPos

noncomputable instance : IsMarkovKernel (kernel t) :=
  inferInstanceAs (IsMarkovKernel (partitionKernel (base t) isPos))

theorem isCellKernel : IsCellKernel (base t) (kernel t) :=
  isCellKernel_partitionKernel (base t) isPos

theorem kernel_apply_pos {x : FourPoint t} (hx : isPos x = true) :
    kernel t x = uniformOn (({posNear t, posFar t} : Finset (FourPoint t)) : Set _) := by
  rw [kernel, partitionKernel_apply, base, uniformOn_univ_cond, hx]
  congr 1
  ext y
  rw [mem_preimage, mem_singleton_iff, isPos_eq_true_iff]
  simp

theorem kernel_apply_neg {x : FourPoint t} (hx : isPos x = false) :
    kernel t x = uniformOn (({negNear t, negFar t} : Finset (FourPoint t)) : Set _) := by
  rw [kernel, partitionKernel_apply, base, uniformOn_univ_cond, hx]
  congr 1
  ext y
  rw [mem_preimage, mem_singleton_iff, isPos_eq_false_iff]
  simp

theorem integral_kernel (g : FourPoint t → ℝ) (x : FourPoint t) : ∫ y, g y ∂(kernel t x) =
    if isPos x then (g (posNear t) + g (posFar t)) / 2 else (g (negNear t) + g (negFar t)) / 2 := by
  cases hx : isPos x
  · rw [kernel_apply_neg hx, integral_uniformOn, Finset.sum_pair negNear_ne_negFar,
      Finset.card_pair negNear_ne_negFar, ite_eq_right Bool.false_ne_true]
    push_cast
    ring
  · rw [kernel_apply_pos hx, integral_uniformOn, Finset.sum_pair posNear_ne_posFar,
      Finset.card_pair posNear_ne_posFar, ite_eq_left rfl]
    push_cast
    ring

 
theorem cellMean_value (x : FourPoint t) :
    cellMean (kernel t) value x = if isPos x then (t + 1) / 2 else -((t + 1) / 2) := by
  rw [cellMean, integral_kernel]
  simp only [value, posNear, posFar, negNear, negFar]
  split_ifs <;> ring

 
theorem cellVariance_value (x : FourPoint t) :
    cellVariance (kernel t) value x = (t - 1) ^ 2 / 4 := by
  rw [cellVariance, variance_eq_integral measurable_value.aemeasurable]
  have h1 := cellMean_value x
  rw [cellMean] at h1
  rw [h1, integral_kernel]
  simp only [value, posNear, posFar, negNear, negFar]
  split_ifs <;> ring

 
theorem integral_value : ∫ y, value y ∂(law t) = 0 ∧
    ∫ y, cellMean (kernel t) value y ∂(law t) = 0 := by
  constructor
  · rw [integral_law]
    simp only [value, posNear, posFar, negNear, negFar]
    ring
  · rw [integral_law, cellMean_value, cellMean_value, cellMean_value, cellMean_value,
      isPos_posNear, isPos_posFar, isPos_negNear, isPos_negFar]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring

 
theorem variance_value : Var[value; law t] = t := by
  have h1 := ht.out
  have h2 : t + 1 ≠ 0 := by linarith
  rw [variance_eq_integral measurable_value.aemeasurable, integral_value.1, integral_law]
  simp only [value, posNear, posFar, negNear, negFar]
  field_simp
  ring

 
theorem covariance_value : cov[cellMean (kernel t) value, value; law t] = Var[value; law t] := by
  have h1 := ht.out
  have h2 : t + 1 ≠ 0 := by linarith
  rw [variance_value, covariance, integral_value.1, integral_value.2, integral_law, cellMean_value,
    cellMean_value, cellMean_value, cellMean_value, isPos_posNear, isPos_posFar, isPos_negNear,
    isPos_negFar]
  simp only [ite_true, Bool.false_eq_true, ite_false, value, posNear, posFar, negNear, negFar]
  field_simp
  ring

 
theorem variance_cellMean_value :
    Var[cellMean (kernel t) value; law t] = ((t + 1) / 2) ^ 2 := by
  have h1 := ht.out
  have h2 : t + 1 ≠ 0 := by linarith
  rw [variance_eq_integral (measurable_cellMean measurable_value).aemeasurable, integral_value.2,
    integral_law, cellMean_value, cellMean_value, cellMean_value, cellMean_value, isPos_posNear,
    isPos_posFar, isPos_negNear, isPos_negFar]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  field_simp
  ring

 
theorem integral_sq_sub : ∫ y, (cellMean (kernel t) value y - value y) ^ 2 ∂(law t) =
    (t - 1) ^ 2 / 4 := by
  have h1 := ht.out
  have h2 : t + 1 ≠ 0 := by linarith
  rw [integral_law, cellMean_value, cellMean_value, cellMean_value, cellMean_value, isPos_posNear,
    isPos_posFar, isPos_negNear, isPos_negFar]
  simp only [ite_true, Bool.false_eq_true, ite_false, value, posNear, posFar, negNear, negFar]
  field_simp
  ring

 
theorem integral_base (g : FourPoint t → ℝ) : ∫ y, g y ∂(base t) =
    (g (posNear t) + g (posFar t) + (g (negNear t) + g (negFar t))) / 4 := by
  have h1 : ((Finset.univ : Finset (FourPoint t)).card : ℝ) = 4 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, sum_univ]
    norm_num
  rw [base, ← Finset.coe_univ, integral_uniformOn, h1, sum_univ]
  ring

variable {a : ℝ} (ha : 0 < a)

 
noncomputable def rule (t : ℝ) [Fact (1 < t)] (ha : 0 < a) : HarmonicRule (FourPoint t) a :=
  HarmonicRule.ofCellKernel ha (isCellKernel (t := t))

 
theorem comp_opinion (n : ℕ) (x : Fin n → FourPoint t) :
    kernel t ∘ₘ (rule t ha).opinion n x = (rule t ha).opinion n x :=
  HarmonicRule.comp_ofCellKernel_opinion ha isCellKernel n x

 
noncomputable def posCount {n : ℕ} (x : Fin n → FourPoint t) : ℕ :=
  (Finset.univ.filter fun i => isPos (x i) = true).card

 
noncomputable def posMass (a : ℝ) {n : ℕ} (x : Fin n → FourPoint t) : ℝ :=
  (a / 2 + posCount x) / (a + n)

omit ht in
theorem abs_ite_le (x : FourPoint t) : |if isPos x then (1 : ℝ) else 0| ≤ 1 := by
  split_ifs <;> norm_num

 
theorem opinion_pos (n : ℕ) (x : Fin n → FourPoint t) :
    ((rule t ha).opinion n x).real {y | isPos y = true} = posMass a x := by
  have hm : Measurable fun y : FourPoint t => if isPos y then (1 : ℝ) else 0 :=
    measurable_of_countable _
  have h1 : (fun y : FourPoint t => if isPos y then (1 : ℝ) else 0) =
      {y | isPos y = true}.indicator 1 := by
    funext y
    simp [indicator_apply]
  have h2 (y : FourPoint t) : cellMean (kernel t)
      (fun y : FourPoint t => if isPos y then (1 : ℝ) else 0) y = if isPos y then 1 else 0 := by
    rw [cellMean, integral_kernel, isPos_posNear, isPos_posFar, isPos_negNear, isPos_negFar]
    norm_num
  have h3 := HarmonicRule.integral_ofCellKernel_opinion ha (isCellKernel (t := t)) hm abs_ite_le n x
  have hn : (0 : ℝ) < a + n := by positivity
  rw [integral_base, isPos_posNear, isPos_posFar, isPos_negNear, isPos_negFar,
    Finset.sum_congr rfl fun i _ => h2 (x i), Finset.sum_boole] at h3
  rw [← integral_indicator_one (toFinite _).measurableSet, ← h1]
  refine h3.trans ?_
  rw [posMass, posCount]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  field_simp
  ring

 
theorem integral_opinion_value (n : ℕ) (x : Fin n → FourPoint t) :
    ∫ y, value y ∂((rule t ha).opinion n x) = (t + 1) / 2 * (2 * posMass a x - 1) := by
  have hn : (0 : ℝ) < a + n := by positivity
  have h1 (y : FourPoint t) : cellMean (kernel t) value y =
      (t + 1) / 2 * (2 * (if isPos y then 1 else 0) - 1) := by
    rw [cellMean_value]
    split_ifs <;> ring
  have h2 := HarmonicRule.integral_ofCellKernel_opinion ha (isCellKernel (t := t))
    measurable_value abs_value_le n x
  rw [integral_base, Finset.sum_congr rfl fun i _ => h1 (x i), ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole] at h2
  refine h2.trans ?_
  simp only [value, posNear, posFar, negNear, negFar, posMass, posCount, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp
  ring

 
theorem integral_opinion_value_eq_empMean (n : ℕ) (x : Fin n → FourPoint t) :
    ∫ y, value y ∂((rule t ha).opinion n x) =
      n / (a + n) * empMean (cellMean (kernel t) value) n x := by
  have h2 := HarmonicRule.integral_ofCellKernel_opinion ha (isCellKernel (t := t))
    measurable_value abs_value_le n x
  refine h2.trans ?_
  rw [integral_base, empMean]
  simp only [value, posNear, posFar, negNear, negFar]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_div, zero_mul]
    ring
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have hn2 : (0 : ℝ) < a + n := by positivity
    field_simp
    ring

 
theorem integral_opinion_sq (n : ℕ) (x : Fin n → FourPoint t) :
    ∫ y, value y ^ 2 ∂((rule t ha).opinion n x) = t + 2 * ((t - 1) ^ 2 / 4) := by
  have h1 := ht.out
  have hn : (0 : ℝ) < a + n := by positivity
  have h2 (y : FourPoint t) : cellMean (kernel t) (fun y => value y ^ 2) y = (1 + t ^ 2) / 2 := by
    rw [cellMean, integral_kernel]
    simp only [value, posNear, posFar, negNear, negFar]
    split_ifs <;> ring
  have h3 : ∀ y : FourPoint t, |value y ^ 2| ≤ t ^ 2 := fun y => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_value_le y) 2
  have h4 := HarmonicRule.integral_ofCellKernel_opinion ha (isCellKernel (t := t))
    (measurable_value.pow_const 2) h3 n x
  rw [integral_base, Finset.sum_congr rfl fun i _ => h2 (x i)] at h4
  refine h4.trans ?_
  simp only [value, posNear, posFar, negNear, negFar, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

 
theorem futureLoss_value (n : ℕ) (x : Fin n → FourPoint t) :
    (rule t ha).futureLoss value n x = n * ((t - 1) ^ 2 / 4) / (a + n + 1) := by
  have h1 := HarmonicRule.futureLoss_ofCellKernel ha (isCellKernel (t := t)) measurable_value
    abs_value_le n x
  refine h1.trans ?_
  have h2 : IsProbabilityMeasure ((HarmonicRule.ofCellKernel ha
      (isCellKernel (t := t))).opinion n x) :=
    ((HarmonicRule.ofCellKernel ha (isCellKernel (t := t))).markov_opinion n).isProbabilityMeasure x
  rw [integral_congr_ae (ae_of_all _ fun y => cellVariance_value y), integral_const,
    probReal_univ, one_smul]
  ring

 
theorem variance_opinion_value (n : ℕ) (x : Fin n → FourPoint t) :
    Var[value; (rule t ha).opinion n x] =
      t + 2 * ((t - 1) ^ 2 / 4) - (∫ y, value y ∂((rule t ha).opinion n x)) ^ 2 := by
  have h2 : IsProbabilityMeasure ((rule t ha).opinion n x) :=
    ((rule t ha).markov_opinion n).isProbabilityMeasure x
  rw [variance_eq_sub (memLp_two_of_abs_le measurable_value abs_value_le), ← integral_opinion_sq ha]
  rfl

 
theorem second_moment_terminalLaw (n : ℕ) (x : Fin n → FourPoint t) :
    ∫ z, (√n * (z - ∫ y, value y ∂((rule t ha).opinion n x))) ^ 2
        ∂((rule t ha).terminalLaw value n x) =
      4 * ((t + 1) / 2) ^ 2 * posMass a x * (1 - posMass a x) * n / (a + n + 1) := by
  rw [(rule t ha).covariance_loss_identity ha measurable_value abs_value_le,
    variance_opinion_value, futureLoss_value, integral_opinion_value]
  have hn : (0 : ℝ) < a + n + 1 := by positivity
  field_simp
  ring

omit ht in
 
theorem width_limit (h : 1 < t) : 0 < (t - 1) ^ 2 / 4 ∧
    ((t + 1) / 2) ^ 2 = t + (t - 1) ^ 2 / 4 ∧
    ((t + 1) / 2) ^ 2 / t = 1 + (t - 1) ^ 2 / 4 / t ∧
    ((t + 1) / 2) ^ 2 / t = (t + 1) ^ 2 / (4 * t) ∧ 1 < (t + 1) ^ 2 / (4 * t) := by
  have h1 : 0 < t := by linarith
  have h2 : 0 < (t - 1) ^ 2 := by nlinarith
  refine ⟨by positivity, by ring, ?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith

omit ht in
 
theorem tendsto_width_limit :
    Tendsto (fun t : ℝ => (t + 1) ^ 2 / (4 * t)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const (r := 4) (by norm_num))
  filter_upwards [eventually_gt_atTop 0] with t h1
  rw [id, le_div_iff₀ (by positivity)]
  nlinarith

 
theorem variances_pos : 0 < Var[value; law t] ∧ 0 < Var[cellMean (kernel t) value; law t] := by
  have h1 := ht.out
  rw [variance_value, variance_cellMean_value]
  exact ⟨by linarith, by positivity⟩

 
theorem tendsto_coverage (h : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => coverageProb (law t) value ((rule t ha).terminalLaw value) n h α) atTop
      (𝓝 (ENNReal.ofReal (1 - α))) := by
  have h1 := (HarmonicRule.cell_coverage_tfae (P := law t) ha isCellKernel measurable_value
    abs_value_le variances_pos.1 variances_pos.2 hα).out 3 4
  exact h1.1 ⟨by rw [integral_value.1, integral_value.2], covariance_value⟩ h α hα



theorem integral_localTilt_value {n : ℕ} {h : ℝ}
    (hn : h ^ 2 * (2 * t / √Var[value; law t]) ^ 2 ≤ n) :
    ∫ y, cellMean (kernel t) value y ∂(localTilt (law t) (score (law t) value) n h) =
        h * (√t / √n) ∧
      ∫ y, value y ∂(localTilt (law t) (score (law t) value) n h) = h * (√t / √n) := by
  have hσ := (variances_pos (t := t)).1
  have hg := isBoundedScore_score (P := law t) measurable_value abs_value_le hσ
  have hm := measurable_cellMean (K := kernel t) (measurable_value (t := t))
  have hC := abs_cellMean_le (K := kernel t) (abs_value_le (t := t))
  have h1 (φ : FourPoint t → ℝ) (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ t)
      (h0 : ∫ y, φ y ∂(law t) = 0) (hc : cov[φ, value; law t] = Var[value; law t]) :
      ∫ y, φ y ∂(localTilt (law t) (score (law t) value) n h) = h * (√t / √n) := by
    rw [hg.integral_localTilt_eq hφ hb hn, h0, integral_score_mul measurable_value abs_value_le hφ
      hb, hc, variance_value, Real.div_sqrt]
    ring
  exact ⟨h1 _ hm hC integral_value.2 covariance_value, h1 _ measurable_value abs_value_le
    integral_value.1 (covariance_self measurable_value.aemeasurable)⟩

 
theorem tendsto_measure_opinion_sub (h s u : ℝ) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => localTilt (law t) (score (law t) value) n h) {x |
      √n * (∫ y, value y ∂((rule t ha).opinion n x) -
        ∫ y, value y ∂(localTilt (law t) (score (law t) value) n h)) ∈ Icc s u}) atTop
      (𝓝 (gaussianReal 0 (((t + 1) / 2) ^ 2).toNNReal (Icc s u))) := by
  have h1 := HarmonicRule.tendsto_measure_opinion_sub (P := law t) ha isCellKernel measurable_value
    abs_value_le variances_pos.1 variances_pos.2
    (by rw [integral_value.1, integral_value.2]) h s u
  rwa [covariance_value, sub_self, zero_div, mul_zero, variance_cellMean_value] at h1

include ha in
 
theorem converges_posMass :
    ConvergesInProbability (law t) (fun _ x => posMass a x) (1 / 2) := by
  have h1 := ht.out
  have h2 : (t + 1) / 2 ≠ 0 := by positivity
  have h3 := HarmonicRule.converges_integral_ofCellKernel (P := law t) ha (isCellKernel (t := t))
    measurable_value abs_value_le
  refine (h3.comp₂ h3 (φ := fun p => (p.1 / ((t + 1) / 2) + 1) / 2) (by fun_prop)).congr
    (fun n x => ?_) ?_
  · have h4 := integral_opinion_value ha n x
    rw [rule] at h4
    simp only [h4]
    field_simp
    ring
  · simp only [integral_value.2]
    norm_num

 
theorem tendstoInDistribution_displacement :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → FourPoint t) =>
        √n * (∫ y, value y ∂((rule t ha).opinion n (samplePrefix n ω)) -
          empMean value n (samplePrefix n ω))) atTop (id : ℝ → ℝ)
      (fun _ => Measure.infinitePi fun _ : ℕ => law t)
      (gaussianReal 0 ((t - 1) ^ 2 / 4).toNNReal) := by
  have h1 : ∫ y, cellMean (kernel t) value y ∂(law t) = ∫ y, value y ∂(law t) := by
    rw [integral_value.1, integral_value.2]
  have h2 : Var[fun y => cellMean (kernel t) value y - value y; law t] = (t - 1) ^ 2 / 4 := by
    rw [variance_sub_eq_integral_sq measurable_value abs_value_le
      (measurable_cellMean measurable_value) (abs_cellMean_le abs_value_le) h1, integral_sq_sub]
  refine HarmonicRule.tendstoInDistribution_displacement_ofCellKernel ha isCellKernel
    measurable_value abs_value_le h1 ?_
  rw [h2]
  exact HasLaw.id

 
theorem converges_variance : ConvergesInProbability (law t)
    (fun n x => Var[value; (rule t ha).opinion n x]) (t + 2 * ((t - 1) ^ 2 / 4)) := by
  refine (HarmonicRule.converges_variance_ofCellKernel (P := law t) ha isCellKernel
    measurable_value abs_value_le).congr (fun n x => rfl) ?_
  rw [variance_cellMean_value, integral_congr_ae (ae_of_all _ fun y => cellVariance_value y),
    integral_const, probReal_univ, one_smul]
  ring

 
theorem converges_futureLoss : ConvergesInProbability (law t) ((rule t ha).futureLoss value)
    ((t - 1) ^ 2 / 4) := by
  refine (HarmonicRule.converges_futureLoss_ofCellKernel (P := law t) ha isCellKernel
    measurable_value abs_value_le).congr (fun n x => rfl) ?_
  rw [integral_congr_ae (ae_of_all _ fun y => cellVariance_value y), integral_const,
    probReal_univ, one_smul]

 
theorem converges_reportedWidth : ConvergesInProbability (law t)
    (fun n x => reportedWidth ((rule t ha).terminalLaw value n x) Var[value; law t] n)
    ((t + 1) ^ 2 / (4 * t)) := by
  refine (HarmonicRule.converges_reportedWidth_ofCellKernel (P := law t) ha isCellKernel
    measurable_value abs_value_le variances_pos.1 variances_pos.2).congr (fun n x => rfl) ?_
  rw [variance_cellMean_value, variance_value]
  exact (width_limit ht.out).2.2.2.1

 
theorem not_ceiling :
    (¬ VanishesInProbability (law t) fun n x => ENNReal.ofReal
      (reportedWidth ((rule t ha).terminalLaw value n x) Var[value; law t] n - 1)) ∧
    ¬ VanishesInProbability (law t) fun n x => ENNReal.ofReal
      (Var[value; (rule t ha).opinion n x] - Var[value; law t]) := by
  have h1 := width_limit ht.out
  constructor
  · intro h2
    have h3 := (converges_reportedWidth (t := t) ha).le_of_vanishes h2
    linarith [h1.2.2.2.2]
  · intro h2
    have h3 := (converges_variance (t := t) ha).le_of_vanishes h2
    rw [variance_value] at h3
    linarith [h1.1]






theorem four_point_inefficiency :
    (∀ (n : ℕ) (x : Fin n → FourPoint t),
      kernel t ∘ₘ (rule t ha).opinion n x = (rule t ha).opinion n x) ∧
    (∀ x : FourPoint t, base t {x} ≠ 0 ∧ law t {x} ≠ 0) ∧
    (∫ y, value y ∂(law t) = 0 ∧ Var[value; law t] = t) ∧
    (∀ h : ℝ, ∀ α ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n => coverageProb (law t) value ((rule t ha).terminalLaw value) n h α) atTop
        (𝓝 (ENNReal.ofReal (1 - α)))) ∧
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → FourPoint t) =>
        √n * (∫ y, value y ∂((rule t ha).opinion n (samplePrefix n ω)) -
          empMean value n (samplePrefix n ω))) atTop (id : ℝ → ℝ)
      (fun _ => Measure.infinitePi fun _ : ℕ => law t)
      (gaussianReal 0 ((t - 1) ^ 2 / 4).toNNReal) ∧
    ConvergesInProbability (law t) (fun n x => Var[value; (rule t ha).opinion n x])
      (t + 2 * ((t - 1) ^ 2 / 4)) ∧
    (ConvergesInProbability (law t) ((rule t ha).futureLoss value) ((t - 1) ^ 2 / 4) ∧
      0 < (t - 1) ^ 2 / 4) ∧
    ConvergesInProbability (law t)
      (fun n x => reportedWidth ((rule t ha).terminalLaw value n x) Var[value; law t] n)
      (((t + 1) / 2) ^ 2 / t) ∧
    ((t + 1) / 2) ^ 2 / t = 1 + (t - 1) ^ 2 / 4 / t ∧
    ((t + 1) / 2) ^ 2 / t = (t + 1) ^ 2 / (4 * t) ∧ 1 < (t + 1) ^ 2 / (4 * t) := by
  obtain ⟨h1, -, h2, h3, h4⟩ := width_limit ht.out
  refine ⟨comp_opinion ha, full_support, ⟨integral_value.1, variance_value⟩,
    fun h α hα => tendsto_coverage ha h hα, tendstoInDistribution_displacement ha,
    converges_variance ha, ⟨converges_futureLoss ha, h1⟩, ?_, h2, h3, h4⟩
  rw [h3]
  exact converges_reportedWidth ha

instance : Fact ((1 : ℝ) < 3) := ⟨by norm_num⟩



theorem four_point_three : Var[value; law 3] = 3 ∧
    Var[cellMean (kernel 3) value; law 3] = 4 ∧
    ConvergesInProbability (law 3) (fun n x => Var[value; (rule 3 ha).opinion n x]) 5 ∧
    ConvergesInProbability (law 3) ((rule 3 ha).futureLoss value) 1 ∧
    ConvergesInProbability (law 3)
      (fun n x => reportedWidth ((rule 3 ha).terminalLaw value n x) Var[value; law 3] n)
      (4 / 3) := by
  refine ⟨variance_value, ?_, (converges_variance ha).congr (fun n x => rfl) (by norm_num),
    (converges_futureLoss ha).congr (fun n x => rfl) (by norm_num),
    (converges_reportedWidth ha).congr (fun n x => rfl) (by norm_num)⟩
  rw [variance_cellMean_value]
  norm_num



theorem rescaled :
    (∀ x : FourPoint t, |t⁻¹ * value x| ≤ 1) ∧
    (∀ (n : ℕ) (x : Fin n → FourPoint t),
      Var[fun y => t⁻¹ * value y; (rule t ha).opinion n x] / Var[fun y => t⁻¹ * value y; law t] =
        Var[value; (rule t ha).opinion n x] / Var[value; law t]) ∧
    ConvergesInProbability (law t) (fun n x => reportedWidth
      ((rule t ha).terminalLaw (fun y => t⁻¹ * value y) n x) Var[fun y => t⁻¹ * value y; law t] n)
      ((t + 1) ^ 2 / (4 * t)) := by
  have h1 := ht.out
  have h2 : 0 < t := by linarith
  have h3 : t⁻¹ ^ 2 ≠ 0 := by positivity
  have hB : ∀ x : FourPoint t, |t⁻¹ * value x| ≤ 1 := fun x => by
    rw [abs_mul, abs_of_pos (inv_pos.2 h2), inv_mul_le_iff₀ h2, mul_one]
    exact abs_value_le x
  have hm : cellMean (kernel t) (fun y => t⁻¹ * value y) =
      fun x => t⁻¹ * cellMean (kernel t) value x := by
    funext x
    rw [cellMean, cellMean, integral_const_mul]
  refine ⟨hB, fun n x => ?_, ?_⟩
  · rw [variance_const_mul, variance_const_mul, mul_div_mul_left _ _ h3]
  · have h4 := HarmonicRule.converges_reportedWidth_ofCellKernel (P := law t) ha isCellKernel
      (measurable_value.const_mul t⁻¹) hB
      (by
        rw [variance_const_mul]
        exact mul_pos (by positivity) variances_pos.1)
      (by
        rw [hm, variance_const_mul]
        exact mul_pos (by positivity) variances_pos.2)
    refine h4.congr (fun n x => rfl) ?_
    rw [hm, variance_const_mul, variance_const_mul, mul_div_mul_left _ _ h3,
      variance_cellMean_value, variance_value]
    exact (width_limit h1).2.2.2.1

 
noncomputable def signValue (x : FourPoint t) : ℝ := if isPos x then 1 else -1

omit ht in
theorem abs_signValue_le (x : FourPoint t) : |signValue x| ≤ 1 := by
  rw [signValue]
  split_ifs <;> norm_num

theorem cellMean_signValue : cellMean (kernel t) signValue = signValue := by
  funext x
  rw [cellMean, integral_kernel]
  simp only [signValue, isPos_posNear, isPos_posFar, isPos_negNear, isPos_negFar, ite_true,
    Bool.false_eq_true, ite_false]
  split_ifs <;> norm_num

 
theorem signValue_coverage :
    (∀ h : ℝ, ∀ α ∈ Ioo (0 : ℝ) 1, Tendsto (fun n =>
      coverageProb (law t) signValue ((rule t ha).terminalLaw signValue) n h α) atTop
        (𝓝 (ENNReal.ofReal (1 - α)))) ∧
    ConvergesInProbability (law t) (fun n x => reportedWidth
      ((rule t ha).terminalLaw signValue n x) Var[signValue; law t] n) 1 := by
  have h1 := ht.out
  have h2 : t + 1 ≠ 0 := by linarith
  have hm : Measurable (signValue (t := t)) := measurable_of_countable _
  have h3 : ∫ y, signValue y ∂(law t) = 0 := by
    rw [integral_law]
    simp only [signValue, isPos_posNear, isPos_posFar, isPos_negNear, isPos_negFar, ite_true,
      Bool.false_eq_true, ite_false]
    ring
  have h4 : 0 < Var[signValue; law t] := by
    rw [variance_eq_integral hm.aemeasurable, h3, integral_law]
    simp only [signValue, isPos_posNear, isPos_posFar, isPos_negNear, isPos_negFar, ite_true,
      Bool.false_eq_true, ite_false]
    have h5 : 0 < t := by linarith
    norm_num
    positivity
  have h5 := HarmonicRule.efficient_width_of_cellMean_ae (P := law t) ha isCellKernel hm
    abs_signValue_le h4 (by rw [cellMean_signValue])
  exact ⟨h5.1, h5.2.1⟩

 
theorem opinion_sq_ne (n : ℕ) (x : Fin n → FourPoint t) :
    ∫ y, value y ^ 2 ∂((rule t ha).opinion n x) ≠ ∫ y, value y ^ 2 ∂(law t) := by
  have h1 : ∫ y, value y ^ 2 ∂(law t) = t := by
    have h2 := variance_eq_sub (μ := law t)
      (memLp_two_of_abs_le (q := law t) (measurable_value (t := t)) abs_value_le)
    rw [variance_value, integral_value.1] at h2
    simp only [Pi.pow_apply] at h2
    linarith
  rw [integral_opinion_sq, h1]
  linarith [(width_limit ht.out).1]



theorem tendsto_coverage_coordinate (x₀ : FourPoint t) (h : ℝ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => coverageProb (law t) (indicator {x₀} fun _ => (1 : ℝ))
      ((rule t ha).terminalLaw (indicator {x₀} fun _ => (1 : ℝ))) n h α) atTop (𝓝 0) := by
  have h1 := ht.out
  have h2 : 0 < t + 1 := by linarith
  have hS : MeasurableSet ({x₀} : Set (FourPoint t)) := measurableSet_singleton x₀
  have hf := measurable_event hS
  have hB := abs_event_le ({x₀} : Set (FourPoint t))
  have h3 (y : FourPoint t) : cellMean (kernel t) (indicator {x₀} fun _ => (1 : ℝ)) y =
      if isPos y = isPos x₀ then 1 / 2 else 0 := by
    have e1 : posNear t ≠ negNear t := fun h => by
      simpa [isPos_posNear, isPos_negNear] using congrArg isPos h
    have e2 : posNear t ≠ negFar t := fun h => by
      simpa [isPos_posNear, isPos_negFar] using congrArg isPos h
    have e3 : posFar t ≠ negNear t := fun h => by
      simpa [isPos_posFar, isPos_negNear] using congrArg isPos h
    have e4 : posFar t ≠ negFar t := fun h => by
      simpa [isPos_posFar, isPos_negFar] using congrArg isPos h
    have e5 := posNear_ne_posFar (t := t)
    have e6 := negNear_ne_negFar (t := t)
    rw [cellMean, integral_kernel]
    simp only [indicator_apply, mem_singleton_iff]
    rcases x₀.cases with rfl | rfl | rfl | rfl <;> cases isPos y <;>
      simp [isPos_posNear, isPos_posFar, isPos_negNear, isPos_negFar, e1, e2, e3, e4, e5, e6,
        e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm]
  have h4 (c : ℝ) : ∫ y, (if isPos y = isPos x₀ then c else 0) ∂(law t) = c / 2 := by
    rw [integral_law, isPos_posNear, isPos_posFar, isPos_negNear, isPos_negFar]
    cases isPos x₀ <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] <;>
      field_simp <;> ring
  have h5 : ∫ y, cellMean (kernel t) (indicator {x₀} fun _ => (1 : ℝ)) y ∂(law t) = 1 / 4 := by
    rw [integral_congr_ae (ae_of_all _ h3), h4]
    norm_num
  have h6 : (law t).real {x₀} = 1 / 2 * magnitudeMass t x₀ := by
    rw [measureReal_def, law_singleton, ENNReal.toReal_ofReal
      (mul_nonneg (by norm_num) (magnitudeMass_pos x₀).le)]
  have h7 : ∫ y, indicator {x₀} (fun _ => (1 : ℝ)) y ∂(law t) = 1 / 2 * magnitudeMass t x₀ := by
    rw [integral_event hS, h6]
  have h8 : magnitudeMass t x₀ ≠ 1 / 2 ∧ magnitudeMass t x₀ < 1 := by
    rw [magnitudeMass]
    split_ifs
    · refine ⟨fun h => ?_, ?_⟩
      · rw [div_eq_div_iff h2.ne' two_ne_zero] at h
        linarith
      · rw [div_lt_one h2]
        linarith
    · refine ⟨fun h => ?_, ?_⟩
      · rw [div_eq_div_iff h2.ne' two_ne_zero] at h
        linarith
      · rw [div_lt_one h2]
        linarith
  have h9 : 0 < Var[indicator {x₀} fun _ => (1 : ℝ); law t] := by
    rw [variance_event hS, h6]
    have h10 := magnitudeMass_pos x₀
    exact mul_pos (by linarith) (by linarith [h8.2])
  have h10 : 0 < Var[cellMean (kernel t) (indicator {x₀} fun _ => (1 : ℝ)); law t] := by
    have h11 : ∫ y, cellMean (kernel t) (indicator {x₀} fun _ => (1 : ℝ)) y ^ 2 ∂(law t) =
        1 / 8 := by
      have h12 (y : FourPoint t) : cellMean (kernel t) (indicator {x₀} fun _ => (1 : ℝ)) y ^ 2 =
          if isPos y = isPos x₀ then 1 / 4 else 0 := by
        rw [h3]
        split_ifs <;> norm_num
      rw [integral_congr_ae (ae_of_all _ h12), h4]
      norm_num
    have h13 := variance_eq_sub (μ := law t) (memLp_two_of_abs_le (q := law t)
      (measurable_cellMean (K := kernel t) hf) (abs_cellMean_le hB))
    simp only [Pi.pow_apply] at h13
    rw [h13, h11, h5]
    norm_num
  refine HarmonicRule.tendsto_coverageProb_zero_of_ne (P := law t) ha isCellKernel hf hB h9 h10
    ?_ h hα
  rw [h5, h7]
  intro h11
  exact h8.1 (by linarith)

end FourPoint

end CovarianceLoss.GaussianInterval
