import CovarianceLoss.GaussianInterval.FourPointCoverage
import CovarianceLoss.GaussianInterval.LargestMassSharp










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology unitInterval

section Levels

variable {p : I} {m d : ℝ}

theorem mem_Ioo_of_eq_half (hp : (p : ℝ) = 1 / 2) : (p : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  rw [hp]
  constructor <;> norm_num

 
theorem matchedCoverage_even_lt (hp : (p : ℝ) = 1 / 2) (hd : 0 < d) (j : ℕ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    matchedCoverage (2 * j) p m d α - (1 - α) < largestMass (2 * j) p := by
  have h := real_accepted_even_lt hp j (u := α / 2) (by linarith [hα.1]) (by linarith [hα.2])
  rwa [← matchedCoverage_eq (m := m) (mem_Ioo_of_eq_half hp) hα hd,
    mul_div_cancel₀ _ two_ne_zero] at h

 
theorem tendsto_matchedCoverage_even (hp : (p : ℝ) = 1 / 2) (hd : 0 < d) (j : ℕ) :
    Tendsto (fun α => matchedCoverage (2 * j) p m d α - (1 - α)) (𝓝[<] 1)
      (𝓝 (largestMass (2 * j) p)) := by
  have h1 : 2 * binomialCDF (2 * j + 1) p (j - 1) < 1 := by
    have h2 := binomialCDF_eq_add (2 * j + 1) p j
    have h3 : 0 < binomialMass (2 * j + 1) p j := binomialMass_pos hp (by omega)
    rw [binomialCDF_odd_half hp] at h2
    linarith
  have h2 : ∀ᶠ α in 𝓝[<] (1 : ℝ), largestMass (2 * j) p - (1 - α) =
      matchedCoverage (2 * j) p m d α - (1 - α) := by
    filter_upwards [Ioo_mem_nhdsLT (max_lt h1 zero_lt_one)] with α hα
    have h3 : α ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_right _ _).trans_lt hα.1, hα.2⟩
    have h4 := (le_max_left _ _).trans_lt hα.1
    rw [matchedCoverage_eq (mem_Ioo_of_eq_half hp) h3 hd,
      real_accepted_even hp j (by linarith) (by linarith [hα.2])]
  refine Tendsto.congr' h2 ?_
  have h3 : Continuous fun α : ℝ => largestMass (2 * j) p - (1 - α) := by fun_prop
  have h4 := (h3.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  rwa [sub_self, sub_zero] at h4

 
theorem matchedCoverage_odd_tie (hp : (p : ℝ) = 1 / 2) (hd : 0 < d) (j : ℕ) :
    1 - largestMass (2 * j + 1) p ∈ Ioo (0 : ℝ) 1 ∧
      matchedCoverage (2 * j + 1) p m d (1 - largestMass (2 * j + 1) p) -
        (1 - (1 - largestMass (2 * j + 1) p)) = largestMass (2 * j + 1) p := by
  have h0 := largestMass_odd_pos hp j
  have h1 := largestMass_odd_le_half hp j
  have h2 : 1 - largestMass (2 * j + 1) p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨h2, ?_⟩
  rw [matchedCoverage_eq (mem_Ioo_of_eq_half hp) h2 hd, real_accepted_odd_tie hp j]
  ring

 
theorem tendsto_matchedCoverage_odd (hp : (p : ℝ) = 1 / 2) (hd : 0 < d) (j : ℕ) :
    Tendsto (fun α => matchedCoverage (2 * j + 1) p m d α - (1 - α))
      (𝓝[>] (1 - largestMass (2 * j + 1) p)) (𝓝 (-largestMass (2 * j + 1) p)) := by
  have h0 := largestMass_odd_pos hp j
  have h1 := largestMass_odd_le_half hp j
  have h2 : ∀ᶠ α in 𝓝[>] (1 - largestMass (2 * j + 1) p), 0 - (1 - α) =
      matchedCoverage (2 * j + 1) p m d α - (1 - α) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : 1 - largestMass (2 * j + 1) p < 1)] with α hα
    have h3 : α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
    rw [matchedCoverage_eq (mem_Ioo_of_eq_half hp) h3 hd,
      real_accepted_odd_empty hp j (by linarith [hα.1]) (by linarith [hα.2])]
  refine Tendsto.congr' h2 ?_
  have h3 : Continuous fun α : ℝ => 0 - (1 - α) := by fun_prop
  have h4 := (h3.tendsto (1 - largestMass (2 * j + 1) p)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (1 - largestMass (2 * j + 1) p)))
  rwa [sub_sub_cancel, zero_sub] at h4



theorem isLUB_abs_matchedCoverage_sub (hp : (p : ℝ) = 1 / 2) (hd : 0 < d) (n : ℕ) :
    IsLUB ((fun α => |matchedCoverage n p m d α - (1 - α)|) '' Ioo (0 : ℝ) 1)
      (largestMass n p) := by
  constructor
  · rintro _ ⟨α, hα, rfl⟩
    have h := matchedCoverage_sub_mem (n := n) (m := m) (mem_Ioo_of_eq_half hp) hα hd
    exact abs_le.2 ⟨h.1.le, h.2⟩
  · intro b hb
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · refine le_of_tendsto (tendsto_matchedCoverage_even (m := m) hp hd j) ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with α hα
      exact (le_abs_self _).trans (hb ⟨α, hα, rfl⟩)
    · obtain ⟨h1, h2⟩ := matchedCoverage_odd_tie (m := m) hp hd j
      exact h2.ge.trans ((le_abs_self _).trans (hb ⟨_, h1, rfl⟩))

 
theorem isGreatest_abs_matchedCoverage_sub_iff (hp : (p : ℝ) = 1 / 2) (hd : 0 < d) (n : ℕ) :
    IsGreatest ((fun α => |matchedCoverage n p m d α - (1 - α)|) '' Ioo (0 : ℝ) 1)
      (largestMass n p) ↔ Odd n := by
  constructor
  · rintro ⟨⟨α, hα, h⟩, -⟩
    by_contra hn
    obtain ⟨j, rfl⟩ := (Nat.not_odd_iff_even.1 hn).two_dvd
    have h1 := (matchedCoverage_sub_mem (n := 2 * j) (m := m) (mem_Ioo_of_eq_half hp) hα hd).1
    exact absurd h (abs_lt.2 ⟨h1, matchedCoverage_even_lt hp hd j hα⟩).ne
  · rintro ⟨j, rfl⟩
    obtain ⟨h1, h2⟩ := matchedCoverage_odd_tie (m := m) hp hd j
    refine ⟨⟨_, h1, ?_⟩, (isLUB_abs_matchedCoverage_sub hp hd _).1⟩
    exact (congrArg abs h2).trans (abs_of_pos (largestMass_odd_pos hp j))

 
theorem largestMass_half (hp : (p : ℝ) = 1 / 2) (n : ℕ) :
    largestMass n p = (n.choose (n / 2) : ℝ) / 2 ^ n := by
  have h1 := binomialMass_half hp (Nat.div_le_self n 2)
  refine le_antisymm ?_ (h1 ▸ binomialMass_le_largestMass n p _)
  obtain ⟨k, hk, h⟩ := exists_binomialMass_eq_largestMass n p
  rw [← h, binomialMass_half hp hk]
  have h2 : (n.choose k : ℝ) ≤ n.choose (n / 2) := by exact_mod_cast Nat.choose_le_middle k n
  gcongr

end Levels

namespace HarmonicRule

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  {R : HarmonicRule E a} {J : Type v} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {c : E → J}



theorem Keeps.coverageProb_zero_eq_matched (hR : R.Keeps c) (ha : 0 < a) (hc : Measurable c) (j : J)
    (h0 : a * R.initialWeight (c ⁻¹' {j}) = 1) (h1 : a * (1 - R.initialWeight (c ⁻¹' {j})) = 1)
    {f : E → ℝ} {m d : ℝ} (hd : 0 < d) (hf : ∀ n x, R.terminalLaw f n x =
      (R.terminalLaw ((c ⁻¹' {j}).indicator 1) n x).map fun z => m + d * z)
    (P : Measure E) [IsProbabilityMeasure P] (hp : P.real (c ⁻¹' {j}) ∈ Ioo (0 : ℝ) 1)
    (hP : ∫ y, f y ∂P = m + d * P.real (c ⁻¹' {j})) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (coverageProb P f (R.terminalLaw f) n 0 α).toReal =
      matchedCoverage n ⟨P.real (c ⁻¹' {j}), measureReal_nonneg, measureReal_le_one⟩ m d α := by
  have h2 : 0 < R.initialWeight (c ⁻¹' {j}) := pos_of_mul_pos_right (one_pos.trans_eq h0.symm) ha.le
  have h3 : R.initialWeight (c ⁻¹' {j}) < 1 :=
    sub_pos.1 (pos_of_mul_pos_right (one_pos.trans_eq h1.symm) ha.le)
  rw [hR.coverageProb_zero ha hc j h2 h3 hd hf P hp hP hα n, h0, h1, ← measureReal_def,
    matchedCoverage]
  congr 1
  ext k
  rw [mem_ofPred_eq, mem_ofPred_eq,
    mem_equalTailed_map_betaMeasure (by positivity) (by positivity) hp hα hd, add_comm (1 : ℝ),
    add_comm (1 : ℝ)]

 
theorem Keeps.coverageProb_zero_sub_mem (hR : R.Keeps c) (ha : 0 < a) (hc : Measurable c) (j : J)
    (h0 : a * R.initialWeight (c ⁻¹' {j}) = 1) (h1 : a * (1 - R.initialWeight (c ⁻¹' {j})) = 1)
    {f : E → ℝ} {m d : ℝ} (hd : 0 < d) (hf : ∀ n x, R.terminalLaw f n x =
      (R.terminalLaw ((c ⁻¹' {j}).indicator 1) n x).map fun z => m + d * z)
    (P : Measure E) [IsProbabilityMeasure P] (hp : P.real (c ⁻¹' {j}) ∈ Ioo (0 : ℝ) 1)
    (hP : ∫ y, f y ∂P = m + d * P.real (c ⁻¹' {j})) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (coverageProb P f (R.terminalLaw f) n 0 α).toReal - (1 - α) ∈
      Ioc (-largestMass n ⟨P.real (c ⁻¹' {j}), measureReal_nonneg, measureReal_le_one⟩)
        (largestMass n ⟨P.real (c ⁻¹' {j}), measureReal_nonneg, measureReal_le_one⟩) := by
  rw [hR.coverageProb_zero_eq_matched ha hc j h0 h1 hd hf P hp hP hα n]
  exact matchedCoverage_sub_mem hp hα hd

end HarmonicRule

namespace FourPoint

variable {t : ℝ} [ht : Fact (1 < t)]



theorem coverageProb_two_eq_matched {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (coverageProb (law t) value ((rule t two_pos).terminalLaw value) n 0 α).toReal =
      matchedCoverage n ⟨(law t).real (isPos ⁻¹' {true}), measureReal_nonneg, measureReal_le_one⟩
        (-((t + 1) / 2)) (t + 1) α := by
  have h1 := initialWeight_rule (t := t) two_pos
  have h2 : (law t).real (isPos ⁻¹' {true}) = 1 / 2 := law_description.2.1
  exact (keeps_rule (t := t) two_pos).coverageProb_zero_eq_matched two_pos measurable_isPos true
    (by rw [h1]; norm_num) (by rw [h1]; norm_num) (by linarith [ht.out])
    (terminalLaw_value_eq two_pos) (law t) (by rw [h2]; constructor <;> norm_num)
    (by rw [integral_value.1, h2]; ring) hα n



theorem coverageProb_two_sub_mem {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (coverageProb (law t) value ((rule t two_pos).terminalLaw value) n 0 α).toReal - (1 - α) ∈
      Ioc (-((n.choose (n / 2) : ℝ) / 2 ^ n)) ((n.choose (n / 2) : ℝ) / 2 ^ n) := by
  have h2 : (law t).real (isPos ⁻¹' {true}) = 1 / 2 := law_description.2.1
  rw [coverageProb_two_eq_matched hα, ← largestMass_half (p :=
    ⟨(law t).real (isPos ⁻¹' {true}), measureReal_nonneg, measureReal_le_one⟩) h2]
  exact matchedCoverage_sub_mem (mem_Ioo_of_eq_half h2) hα (by linarith [ht.out])

 
theorem isLUB_abs_coverageProb_two_sub (n : ℕ) :
    IsLUB ((fun α => |(coverageProb (law t) value ((rule t two_pos).terminalLaw value)
      n 0 α).toReal - (1 - α)|) '' Ioo (0 : ℝ) 1) ((n.choose (n / 2) : ℝ) / 2 ^ n) := by
  have h2 : (law t).real (isPos ⁻¹' {true}) = 1 / 2 := law_description.2.1
  rw [← largestMass_half (p :=
    ⟨(law t).real (isPos ⁻¹' {true}), measureReal_nonneg, measureReal_le_one⟩) h2,
    image_congr fun α hα => by rw [coverageProb_two_eq_matched hα]]
  exact isLUB_abs_matchedCoverage_sub h2 (by linarith [ht.out]) n

end FourPoint

end CovarianceLoss.GaussianInterval
