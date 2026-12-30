import CovarianceLoss.UrnCoverage

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval

namespace FourPoint

variable {t : ℝ} [Fact (1 < t)]

theorem coverage_of_checks {n lo hi p : ℕ}
    (h : 40 * (chooseSum (n + 1) lo).2 < 2 ^ (n + 1) ∧
      2 ^ (n + 1) ≤ 40 * (chooseSum (n + 1) (lo + 1)).2 ∧
      40 * (chooseSum (n + 1) (hi + 1)).2 ≤ 39 * 2 ^ (n + 1) ∧
      39 * 2 ^ (n + 1) < 40 * (chooseSum (n + 1) (hi + 2)).2 ∧
      p * 2 ^ n + 100000 * (chooseSum n lo).2 < 100000 * (chooseSum n (hi + 1)).2 ∧
      100000 * (chooseSum n (hi + 1)).2 <
        (p + 1) * 2 ^ n + 100000 * (chooseSum n lo).2)
    (hlo : lo ≤ hi + 1) (hhi : hi ≤ n) :
    (coverageProb (law t) value ((rule t two_pos).terminalLaw value) n 0 (1 / 20)).toReal ∈
      Ioo ((p : ℝ) / 100000) (((p : ℝ) + 1) / 100000) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [coverageProb_accepted h1 h2 h3 h4 hlo hhi]
  exact mem_Ioo_of_nat h5 h6

theorem checks_200 : 40 * (chooseSum (200 + 1) 87).2 < 2 ^ (200 + 1) ∧
    2 ^ (200 + 1) ≤ 40 * (chooseSum (200 + 1) (87 + 1)).2 ∧
    40 * (chooseSum (200 + 1) (113 + 1)).2 ≤ 39 * 2 ^ (200 + 1) ∧
    39 * 2 ^ (200 + 1) < 40 * (chooseSum (200 + 1) (113 + 2)).2 ∧
    94403 * 2 ^ 200 + 100000 * (chooseSum 200 87).2 < 100000 * (chooseSum 200 (113 + 1)).2 ∧
    100000 * (chooseSum 200 (113 + 1)).2 <
      (94403 + 1) * 2 ^ 200 + 100000 * (chooseSum 200 87).2 := by
  decide +kernel

theorem coverage_200 :
    (coverageProb (law t) value ((rule t two_pos).terminalLaw value) 200 0 (1 / 20)).toReal ∈
      Ioo (0.94403 : ℝ) 0.94404 := by
  have h := coverage_of_checks (t := t) checks_200 (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem checks_500 : 40 * (chooseSum (500 + 1) 229).2 < 2 ^ (500 + 1) ∧
    2 ^ (500 + 1) ≤ 40 * (chooseSum (500 + 1) (229 + 1)).2 ∧
    40 * (chooseSum (500 + 1) (271 + 1)).2 ≤ 39 * 2 ^ (500 + 1) ∧
    39 * 2 ^ (500 + 1) < 40 * (chooseSum (500 + 1) (271 + 2)).2 ∧
    94563 * 2 ^ 500 + 100000 * (chooseSum 500 229).2 < 100000 * (chooseSum 500 (271 + 1)).2 ∧
    100000 * (chooseSum 500 (271 + 1)).2 <
      (94563 + 1) * 2 ^ 500 + 100000 * (chooseSum 500 229).2 := by
  decide +kernel

theorem coverage_500 :
    (coverageProb (law t) value ((rule t two_pos).terminalLaw value) 500 0 (1 / 20)).toReal ∈
      Ioo (0.94563 : ℝ) 0.94564 := by
  have h := coverage_of_checks (t := t) checks_500 (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem checks_2000 : 40 * (chooseSum (2000 + 1) 957).2 < 2 ^ (2000 + 1) ∧
    2 ^ (2000 + 1) ≤ 40 * (chooseSum (2000 + 1) (957 + 1)).2 ∧
    40 * (chooseSum (2000 + 1) (1043 + 1)).2 ≤ 39 * 2 ^ (2000 + 1) ∧
    39 * 2 ^ (2000 + 1) < 40 * (chooseSum (2000 + 1) (1043 + 2)).2 ∧
    94829 * 2 ^ 2000 + 100000 * (chooseSum 2000 957).2 < 100000 * (chooseSum 2000 (1043 + 1)).2 ∧
    100000 * (chooseSum 2000 (1043 + 1)).2 <
      (94829 + 1) * 2 ^ 2000 + 100000 * (chooseSum 2000 957).2 := by
  decide +kernel

theorem coverage_2000 :
    (coverageProb (law t) value ((rule t two_pos).terminalLaw value) 2000 0 (1 / 20)).toReal ∈
      Ioo (0.94829 : ℝ) 0.94830 := by
  have h := coverage_of_checks (t := t) checks_2000 (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem checks_5000 : 40 * (chooseSum (5000 + 1) 2431).2 < 2 ^ (5000 + 1) ∧
    2 ^ (5000 + 1) ≤ 40 * (chooseSum (5000 + 1) (2431 + 1)).2 ∧
    40 * (chooseSum (5000 + 1) (2569 + 1)).2 ≤ 39 * 2 ^ (5000 + 1) ∧
    39 * 2 ^ (5000 + 1) < 40 * (chooseSum (5000 + 1) (2569 + 2)).2 ∧
    95068 * 2 ^ 5000 + 100000 * (chooseSum 5000 2431).2 < 100000 * (chooseSum 5000 (2569 + 1)).2 ∧
    100000 * (chooseSum 5000 (2569 + 1)).2 <
      (95068 + 1) * 2 ^ 5000 + 100000 * (chooseSum 5000 2431).2 := by
  decide +kernel

theorem coverage_5000 :
    (coverageProb (law t) value ((rule t two_pos).terminalLaw value) 5000 0 (1 / 20)).toReal ∈
      Ioo (0.95068 : ℝ) 0.95069 := by
  have h := coverage_of_checks (t := t) checks_5000 (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end FourPoint

namespace TruncatedUrn

universe u v

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {L : Type v} {c : E → L} {i : L} [DecidablePred (· ∈ c ⁻¹' {i})]
  {q P : Measure E} [IsProbabilityMeasure q] [IsProbabilityMeasure P]

theorem checked_200 : checked 200 110 86263 := by
  unfold checked
  decide +kernel

theorem fair_coverage_200 (hA : MeasurableSet (c ⁻¹' {i}))
    (hq : q.real (c ⁻¹' {i}) = 1 / 2) (hp : P.real (c ⁻¹' {i}) = 1 / 2) :
    coverage q P (c ⁻¹' {i}) 200 (1 / 20) ∈ Ioo 0.86263 0.86264 := by
  have h := checked_200.coverage_bounds hA hq hp (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem checked_500 : checked 500 265 83442 := by
  unfold checked
  decide +kernel

theorem fair_coverage_500 (hA : MeasurableSet (c ⁻¹' {i}))
    (hq : q.real (c ⁻¹' {i}) = 1 / 2) (hp : P.real (c ⁻¹' {i}) = 1 / 2) :
    coverage q P (c ⁻¹' {i}) 500 (1 / 20) ∈ Ioo 0.83442 0.83443 := by
  have h := checked_500.coverage_bounds hA hq hp (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem checked_2000 : checked 2000 1031 84109 := by
  unfold checked
  decide +kernel

theorem fair_coverage_2000 (hA : MeasurableSet (c ⁻¹' {i}))
    (hq : q.real (c ⁻¹' {i}) = 1 / 2) (hp : P.real (c ⁻¹' {i}) = 1 / 2) :
    coverage q P (c ⁻¹' {i}) 2000 (1 / 20) ∈ Ioo 0.84109 0.84110 := by
  have h := checked_2000.coverage_bounds hA hq hp (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem checked_5000 : checked 5000 2549 83851 := by
  unfold checked
  decide +kernel

theorem fair_coverage_5000 (hA : MeasurableSet (c ⁻¹' {i}))
    (hq : q.real (c ⁻¹' {i}) = 1 / 2) (hp : P.real (c ⁻¹' {i}) = 1 / 2) :
    coverage q P (c ⁻¹' {i}) 5000 (1 / 20) ∈ Ioo 0.83851 0.83852 := by
  have h := checked_5000.coverage_bounds hA hq hp (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end TruncatedUrn

end CovarianceLoss.GaussianInterval
