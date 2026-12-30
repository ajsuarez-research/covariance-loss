import CovarianceLoss.CountInterval

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.TruncatedUrn

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def share (n k j : ℕ) : ℝ := (1 + (k : ℝ) + j) / (2 * n + 2)

theorem share_le_half (n k j : ℕ) (hk : k ≤ n) :
    share n k j ≤ 1 / 2 ↔ j < n - k + 1 := by
  unfold share
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h : (k : ℝ) + j ≤ n ↔ j < n - k + 1 := by
    norm_cast
    omega
  rw [← h]
  constructor <;> intro <;> linarith

theorem left_tail {J : Ω → ℕ} (hJ : Measurable J) {n k : ℕ} (hk : k ≤ n)
    (hp : ∀ j ≤ n, μ.real {ω | J ω = j} = (mass n k j : ℝ) / total n) :
    μ.real {ω | share n k (J ω) ≤ 1 / 2} = (leftCount n k : ℝ) / total n := by
  have he : {ω | share n k (J ω) ≤ 1 / 2} = {ω | J ω ∈ Finset.range (n - k + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, share_le_half n k _ hk, Finset.mem_range]
  rw [he, real_count_finset hJ, leftCount, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j hj ↦ hp j (by have := Finset.mem_range.mp hj; omega)

theorem right_tail {J : Ω → ℕ} (hJ : Measurable J) {n k : ℕ} (hk : k ≤ n)
    (hp : ∀ j ≤ n, μ.real {ω | J ω = j} = (mass n k j : ℝ) / total n)
    (hb : ∀ ω, J ω ≤ n) :
    μ.real {ω | 1 / 2 ≤ share n k (J ω)} = (leftCount n (n - k) : ℝ) / total n := by
  let L := fun ω ↦ n - J ω
  have hm : Measurable L := by unfold L; fun_prop
  have hp' (j : ℕ) (hj : j ≤ n) :
      μ.real {ω | L ω = j} = (mass n (n - k) j : ℝ) / total n := by
    have he : {ω | L ω = j} = {ω | J ω = n - j} := by
      ext ω
      simp only [mem_ofPred_eq, L]
      have := hb ω
      omega
    rw [he, hp _ (Nat.sub_le n j), ← mass_symm n k (n - j) hk (Nat.sub_le n j),
      Nat.sub_sub_self hj]
  rw [← left_tail hm (Nat.sub_le n k) hp']
  congr 1
  ext ω
  simp only [mem_ofPred_eq, L, share, Nat.cast_sub hk, Nat.cast_sub (hb ω)]
  rw [div_le_div_iff₀ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
  constructor <;> intro <;> linarith

theorem mem_count_interval_iff {J : Ω → ℕ} (hJ : Measurable J) {n k : ℕ} (hk : k ≤ n)
    (hp : ∀ j ≤ n, μ.real {ω | J ω = j} = (mass n k j : ℝ) / total n)
    (hb : ∀ ω, J ω ≤ n) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    1 / 2 ∈ equalTailed (μ.map (share n k ∘ J)) α ↔
      α / 2 ≤ (leftCount n k : ℝ) / total n ∧ α / 2 < (leftCount n (n - k) : ℝ) / total n := by
  have hm := (measurable_of_countable (share n k)).comp hJ
  have hf : (range (share n k ∘ J)).Finite := by
    refine ((finite_Iic n).image (share n k)).subset ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨J ω, hb ω, rfl⟩
  rw [finite_interval hm hf hα, map_measureReal_apply hm measurableSet_Iic,
    map_measureReal_apply hm measurableSet_Iio]
  have he : (share n k ∘ J) ⁻¹' Iio (1 / 2) = {ω | 1 / 2 ≤ share n k (J ω)}ᶜ := by
    ext ω
    simp
  rw [he, measureReal_compl (s := {ω | 1 / 2 ≤ share n k (J ω)})
      (measurableSet_le measurable_const hm), show μ.real univ = 1 by simp [measureReal_def],
    right_tail hJ hk hp hb, ← left_tail hJ hk hp]
  exact and_congr_right fun _ ↦ by constructor <;> intro <;> linarith

end CovarianceLoss.GaussianInterval.TruncatedUrn
