import CovarianceLoss.GaussianInterval.HarmonicPath
import CovarianceLoss.SharpMartingale
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.OptionalStopping









namespace CovarianceLoss.GaussianInterval

open MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {S : ℕ → Ω → ℝ} {b : ℕ → ℝ}

 
def laterFiltration (ℱ : Filtration ℕ m₀) (a : ℕ) : Filtration ℕ m₀ where
  seq k := ℱ (a + k)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij a)
  le' k := ℱ.le (a + k)

namespace BoundedMartingale

theorem integrable_pow_four (h : BoundedMartingale μ ℱ S b) (k : ℕ) :
    Integrable (fun ω => S k ω ^ 4) μ := by
  have h1 := (h.memLp k 4).integrable_norm_pow (p := 4) (by decide)
  refine h1.congr (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_eq_abs]
  exact Even.pow_abs (by decide) _

 
theorem submartingale_pow_four (h : BoundedMartingale μ ℱ S b) :
    Submartingale (fun k ω => S k ω ^ 4) ℱ μ := by
  refine submartingale_nat (fun k => (h.adapted k).pow 4) h.integrable_pow_four fun k => ?_
  have h1 := (Even.convexOn_pow (𝕜 := ℝ) (n := 4) (by decide)).map_condExp_le_univ (μ := μ)
    (ℱ.le k) (continuous_pow 4).lowerSemicontinuous ((h.memLp (k + 1) 1).integrable le_rfl)
      (h.integrable_pow_four (k + 1))
  filter_upwards [h1, h.condExp_add k 1] with ω h2 h3
  rw [Function.comp_apply, h3] at h2
  exact h2

omit [IsProbabilityMeasure μ] in
 
theorem later (h : BoundedMartingale μ ℱ S b) (a : ℕ) :
    BoundedMartingale μ (laterFiltration ℱ a) (fun k ω => S (a + k) ω - S a ω)
      fun k => b (a + k) where
  start := ae_of_all _ fun ω => by rw [add_zero, sub_self]
  adapted k := (h.adapted (a + k)).sub ((h.adapted a).mono (ℱ.mono (Nat.le_add_right a k)))
  bound k := (h.bound (a + k)).mono fun ω hω => by
    rwa [sub_sub_sub_cancel_right, ← add_assoc]
  centred k := by
    simp only [sub_sub_sub_cancel_right, ← add_assoc]
    exact h.centred (a + k)

 
theorem measure_exists_le_abs_le (h : BoundedMartingale μ ℱ S b) (K : ℕ) {ε A : ℝ} (hε : 0 < ε)
    (hA : ∑ j ∈ range K, b j ^ 2 ≤ A) :
    μ {ω | ∃ i ≤ K, ε ≤ |S i ω|} ≤ ENNReal.ofReal (3 * A ^ 2 / ε ^ 4) := by
  have hε4 : 0 < ε ^ 4 := by positivity
  have h1 := maximal_ineq h.submartingale_pow_four (fun k ω => Even.pow_nonneg (by decide) (S k ω))
    (ε := (ε ^ 4).toNNReal) K
  have h2 : {ω | ((ε ^ 4).toNNReal : ℝ) ≤
      (range (K + 1)).sup' nonempty_range_add_one fun k => S k ω ^ 4} =
        {ω | ∃ i ≤ K, ε ≤ |S i ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, le_sup'_iff, mem_range, Nat.lt_succ_iff,
      Real.coe_toNNReal _ hε4.le]
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [← Even.pow_abs (by decide : Even 4) (S i ω)]
    exact pow_le_pow_iff_left₀ hε.le (abs_nonneg _) (by decide)
  rw [h2] at h1
  have h3 : ∫ ω, S K ω ^ 4 ∂μ ≤ 3 * A ^ 2 := by
    have h4 := h.sharp_fourth_le K
    have h5 : ∫ ω, ‖S K ω‖ ^ 4 ∂μ = ∫ ω, S K ω ^ 4 ∂μ :=
      integral_congr_ae (ae_of_all _ fun ω => by
        simp only [Real.norm_eq_abs]
        exact Even.pow_abs (by decide) _)
    have h6 : (∑ j ∈ range K, b j ^ 2) ^ 2 ≤ A ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hA 2
    have h7 : 0 ≤ ∑ j ∈ range K, b j ^ 4 := sum_nonneg fun _ _ => Even.pow_nonneg (by decide) _
    rw [h5] at h4
    linarith
  have h8 : ∫ ω in {ω | ∃ i ≤ K, ε ≤ |S i ω|}, S K ω ^ 4 ∂μ ≤ 3 * A ^ 2 :=
    (setIntegral_le_integral (h.integrable_pow_four K)
      (ae_of_all _ fun ω => Even.pow_nonneg (by decide) _)).trans h3
  have h9 := h1.trans (ENNReal.ofReal_le_ofReal h8)
  rw [ENNReal.ofReal_div_of_pos hε4, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.2 hε4).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h9



theorem measure_exists_lt_abs_sub_le (h : BoundedMartingale μ ℱ S b) (a : ℕ) (β : ℕ∞) {ε A : ℝ}
    (hε : 0 < ε) (hA : ∀ K : ℕ, ((a + K : ℕ) : ℕ∞) ≤ β → ∑ j ∈ range K, b (a + j) ^ 2 ≤ A) :
    μ {ω | ∃ i : ℕ, ((a + i : ℕ) : ℕ∞) ≤ β ∧ ε < |S (a + i) ω - S a ω|} ≤
      ENNReal.ofReal (3 * A ^ 2 / ε ^ 4) := by
  have h1 (K : ℕ) : μ {ω | ∃ i ≤ K, ((a + i : ℕ) : ℕ∞) ≤ β ∧ ε < |S (a + i) ω - S a ω|} ≤
      ENNReal.ofReal (3 * A ^ 2 / ε ^ 4) := by
    induction K with
    | zero =>
      have h2 : {ω | ∃ i ≤ 0, ((a + i : ℕ) : ℕ∞) ≤ β ∧ ε < |S (a + i) ω - S a ω|} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        obtain ⟨i, hi, -, h3⟩ := hω
        rw [Nat.le_zero.1 hi, add_zero, sub_self, abs_zero] at h3
        exact absurd h3 (not_lt.2 hε.le)
      rw [h2, measure_empty]
      exact zero_le
    | succ K ih =>
      by_cases hK : ((a + (K + 1) : ℕ) : ℕ∞) ≤ β
      · refine (measure_mono ?_).trans ((h.later a).measure_exists_le_abs_le (K + 1) hε (hA _ hK))
        rintro ω ⟨i, hi, -, h3⟩
        exact ⟨i, hi, h3.le⟩
      · refine (measure_mono ?_).trans ih
        rintro ω ⟨i, hi, h2, h3⟩
        refine ⟨i, Nat.lt_succ_iff.1 (lt_of_le_of_ne hi fun h4 => hK ?_), h2, h3⟩
        rwa [h4] at h2
  have h2 : {ω | ∃ i : ℕ, ((a + i : ℕ) : ℕ∞) ≤ β ∧ ε < |S (a + i) ω - S a ω|} =
      ⋃ K : ℕ, {ω | ∃ i ≤ K, ((a + i : ℕ) : ℕ∞) ≤ β ∧ ε < |S (a + i) ω - S a ω|} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i, le_rfl, hi⟩, fun ⟨_, i, _, hi⟩ => ⟨i, hi⟩⟩
  have h3 : Monotone fun K : ℕ =>
      {ω | ∃ i ≤ K, ((a + i : ℕ) : ℕ∞) ≤ β ∧ ε < |S (a + i) ω - S a ω|} :=
    fun K L hKL ω ⟨i, hi, h4⟩ => ⟨i, hi.trans hKL, h4⟩
  rw [h2, h3.measure_iUnion]
  exact iSup_le h1

end BoundedMartingale

end CovarianceLoss.GaussianInterval
