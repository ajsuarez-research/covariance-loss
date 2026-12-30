import CovarianceLoss.RegressionCompletion

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped NNReal ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling.FixedDesign

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem scaled_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ℕ → E} {C : E} (hs : Tendsto (fun m : ℕ ↦ (m : ℝ) • S m) atTop (𝓝 C))
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) {r : ℝ} (hr : 0 < r)
    (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r)) :
    Tendsto (fun i ↦ (n i : ℝ) • (S (n i) - S (n i + k i))) atTop (𝓝 ((1 - r⁻¹) • C)) := by
  have hN : Tendsto (fun i ↦ n i + k i) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_add_right _ _) hn
  have ht := (hs.comp hn).sub ((hk.inv₀ hr.ne').smul (hs.comp hN))
  rw [sub_smul, one_smul]
  refine ht.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have hp : (n i : ℝ) + k i ≠ 0 := by positivity
  simp only [Function.comp_apply, smul_sub, smul_smul, inv_div, Nat.cast_add, div_mul_cancel₀ _ hp]

variable {w : ℕ → H} {S : ℕ → H → ℝ}

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem tail_split (n k : ℕ) (u : H)
    (h : ∀ m : ℕ, HasSum (fun j : ℕ ↦ ⟪u, w (m + j)⟫ ^ 2) (S m u)) :
    (∑ i : Fin k, ⟪u, w (n + i.val)⟫ ^ 2) + S (n + k) u = S n u := by
  have he := (h n).summable.sum_add_tsum_nat_add k
  rw [(h n).tsum_eq] at he
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ⟪u, w (n + j)⟫ ^ 2), ← (h (n + k)).tsum_eq]
  have hm (i : ℕ) : n + (i + k) = n + k + i := by omega
  simpa only [hm] using he

theorem stopped_covariance (n k : ℕ) (u : H)
    (h : ∀ m : ℕ, HasSum (fun j : ℕ ↦ ⟪u, w (m + j)⟫ ^ 2) (S m u))
    {P : Measure ℝ} [IsProbabilityMeasure P] (hp : MemLp id 2 P) (hv : Var[id; P] = 1) :
    Var[fun y ↦ ⟪u, y⟫; blockLaw (fun i : Fin k ↦ w (n + i.val)) P] =
      S n u - S (n + k) u := by
  rw [variance_block _ hp hv]
  exact eq_sub_iff_add_eq.mpr (tail_split n k u h)

theorem stopped_covariance_limit (u : H)
    (h : ∀ m : ℕ, HasSum (fun j : ℕ ↦ ⟪u, w (m + j)⟫ ^ 2) (S m u))
    {C : ℝ} (hs : Tendsto (fun m : ℕ ↦ (m : ℝ) * S m u) atTop (𝓝 C))
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) {r : ℝ} (hr : 1 < r)
    (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    {P : Measure ℝ} [IsProbabilityMeasure P] (hp : MemLp id 2 P) (hv : Var[id; P] = 1) :
    Tendsto (fun i ↦ (n i : ℝ) *
      Var[fun y ↦ ⟪u, y⟫; blockLaw (fun j : Fin (k i) ↦ w (n i + j.val)) P])
      atTop (𝓝 ((1 - r⁻¹) * C)) := by
  simp_rw [stopped_covariance _ _ u h hp hv]
  exact scaled_difference (S := fun m ↦ S m u) hs hn (zero_lt_one.trans hr) hk

end CovarianceLoss.HilbertCoupling.FixedDesign
