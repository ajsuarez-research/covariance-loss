import CovarianceLoss.RegressionTail

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped NNReal ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling.FixedDesign

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {V : ℕ → H →L[ℝ] H} {x : ℕ → H} {s : ℕ → ℝ} {D B σ : ℝ}

theorem Updates.tail_limit (h : Updates V x) (h0 : (V 0).IsPositive) {L : H →L[ℝ] H}
    (hv : Tendsto (fun n : ℕ ↦ (n : ℝ) • V n) atTop (𝓝 L)) (hb : ∀ j, ‖x j‖ ≤ B)
    (hd : ∀ j, |s j| ≤ D) (hs : Tendsto s atTop (𝓝 σ)) (u : H) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * varianceTail V x s n u) atTop
      (𝓝 (σ ^ 2 * ⟪u, L u⟫)) := by
  have hlim := form_limit hv u
  have hv0 := inverse_vanishes hv
  have hg : Tendsto (fun j ↦ s j ^ 2 * gain (V j) (x j)) atTop (𝓝 (σ ^ 2)) := by
    simpa only [mul_one] using (hs.pow 2).mul (gain_limit hv0 hb)
  have he : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (varianceTail V x s n u - σ ^ 2 * ⟪u, V n u⟫)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let C := |⟪u, L u⟫| + 1
    have hc : 0 < C := by unfold C; positivity
    have hc' : ⟪u, L u⟫ < C := (le_abs_self _).trans_lt (lt_add_one _)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hg) _ (div_pos hε hc))
    filter_upwards [eventually_ge_atTop N, hlim.eventually (gt_mem_nhds hc')] with n hn hn'
    have htail := h.tail_error h0 hv0 hd u n (c := σ ^ 2) (ε := ε / C) fun j hj ↦ by
      simpa only [Real.dist_eq] using (hN j (hn.trans hj)).le
    rw [Real.dist_eq, sub_zero, abs_mul, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg n)).trans_lt ?_
    rw [mul_left_comm]
    exact (mul_lt_mul_of_pos_left hn' (div_pos hε hc)).trans_eq (div_mul_cancel₀ _ hc.ne')
  have ht := he.add (hlim.const_mul (σ ^ 2))
  rw [zero_add] at ht
  refine ht.congr fun i ↦ ?_
  ring

variable [CompleteSpace H]

theorem Updates.fixed_design (h : Updates V x) (h0 : (V 0).IsPositive) {A : H →L[ℝ] H}
    (ha : A * V 0 = 1) {C : H →L[ℝ] H} (hc : IsUnit C)
    (hx : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, rankOne ℝ (x i) (x i))
      atTop (𝓝 C)) (hb : ∀ j, ‖x j‖ ≤ B)
    (hd : ∀ j, |s j| ≤ D) (hs : Tendsto s atTop (𝓝 σ)) (u : H) :
    (∀ n : ℕ, HasSum (fun j : ℕ ↦ ⟪u, weight (V (n + j)) (x (n + j)) (s (n + j))⟫ ^ 2)
      (varianceTail V x s n u)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * varianceTail V x s n u) atTop
      (𝓝 (σ ^ 2 * ⟪u, Ring.inverse C u⟫)) := by
  have hv := h.scaled_inverse h0 ha hc hx
  exact ⟨h.hasSum_tail h0 (inverse_vanishes hv) hd u, h.tail_limit h0 hv hb hd hs u⟩

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem Updates.fixed_design_horizon (h : Updates V x) (h0 : (V 0).IsPositive)
    {A : H →L[ℝ] H} (ha : A * V 0 = 1) {C : H →L[ℝ] H} (hc : IsUnit C)
    (hx : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, rankOne ℝ (x i) (x i))
      atTop (𝓝 C)) (hb : ∀ j, ‖x j‖ ≤ B) (hd : ∀ j, |s j| ≤ D)
    (hs : Tendsto s atTop (𝓝 σ)) (u : H) {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {r : ℝ} (hr : 1 < r) (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    {P : Measure ℝ} [IsProbabilityMeasure P] (hp : MemLp id 2 P) (hv : Var[id; P] = 1) :
    (∀ m j : ℕ, Var[fun y ↦ ⟪u, y⟫; blockLaw (weights V x s m j) P] =
      varianceTail V x s m u - varianceTail V x s (m + j) u) ∧
    Tendsto (fun i ↦ (n i : ℝ) *
      Var[fun y ↦ ⟪u, y⟫; blockLaw (weights V x s (n i) (k i)) P]) atTop
      (𝓝 ((1 - r⁻¹) * (σ ^ 2 * ⟪u, Ring.inverse C u⟫))) := by
  obtain ⟨ht, hl⟩ := h.fixed_design h0 ha hc hx hb hd hs u
  let w (m : ℕ) := weight (V m) (x m) (s m)
  exact ⟨fun m j ↦ stopped_covariance (w := w) (S := varianceTail V x s) m j u ht hp hv,
    stopped_covariance_limit (w := w) (S := varianceTail V x s) u ht hl hn hr hk hp hv⟩

end CovarianceLoss.HilbertCoupling.FixedDesign
