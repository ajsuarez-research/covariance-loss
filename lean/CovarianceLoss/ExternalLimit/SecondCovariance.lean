import CovarianceLoss.ExternalLimit.RowsInMeasure


























namespace CovarianceLoss.ExternalLimit

open MeasureTheory Filter Finset
open scoped Topology ENNReal RealInnerProductSpace

section Deterministic



theorem tendsto_sum_mul_of_tendsto_zero {s : ℕ → Finset ℕ} {p : ℕ → ℕ → ℝ} {ε α : ℕ → ℝ}
    {C : ℝ} (hp0 : ∀ n, ∀ j ∈ s n, 0 ≤ p n j) (hpα : ∀ n, ∀ j ∈ s n, p n j ≤ α n)
    (hα0 : ∀ n, 0 ≤ α n) (hα : Tendsto α atTop (𝓝 0)) (hpC : ∀ n, ∑ j ∈ s n, p n j ≤ C)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j ∈ s n, p n j * ε j) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (sum_nonneg (hp0 0)).trans (hpC 0)
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = η / (2 * (C + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hε δ hδ0
  have hsmall (j : ℕ) (hj : J ≤ j) : |ε j| ≤ δ := by
    have h := hJ j hj
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  obtain ⟨Sε, hSε⟩ : ∃ Sε : ℝ, Sε = ∑ j ∈ range J, |ε j| := ⟨_, rfl⟩
  have h1 : Tendsto (fun n => α n * Sε) atTop (𝓝 0) := by
    have h := hα.mul_const Sε
    rwa [zero_mul] at h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (h1.eventually (eventually_lt_nhds (show (0 : ℝ) < η / 2 by positivity)))
  refine ⟨n₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hterm (j : ℕ) (hj : j ∈ s n) :
      |p n j * ε j| ≤ α n * (if j < J then |ε j| else 0) + δ * p n j := by
    rw [abs_mul, abs_of_nonneg (hp0 n j hj)]
    have h2 : 0 ≤ δ * p n j := mul_nonneg hδ0.le (hp0 n j hj)
    split_ifs with hjJ
    · have h3 := mul_le_mul_of_nonneg_right (hpα n j hj) (abs_nonneg (ε j))
      linarith
    · rw [mul_zero, zero_add, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hsmall j (not_lt.1 hjJ)) (hp0 n j hj)
  have hind : ∑ j ∈ s n, (if j < J then |ε j| else 0) ≤ Sε := by
    rw [hSε, ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => abs_nonneg _
    exact mem_range.2 (mem_filter.1 hj).2
  have h3 : δ * C ≤ η / 2 := by
    have e : η / 2 = δ * (C + 1) := by
      rw [hδ]
      field_simp
    rw [e]
    nlinarith
  calc |∑ j ∈ s n, p n j * ε j| ≤ ∑ j ∈ s n, |p n j * ε j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s n, (α n * (if j < J then |ε j| else 0) + δ * p n j) := sum_le_sum hterm
    _ = α n * ∑ j ∈ s n, (if j < J then |ε j| else 0) + δ * ∑ j ∈ s n, p n j := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ α n * Sε + δ * C :=
        add_le_add (mul_le_mul_of_nonneg_left hind (hα0 n))
          (mul_le_mul_of_nonneg_left (hpC n) hδ0.le)
    _ < η := by linarith [hn₀ n hn]




theorem sum_Ico_succ_sub_eq (F : ℕ → ℕ → ℝ) {K n : ℕ} (hKn : K ≤ n) :
    ∑ j ∈ Ico K n, (F (j + 1) (j + 1) - F (j + 1) j) =
      F n n - F K K + ∑ j ∈ Ico K n, (F j j - F (j + 1) j) := by
  have h : ∑ j ∈ Ico K n, (F (j + 1) (j + 1) - F (j + 1) j) =
      ∑ j ∈ Ico K n, (F (j + 1) (j + 1) - F j j) + ∑ j ∈ Ico K n, (F j j - F (j + 1) j) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h, sum_Ico_sub (fun j => F j j) hKn]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem abs_inner_apply_le (X : H →L[ℝ] H) (x : H) : |⟪x, X x⟫| ≤ ‖X‖ * ‖x‖ ^ 2 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖x‖ * ‖X x‖ ≤ ‖x‖ * (‖X‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (X.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

 
theorem abs_inner_sub_inner_le (X : H →L[ℝ] H) (x y : H) :
    |⟪x, X x⟫ - ⟪y, X y⟫| ≤ ‖X‖ * ‖x - y‖ * (‖x‖ + ‖y‖) := by
  have e : ⟪x, X x⟫ - ⟪y, X y⟫ = ⟪x - y, X x⟫ + ⟪y, X (x - y)⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [e]
  have h1 : |⟪x - y, X x⟫| ≤ ‖x - y‖ * (‖X‖ * ‖x‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (X.le_opNorm x) (norm_nonneg _))
  have h2 : |⟪y, X (x - y)⟫| ≤ ‖y‖ * (‖X‖ * ‖x - y‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (X.le_opNorm _) (norm_nonneg _))
  calc |⟪x - y, X x⟫ + ⟪y, X (x - y)⟫| ≤ |⟪x - y, X x⟫| + |⟪y, X (x - y)⟫| := abs_add_le _ _
    _ ≤ ‖x - y‖ * (‖X‖ * ‖x‖) + ‖y‖ * (‖X‖ * ‖x - y‖) := add_le_add h1 h2
    _ = _ := by ring






theorem abs_sum_inner_le_of_partial_sums {D : ℕ → H →L[ℝ] H} {c : ℕ → H} {b K₀ K₁ : ℝ}
    {g : ℕ → ℝ} {K m : ℕ} (hK₀ : 0 ≤ K₀) (hg0 : ∀ k, 0 ≤ g k)
    (hcb : ∀ k < m + K + 1, ‖c k‖ ≤ b)
    (hdiff : ∀ k, K ≤ k → k + 1 < m + K + 1 → ‖c k - c (k + 1)‖ ≤ K₀ * g k * ‖c (k + 1)‖)
    (hlast : ‖c (m + K)‖ ^ 2 ≤ K₁ * g (m + K)) :
    |∑ k ∈ range (m + K + 1), ⟪c k, D k (c k)⟫| ≤
      b ^ 2 * (∑ k ∈ range (K + 1), ‖D k‖ + ‖∑ i ∈ Icc 1 K, D i‖) +
        (K₁ * (g (m + K) * ‖∑ i ∈ Icc 1 (m + K), D i‖) +
          ∑ j ∈ Ico K (m + K), 2 * K₀ * (‖c j‖ ^ 2 + ‖c (j + 1)‖ ^ 2) *
            (g j * ‖∑ i ∈ Icc 1 j, D i‖)) := by
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : ℕ → H →L[ℝ] H, Ξ = fun l => ∑ i ∈ Icc 1 l, D i := ⟨_, rfl⟩
  have hΞl (l : ℕ) : Ξ l = ∑ i ∈ Icc 1 l, D i := by rw [hΞ]
  have hΞs (l : ℕ) : Ξ (l + 1) = Ξ l + D (l + 1) := by
    rw [hΞl, hΞl, sum_Icc_succ_top (by omega)]
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℝ, F = fun k l => ⟪c k, Ξ l (c k)⟫ := ⟨_, rfl⟩
  have hFkl (k l : ℕ) : F k l = ⟪c k, Ξ l (c k)⟫ := by rw [hF]
  have h1 : ∑ k ∈ range (m + K + 1), ⟪c k, D k (c k)⟫ =
      ∑ k ∈ range (K + 1), ⟪c k, D k (c k)⟫ +
        (F (m + K) (m + K) - F K K + ∑ j ∈ Ico K (m + K), (F j j - F (j + 1) j)) := by
    rw [← sum_Ico_succ_sub_eq F (Nat.le_add_left K m),
      ← sum_range_add_sum_Ico _ (by omega : K + 1 ≤ m + K + 1),
      ← sum_Ico_add' (fun k => ⟪c k, D k (c k)⟫) K (m + K) 1]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have e : (Ξ j + D (j + 1)) (c (j + 1)) = Ξ j (c (j + 1)) + D (j + 1) (c (j + 1)) := rfl
    rw [hFkl, hFkl, hΞs, e, inner_add_right, add_sub_cancel_left]
  have hc2 (k : ℕ) (hk : k < m + K + 1) : ‖c k‖ ^ 2 ≤ b ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hcb k hk) 2
  have h2 : |∑ k ∈ range (K + 1), ⟪c k, D k (c k)⟫| ≤ b ^ 2 * ∑ k ∈ range (K + 1), ‖D k‖ := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    refine (abs_inner_apply_le (D k) (c k)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hc2 k (by have := mem_range.1 hk; omega)) (norm_nonneg _)
  have h3 : |F K K| ≤ b ^ 2 * ‖∑ i ∈ Icc 1 K, D i‖ := by
    rw [hFkl, ← hΞl, mul_comm]
    exact (abs_inner_apply_le _ _).trans
      (mul_le_mul_of_nonneg_left (hc2 K (by omega)) (norm_nonneg _))
  have h4 : |F (m + K) (m + K)| ≤ K₁ * (g (m + K) * ‖∑ i ∈ Icc 1 (m + K), D i‖) := by
    rw [hFkl, ← hΞl]
    refine (abs_inner_apply_le _ _).trans ?_
    calc ‖Ξ (m + K)‖ * ‖c (m + K)‖ ^ 2 ≤ ‖Ξ (m + K)‖ * (K₁ * g (m + K)) :=
          mul_le_mul_of_nonneg_left hlast (norm_nonneg _)
      _ = _ := by ring
  have h5 (j : ℕ) (hj : j ∈ Ico K (m + K)) : |F j j - F (j + 1) j| ≤
      2 * K₀ * (‖c j‖ ^ 2 + ‖c (j + 1)‖ ^ 2) * (g j * ‖∑ i ∈ Icc 1 j, D i‖) := by
    obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
    rw [hFkl, hFkl, ← hΞl]
    refine (abs_inner_sub_inner_le (Ξ j) (c j) (c (j + 1))).trans ?_
    have h6 := hdiff j hj1 (by omega)
    have h8 : ‖c (j + 1)‖ * (‖c j‖ + ‖c (j + 1)‖) ≤ 2 * (‖c j‖ ^ 2 + ‖c (j + 1)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖c j‖ - ‖c (j + 1)‖), sq_nonneg ‖c j‖, sq_nonneg ‖c (j + 1)‖]
    have h7 : ‖c j - c (j + 1)‖ * (‖c j‖ + ‖c (j + 1)‖) ≤
        K₀ * g j * (2 * (‖c j‖ ^ 2 + ‖c (j + 1)‖ ^ 2)) :=
      calc ‖c j - c (j + 1)‖ * (‖c j‖ + ‖c (j + 1)‖)
          ≤ K₀ * g j * ‖c (j + 1)‖ * (‖c j‖ + ‖c (j + 1)‖) :=
            mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = K₀ * g j * (‖c (j + 1)‖ * (‖c j‖ + ‖c (j + 1)‖)) := by ring
        _ ≤ K₀ * g j * (2 * (‖c j‖ ^ 2 + ‖c (j + 1)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h8 (mul_nonneg hK₀ (hg0 j))
    calc ‖Ξ j‖ * ‖c j - c (j + 1)‖ * (‖c j‖ + ‖c (j + 1)‖)
        = ‖Ξ j‖ * (‖c j - c (j + 1)‖ * (‖c j‖ + ‖c (j + 1)‖)) := by ring
      _ ≤ ‖Ξ j‖ * (K₀ * g j * (2 * (‖c j‖ ^ 2 + ‖c (j + 1)‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left h7 (norm_nonneg _)
      _ = _ := by ring
  have h9 : |∑ j ∈ Ico K (m + K), (F j j - F (j + 1) j)| ≤
      ∑ j ∈ Ico K (m + K), 2 * K₀ * (‖c j‖ ^ 2 + ‖c (j + 1)‖ ^ 2) *
        (g j * ‖∑ i ∈ Icc 1 j, D i‖) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum h5)
  have h10 := abs_add_le (∑ k ∈ range (K + 1), ⟪c k, D k (c k)⟫)
    (F (m + K) (m + K) - F K K + ∑ j ∈ Ico K (m + K), (F j j - F (j + 1) j))
  have h11 := abs_add_le (F (m + K) (m + K) - F K K)
    (∑ j ∈ Ico K (m + K), (F j j - F (j + 1) j))
  have h12 : |F (m + K) (m + K) - F K K| ≤ |F (m + K) (m + K)| + |F K K| := by
    have h := abs_add_le (F (m + K) (m + K)) (-F K K)
    rwa [abs_neg, ← sub_eq_add_neg] at h
  rw [h1, mul_add]
  linarith

end Deterministic

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {ν : Measure Ω} [IsFiniteMeasure ν]



theorem tendstoInMeasure_of_abs_le_add {S P W : ℕ → Ω → ℝ}
    (hS : ∀ n, AEStronglyMeasurable (S n) ν)
    (hP : ∀ᵐ ω ∂ν, Tendsto (fun n => P n ω) atTop (𝓝 0))
    (hW : TendstoInMeasure ν W atTop 0)
    (hle : ∀ᵐ ω ∂ν, ∀ᶠ n in atTop, |S n ω| ≤ P n ω + |W n ω|) :
    TendstoInMeasure ν S atTop 0 := by
  rw [exists_seq_tendstoInMeasure_atTop_iff hS]
  intro ns hns
  obtain ⟨ms, hms, hae⟩ := (hW.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [hae, hP, hle] with ω h1 h2 h3
  have hnm : Tendsto (fun i => ns (ms i)) atTop atTop :=
    hns.tendsto_atTop.comp hms.tendsto_atTop
  have h4 : Tendsto (fun i => P (ns (ms i)) ω + |W (ns (ms i)) ω|) atTop (𝓝 0) := by
    have h := (h2.comp hnm).add h1.abs
    rw [Pi.zero_apply, abs_zero, add_zero] at h
    exact h
  rw [Pi.zero_apply]
  refine squeeze_zero_norm' ?_ h4
  filter_upwards [hnm.eventually h3] with i hi
  rwa [Real.norm_eq_abs]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]







theorem tendstoInMeasure_sum_inner_of_partial_sums {G : ℕ → Ω → H →L[ℝ] H} {c : ℕ → ℕ → H}
    {β g : ℕ → ℝ} {C K₀ K₁ : ℝ} {K : ℕ} (hG : ∀ k, AEStronglyMeasurable (G k) ν)
    (hΞi : ∀ k ≥ K, Integrable (fun ω => ∑ j ∈ Icc 1 k, G j ω) ν)
    (hΞ0 : Tendsto (fun k => g k * ∫ ω, ‖∑ j ∈ Icc 1 k, G j ω‖ ∂ν) atTop (𝓝 0))
    (hg0 : ∀ k, 0 ≤ g k) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hcβ : ∀ n, ∀ k < n, ‖c n k‖ ≤ β n) (hβ : Tendsto β atTop (𝓝 0))
    (hcC : ∀ n, ∑ k ∈ range n, ‖c n k‖ ^ 2 ≤ C)
    (hdiff : ∀ n k, K ≤ k → k + 1 < n → ‖c n k - c n (k + 1)‖ ≤ K₀ * g k * ‖c n (k + 1)‖)
    (hlast : ∀ n, K ≤ n → ‖c (n + 1) n‖ ^ 2 ≤ K₁ * g n) :
    TendstoInMeasure ν (fun n ω => ∑ k ∈ range n, ⟪c n k, G k ω (c n k)⟫) atTop 0 := by
  obtain ⟨Ξn, hΞn⟩ : ∃ Ξn : ℕ → Ω → ℝ, Ξn = fun k ω => ‖∑ j ∈ Icc 1 k, G j ω‖ := ⟨_, rfl⟩
  have hΞnk (k : ℕ) (ω : Ω) : Ξn k ω = ‖∑ j ∈ Icc 1 k, G j ω‖ := by rw [hΞn]
  have hΞn0 (k : ℕ) (ω : Ω) : 0 ≤ Ξn k ω := by
    rw [hΞnk]
    exact norm_nonneg _
  have hΞni (k : ℕ) (hk : K ≤ k) : Integrable (Ξn k) ν := by
    rw [hΞn]
    exact (hΞi k hk).norm
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℕ → ℝ, ε = fun k => g k * ∫ ω, Ξn k ω ∂ν := ⟨_, rfl⟩
  have hεk (k : ℕ) : ε k = g k * ∫ ω, Ξn k ω ∂ν := by rw [hεdef]
  have hε : Tendsto ε atTop (𝓝 0) := by
    rw [hεdef, hΞn]
    exact hΞ0
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ → ℝ, p = fun m j =>
      2 * K₀ * (‖c (m + K + 1) j‖ ^ 2 + ‖c (m + K + 1) (j + 1)‖ ^ 2) := ⟨_, rfl⟩
  have hpmj (m j : ℕ) :
      p m j = 2 * K₀ * (‖c (m + K + 1) j‖ ^ 2 + ‖c (m + K + 1) (j + 1)‖ ^ 2) := by rw [hp]
  have hp0 (m j : ℕ) : 0 ≤ p m j := by
    rw [hpmj]
    positivity
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Ω → ℝ, W = fun m ω =>
      K₁ * (g (m + K) * Ξn (m + K) ω) + ∑ j ∈ Ico K (m + K), p m j * (g j * Ξn j ω) :=
    ⟨_, rfl⟩
  have hWm (m : ℕ) (ω : Ω) : W m ω =
      K₁ * (g (m + K) * Ξn (m + K) ω) + ∑ j ∈ Ico K (m + K), p m j * (g j * Ξn j ω) := by
    rw [hW]
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Ω → ℝ, P = fun m ω =>
      β (m + K + 1) ^ 2 * (∑ k ∈ range (K + 1), ‖G k ω‖ + Ξn K ω) := ⟨_, rfl⟩
  have hPm (m : ℕ) (ω : Ω) :
      P m ω = β (m + K + 1) ^ 2 * (∑ k ∈ range (K + 1), ‖G k ω‖ + Ξn K ω) := by rw [hP]
  have hW0 (m : ℕ) (ω : Ω) : 0 ≤ W m ω := by
    rw [hWm]
    exact add_nonneg (mul_nonneg hK₁ (mul_nonneg (hg0 _) (hΞn0 _ _)))
      (sum_nonneg fun j _ => mul_nonneg (hp0 m j) (mul_nonneg (hg0 j) (hΞn0 j ω)))
  have hi1 (m : ℕ) : Integrable (fun ω => K₁ * (g (m + K) * Ξn (m + K) ω)) ν :=
    ((hΞni (m + K) (Nat.le_add_left K m)).const_mul _).const_mul _
  have hi2 (m j : ℕ) (hj : j ∈ Ico K (m + K)) :
      Integrable (fun ω => p m j * (g j * Ξn j ω)) ν :=
    ((hΞni j (mem_Ico.1 hj).1).const_mul _).const_mul _
  have hWi (m : ℕ) : Integrable (W m) ν := by
    have h : Integrable (fun ω => K₁ * (g (m + K) * Ξn (m + K) ω) +
        ∑ j ∈ Ico K (m + K), p m j * (g j * Ξn j ω)) ν :=
      (hi1 m).add (integrable_finsetSum _ (hi2 m))
    rwa [hW]
  have hWint (m : ℕ) : ∫ ω, W m ω ∂ν =
      K₁ * ε (m + K) + ∑ j ∈ Ico K (m + K), p m j * ε j := by
    simp only [hWm, hεk]
    rw [integral_add (hi1 m) (integrable_finsetSum _ (hi2 m)), integral_const_mul,
      integral_const_mul, integral_finsetSum _ (hi2 m)]
    simp only [integral_const_mul]
  have hβs : Tendsto (fun m => β (m + K + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (K + 1)).2 hβ
  have hβ0 (n : ℕ) : 0 ≤ β (n + 1) := (norm_nonneg _).trans (hcβ (n + 1) 0 n.succ_pos)
  have hsq (m j : ℕ) (hj : j < m + K + 1) : ‖c (m + K + 1) j‖ ^ 2 ≤ β (m + K + 1) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hcβ _ j hj) 2
  have hWlim : Tendsto (fun m => ∫ ω, |W m ω| ∂ν) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => K₁ * ε (m + K)) atTop (𝓝 0) := by
      have h := ((tendsto_add_atTop_iff_nat K).2 hε).const_mul K₁
      rwa [mul_zero] at h
    have hα : Tendsto (fun m => 2 * K₀ * 2 * β (m + K + 1) ^ 2) atTop (𝓝 0) := by
      have h := (hβs.pow 2).const_mul (2 * K₀ * 2)
      rwa [zero_pow two_ne_zero, mul_zero] at h
    have h2 : Tendsto (fun m => ∑ j ∈ Ico K (m + K), p m j * ε j) atTop (𝓝 0) := by
      refine tendsto_sum_mul_of_tendsto_zero (s := fun m => Ico K (m + K))
        (α := fun m => 2 * K₀ * 2 * β (m + K + 1) ^ 2) (C := 2 * K₀ * (C + C))
        (fun m j _ => hp0 m j) (fun m j hj => ?_) (fun m => by positivity) hα (fun m => ?_) hε
      · obtain ⟨-, hj2⟩ := mem_Ico.1 hj
        rw [hpmj]
        have h3 := hsq m j (by omega)
        have h4 := hsq m (j + 1) (by omega)
        calc 2 * K₀ * (‖c (m + K + 1) j‖ ^ 2 + ‖c (m + K + 1) (j + 1)‖ ^ 2)
            ≤ 2 * K₀ * (β (m + K + 1) ^ 2 + β (m + K + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)
          _ = _ := by ring
      · simp only [hpmj]
        rw [← mul_sum, sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · refine (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
            fun _ _ _ => sq_nonneg _).trans (hcC (m + K + 1))
          have := mem_Ico.1 hj
          exact mem_range.2 (by omega)
        · rw [sum_Ico_add' (fun k => ‖c (m + K + 1) k‖ ^ 2) K (m + K) 1]
          refine (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
            fun _ _ _ => sq_nonneg _).trans (hcC (m + K + 1))
          have := mem_Ico.1 hj
          exact mem_range.2 (by omega)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun m => ?_
    rw [integral_congr_ae (.of_forall fun ω => abs_of_nonneg (hW0 m ω)), hWint]
  have hWmeas : TendstoInMeasure ν W atTop 0 := tendstoInMeasure_of_tendsto_integral_abs hWi hWlim
  have hPlim : ∀ᵐ ω ∂ν, Tendsto (fun m => P m ω) atTop (𝓝 0) := .of_forall fun ω => by
    have h := (hβs.pow 2).mul_const (∑ k ∈ range (K + 1), ‖G k ω‖ + Ξn K ω)
    rw [zero_pow two_ne_zero, zero_mul] at h
    simp only [hPm]
    exact h
  have hSm (m : ℕ) : AEStronglyMeasurable
      (fun ω => ∑ k ∈ range (m + K + 1), ⟪c (m + K + 1) k, G k ω (c (m + K + 1) k)⟫) ν :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      aestronglyMeasurable_const.inner ((hG k).apply_continuousLinearMap _)
  have hshift : TendstoInMeasure ν
      (fun m ω => ∑ k ∈ range (m + K + 1), ⟪c (m + K + 1) k, G k ω (c (m + K + 1) k)⟫)
      atTop 0 := by
    refine tendstoInMeasure_of_abs_le_add hSm hPlim hWmeas (.of_forall fun ω => .of_forall
      fun m => ?_)
    have h := abs_sum_inner_le_of_partial_sums (D := fun k => G k ω) (c := c (m + K + 1))
      (b := β (m + K + 1)) (K₁ := K₁) (K := K) (m := m) hK₀ hg0 (hcβ (m + K + 1))
      (fun k hk1 hk2 => hdiff (m + K + 1) k hk1 hk2) (hlast (m + K) (Nat.le_add_left K m))
    rw [abs_of_nonneg (hW0 m ω), hPm, hWm]
    simp only [hΞnk, hpmj]
    exact h
  exact fun η hη => (tendsto_add_atTop_iff_nat (K + 1)).1 (hshift η hη)

end CovarianceLoss.ExternalLimit
