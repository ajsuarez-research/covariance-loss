import CovarianceLoss.MartingaleArray.ArrayLimit















namespace CovarianceLoss.MartingaleArray

open MeasureTheory ProbabilityTheory Filter Finset CovarianceLoss.GaussianInterval
open scoped Topology NNReal ENNReal

section Row

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {S v : ℕ → Ω → ℝ} {b : ℝ} {K : ℕ}

 
noncomputable def extendedRow (S : ℕ → Ω → ℝ) (K k : ℕ) (ω : Ω) : ℝ :=
  if k < K then S (k + 1) ω - S k ω else 0

theorem extendedRow_of_lt {k : ℕ} (hk : k < K) :
    extendedRow S K k = fun ω => S (k + 1) ω - S k ω := by
  funext ω
  rw [extendedRow, ite_eq_left hk]

theorem extendedRow_of_le {k : ℕ} (hk : K ≤ k) : extendedRow S K k = fun _ => 0 := by
  funext ω
  rw [extendedRow, ite_eq_right (not_lt.2 hk)]

theorem differenceRow_extendedRow (h : MartingaleRow μ ℱ S v b K) :
    DifferenceRow μ ℱ (extendedRow S K) where
  adapted k := by
    by_cases hk : k < K
    · rw [extendedRow_of_lt hk]
      exact (h.adapted _ hk).sub ((h.adapted _ hk.le).mono (ℱ.mono k.le_succ))
    · rw [extendedRow_of_le (not_lt.1 hk)]
      exact stronglyMeasurable_const
  memLp k := by
    by_cases hk : k < K
    · rw [extendedRow_of_lt hk]
      exact h.memLp_increment hk 2
    · rw [extendedRow_of_le (not_lt.1 hk)]
      exact memLp_const 0
  centred k := by
    by_cases hk : k < K
    · rw [extendedRow_of_lt hk]
      exact h.centred k hk
    · rw [extendedRow_of_le (not_lt.1 hk)]
      exact (condExp_const (ℱ.le k) (0 : ℝ)).eventuallyEq

omit [IsProbabilityMeasure μ] in
 
theorem sum_extendedRow (h : MartingaleRow μ ℱ S v b K) :
    ∀ᵐ ω ∂μ, ∀ N, K ≤ N → ∑ k ∈ range N, extendedRow S K k ω = S K ω := by
  filter_upwards [h.start] with ω hω N hN
  have h1 : ∑ k ∈ range N, extendedRow S K k ω = ∑ k ∈ range K, extendedRow S K k ω :=
    (sum_subset (range_mono hN) fun k _ hk => by
      rw [extendedRow_of_le (not_lt.1 fun h2 => hk (mem_range.2 h2))]).symm
  have h2 : ∑ k ∈ range K, extendedRow S K k ω = ∑ k ∈ range K, (S (k + 1) ω - S k ω) :=
    sum_congr rfl fun k hk => by rw [extendedRow_of_lt (mem_range.1 hk)]
  rw [h1, h2, sum_range_sub fun k => S k ω, hω, sub_zero]

 
theorem sum_predVar_extendedRow (h : MartingaleRow μ ℱ S v b K) :
    ∀ᵐ ω ∂μ, ∀ N, K ≤ N →
      ∑ k ∈ range N, (μ[fun ω => extendedRow S K k ω ^ 2 | ℱ k]) ω = ∑ k ∈ range K, v k ω := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k, (μ[fun ω => extendedRow S K k ω ^ 2 | ℱ k]) ω =
      if k < K then v k ω else 0 := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : k < K
    · simp only [ite_eq_left hk, extendedRow_of_lt hk]
      exact h.variance k hk
    · simp only [ite_eq_right hk, extendedRow_of_le (not_lt.1 hk)]
      have h2 : (fun _ : Ω => (0 : ℝ) ^ 2) = fun _ => 0 := by
        funext
        norm_num
      rw [h2]
      exact (condExp_const (ℱ.le k) (0 : ℝ)).eventuallyEq
  filter_upwards [h1] with ω hω N hN
  rw [← sum_subset (range_mono hN) fun k _ hk => by
    rw [hω, ite_eq_right fun h2 => hk (mem_range.2 h2)]]
  exact sum_congr rfl fun k hk => by rw [hω, ite_eq_left (mem_range.1 hk)]

omit [IsProbabilityMeasure μ] in
 
theorem lindebergSum_extendedRow (h : MartingaleRow μ ℱ S v b K) {ε : ℝ} (hε : 0 < ε)
    (hb : b < ε) :
    ∑' k, ∫⁻ ω in {ω | ε ≤ |extendedRow S K k ω|},
      ENNReal.ofReal (extendedRow S K k ω ^ 2) ∂μ = 0 := by
  refine tsum_eq_zero_iff.2 fun k => ?_
  have h1 : μ {ω | ε ≤ |extendedRow S K k ω|} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    by_cases hk : k < K
    · filter_upwards [h.bound k hk] with ω hω h2
      have h3 : ε ≤ |extendedRow S K k ω| := h2
      rw [extendedRow_of_lt hk] at h3
      linarith
    · refine .of_forall fun ω h2 => ?_
      have h3 : ε ≤ |extendedRow S K k ω| := h2
      rw [extendedRow_of_le (not_lt.1 hk), abs_zero] at h3
      linarith
  rw [Measure.restrict_eq_zero.2 h1, lintegral_zero_measure]

end Row

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (m n)} {S v : ∀ n, ℕ → Ω n → ℝ}
  {b : ℕ → ℝ} {K : ℕ → ℕ} {w : ℝ≥0}





theorem tendstoInDistribution_martingaleRow
    (h : ∀ n, MartingaleRow (μ n) (ℱ n) (S n) (v n) (b n) (K n)) (hb : Tendsto b atTop (𝓝 0))
    (hv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε ≤ |∑ j ∈ range (K n), v n j ω - w|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n => S n (K n)) atTop id μ (gaussianReal 0 w) := by
  refine tendstoInDistribution_of_lindeberg (Y := fun n => extendedRow (S n) (K n))
    (A := fun n ω => ∑ j ∈ range (K n), v n j ω) (fun n => differenceRow_extendedRow (h n))
    (fun n => ?_) (fun n => ?_) hv fun ε hε => ?_
  · filter_upwards [sum_extendedRow (h n)] with ω hω
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop (K n)).mono fun N hN => (hω N hN).symm)
  · filter_upwards [sum_predVar_extendedRow (h n)] with ω hω
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop (K n)).mono fun N hN => (hω N hN).symm)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb.eventually_lt_const hε] with n hn
    exact (lindebergSum_extendedRow (h n) hε hn).symm

end CovarianceLoss.MartingaleArray
