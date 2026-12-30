import CovarianceLoss.QuantilePosterior.RowLimit













namespace CovarianceLoss.QuantilePosterior

open MeasureTheory ProbabilityTheory Filter Finset unitInterval
open CovarianceLoss.HilbertCoupling.QuantileProcess
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

 
theorem tendstoInMeasure_of_pow_four [IsFiniteMeasure P] {E : Type*} [NormedAddCommGroup E]
    {D : ℕ → Ω → E} {c : ℕ → ℝ} (hi : ∀ n, Integrable (fun ω => ‖D n ω‖ ^ 4) P)
    (hc : ∀ n, ∫ ω, ‖D n ω‖ ^ 4 ∂P ≤ c n) (h0 : Tendsto c atTop (𝓝 0)) :
    TendstoInMeasure P D atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have h1 : Tendsto (fun n => c n / ε ^ 4) atTop (𝓝 0) := by simpa using h0.div_const (ε ^ 4)
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) h1
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ (hc n)
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => pow_nonneg (norm_nonneg (D n ω)) 4) (hi n) (ε ^ 4))
  refine mul_le_mul_of_nonneg_left (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _))
    (by positivity)
  have h2 : ε ≤ ‖D n ω‖ := by simpa using hω
  exact pow_le_pow_left₀ hε.le h2 4

variable [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  [IsProbabilityMeasure Q] {Z : Ω' → Path} {K : I → I → ℝ}

 
theorem tendstoInDistribution_limitSum {h : ℕ → ℕ → Ω → Path} {w : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {V : ℝ}
    {X : ℕ → Ω → Path} (H : ∀ n, RankPaths (h n) P) (hw : ∀ n, Summable fun i => w n i ^ 2)
    (hb : Tendsto b atTop (𝓝 0)) (hwb : ∀ n i, |w n i| ≤ b n) (hV : ∀ n, ∑' i, w n i ^ 2 ≤ V)
    (hK : ∀ u v, Tendsto (fun n => ∑' i, w n i ^ 2 * rankCov (h n i) P u v) atTop (𝓝 (K u v)))
    (hX : ∀ n, IsLimitSum (w n) (h n) (X n) P) (hZ : IsGaussianPath Z K Q) :
    TendstoInDistribution X atTop Z (fun _ => P) Q := by
  have h1 (n : ℕ) : ∃ k : ℕ, ∑' i, w n (k + i) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
    have h2 := (tendsto_sum_nat_add fun i => w n i ^ 2).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    obtain ⟨k, hk⟩ := h2.exists
    exact ⟨k, by simpa only [add_comm] using hk.le⟩
  choose k hk using h1
  have hs (n : ℕ) : Summable fun i => w n (k n + i) ^ 2 := by
    simpa only [add_comm] using (summable_nat_add_iff (k n)).2 (hw n)
  have h0 (n : ℕ) : 0 ≤ ∑' i, w n (k n + i) ^ 2 := tsum_nonneg fun i => sq_nonneg _
  have hr : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hfin : TendstoInDistribution (fun n => partialSum (w n) (h n) (k n)) atTop Z
      (fun _ => P) Q := by
    refine tendstoInDistribution_partialSum H hb hwb (V := V)
      (fun n => ((hw n).sum_le_tsum _ fun i _ => sq_nonneg _).trans (hV n)) (fun u v => ?_) hZ
    have h2 (n : ℕ) : |∑' i, w n i ^ 2 * rankCov (h n i) P u v -
        ∑ i ∈ range (k n), w n i ^ 2 * rankCov (h n i) P u v| ≤ 1 / ((n : ℝ) + 1) := by
      have h3 (i : ℕ) : ‖w n i ^ 2 * rankCov (h n i) P u v‖ ≤ w n i ^ 2 := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (sq_nonneg _) ((H n).abs_rankCov_le i u v)
      have h4 : Summable fun i => w n i ^ 2 * rankCov (h n i) P u v :=
        Summable.of_norm_bounded (hw n) h3
      rw [← h4.sum_add_tsum_nat_add (k n), add_sub_cancel_left, ← Real.norm_eq_abs]
      simp only [add_comm _ (k n)]
      exact (tsum_of_norm_bounded (hs n).hasSum fun i => h3 (k n + i)).trans (hk n)
    have h5 : Tendsto (fun n => ∑' i, w n i ^ 2 * rankCov (h n i) P u v -
        ∑ i ∈ range (k n), w n i ^ 2 * rankCov (h n i) P u v) atTop (𝓝 0) :=
      squeeze_zero_norm h2 hr
    simpa using (hK u v).sub h5
  refine tendstoInDistribution_of_tendstoInMeasure_sub X Z hfin ?_
    fun n => (hX n).aemeasurable (H n)
  refine tendstoInMeasure_of_pow_four (c := fun n => 38400 * (1 / ((n : ℝ) + 1)) ^ 2)
    (fun n => ((hX n).integral_norm_sub_partialSum_le (H n) (hw n) (k n)).1)
    (fun n => ((hX n).integral_norm_sub_partialSum_le (H n) (hw n) (k n)).2.trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 n) (hk n) 2) (by norm_num)
  · simpa using (hr.pow 2).const_mul 38400

 
theorem tendsto_tsum_mul {a : ℕ → ℕ → ℝ} {x : ℕ → ℝ} {c s : ℝ} (ha0 : ∀ n i, 0 ≤ a n i)
    (ha : ∀ n, Summable (a n)) (has : Tendsto (fun n => ∑' i, a n i) atTop (𝓝 s))
    (hx : Tendsto x atTop (𝓝 c)) :
    Tendsto (fun n => ∑' i, a n i * x (n + i)) atTop (𝓝 (s * c)) := by
  obtain ⟨B, hB⟩ := hx.abs.bddAbove_range
  have hsum (n : ℕ) : Summable fun i => a n i * x (n + i) :=
    Summable.of_norm_bounded ((ha n).mul_right B) fun i => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 n i)]
      exact mul_le_mul_of_nonneg_left (hB ⟨n + i, rfl⟩) (ha0 n i)
  have hs0 : 0 ≤ s := ge_of_tendsto' has fun n => tsum_nonneg (ha0 n)
  have h1 : Tendsto (fun n => ∑' i, a n i * x (n + i) - (∑' i, a n i) * c) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < ε / (s + 1) / 2 := by positivity
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 hx _ hδ
    obtain ⟨m', hm'⟩ := eventually_atTop.1 (has.eventually (gt_mem_nhds (lt_add_one s)))
    refine ⟨max m m', fun n hn => ?_⟩
    have hs1 := (hm' n (le_of_max_le_right hn)).le
    rw [dist_zero_right, ← tsum_mul_right, ← (hsum n).tsum_sub ((ha n).mul_right c)]
    have h2 (i : ℕ) : ‖a n i * x (n + i) - a n i * c‖ ≤ a n i * (ε / (s + 1) / 2) := by
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (ha0 n i)]
      refine mul_le_mul_of_nonneg_left ?_ (ha0 n i)
      rw [← dist_eq_norm]
      exact (hm (n + i) ((le_of_max_le_left hn).trans (Nat.le_add_right n i))).le
    refine (tsum_of_norm_bounded ((ha n).mul_right _).hasSum h2).trans_lt ?_
    rw [tsum_mul_right]
    refine (mul_le_mul_of_nonneg_right hs1 hδ.le).trans_lt ?_
    rw [div_div, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  simpa using h1.add (has.mul_const c)

 
theorem tendstoInDistribution_tail {h : ℕ → Ω → Path} (H : RankPaths h P) {γ : ℕ → ℝ}
    (hγ : Summable fun i => γ i ^ 2) {S : ℕ → Ω → Path}
    (hS : ∀ n, IsLimitSum (fun i => γ (n + i)) (fun i => h (n + i)) (S n) P) {c b : ℕ → ℝ} {s : ℝ}
    (hc : Tendsto (fun n => c n ^ 2 * ∑' i, γ (n + i) ^ 2) atTop (𝓝 (s ^ 2)))
    (hb : Tendsto b atTop (𝓝 0)) (hcb : ∀ n i, |c n * γ (n + i)| ≤ b n)
    (hK : ∀ u v, Tendsto (fun i => rankCov (h i) P u v) atTop (𝓝 (K u v)))
    (hZ : IsGaussianPath Z (fun u v => s ^ 2 * K u v) Q) :
    TendstoInDistribution (fun n ω => c n • S n ω) atTop Z (fun _ => P) Q := by
  have h1 (n : ℕ) : Summable fun i => (c n * γ (n + i)) ^ 2 := by
    simp only [mul_pow]
    exact Summable.mul_left _ (by simpa only [add_comm] using (summable_nat_add_iff n).2 hγ)
  have h2 (n : ℕ) : ∑' i, (c n * γ (n + i)) ^ 2 = c n ^ 2 * ∑' i, γ (n + i) ^ 2 := by
    simp only [mul_pow]
    exact tsum_mul_left
  obtain ⟨V, hV⟩ := hc.bddAbove_range
  refine tendstoInDistribution_limitSum (fun n => H.shift n) h1 hb hcb (V := V)
    (fun n => (h2 n).trans_le (hV ⟨n, rfl⟩)) (fun u v => ?_) (fun n => (hS n).const_smul (c n)) hZ
  refine tendsto_tsum_mul (a := fun n i => (c n * γ (n + i)) ^ 2)
    (x := fun i => rankCov (h i) P u v) (fun n i => sq_nonneg _) h1 ?_ (hK u v)
  simpa only [h2] using hc

end CovarianceLoss.QuantilePosterior
