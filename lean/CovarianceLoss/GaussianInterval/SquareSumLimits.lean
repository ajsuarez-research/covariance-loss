import CovarianceLoss.GaussianInterval.FastSubsequences
import Mathlib.MeasureTheory.Integral.MeanInequalities










namespace CovarianceLoss.GaussianInterval

open MeasureTheory Filter Finset
open scoped ENNReal Topology

section Deterministic

 
theorem rpow_tsum_sq_add_le (a b : ℕ → ℝ) :
    (∑' j, ENNReal.ofReal ((a j + b j) ^ 2)) ^ (1 / 2 : ℝ) ≤
      (∑' j, ENNReal.ofReal (a j ^ 2)) ^ (1 / 2 : ℝ) +
        (∑' j, ENNReal.ofReal (b j ^ 2)) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_Lp_add_le (μ := Measure.count) (p := 2)
    (f := fun j => ENNReal.ofReal |a j|) (g := fun j => ENNReal.ofReal |b j|)
    (Measurable.of_discrete.aemeasurable) (Measurable.of_discrete.aemeasurable) one_le_two
  have hsq (x : ℝ) : ENNReal.ofReal |x| ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]
  simp only [lintegral_count, hsq] at h
  refine le_trans (ENNReal.rpow_le_rpow (tsum_le_tsum fun j => ?_) (by norm_num)) h
  rw [← hsq (a j + b j), Pi.add_apply, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (abs_add_le _ _)) zero_le_two

 
theorem tendsto_tsum_sq_add {a b : ℕ → ℕ → ℝ} {v : ℝ≥0∞}
    (ha : Tendsto (fun n => ∑' j, ENNReal.ofReal (a n j ^ 2)) atTop (𝓝 v))
    (hb : Tendsto (fun n => ∑' j, ENNReal.ofReal (b n j ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' j, ENNReal.ofReal ((a n j + b n j) ^ 2)) atTop (𝓝 v) := by
  obtain ⟨N, hN⟩ : ∃ N : (ℕ → ℝ) → ℝ≥0∞,
      N = fun x => (∑' j, ENNReal.ofReal (x j ^ 2)) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hadd (x y : ℕ → ℝ) : N (x + y) ≤ N x + N y := by
    rw [hN]
    exact rpow_tsum_sq_add_le x y
  have hneg (x : ℕ → ℝ) : N (-x) = N x := by
    rw [hN]
    simp only [Pi.neg_apply, neg_sq]
  have h1 : Tendsto (fun n => N (a n)) atTop (𝓝 (v ^ (1 / 2 : ℝ))) := by
    rw [hN]
    exact (ENNReal.continuous_rpow_const.tendsto _).comp ha
  have h2 : Tendsto (fun n => N (b n)) atTop (𝓝 0) := by
    have h3 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp hb
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
    rw [hN]
    exact h3
  have h3 : Tendsto (fun n => N (a n + b n)) atTop (𝓝 (v ^ (1 / 2 : ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => N (a n) - N (b n))
      (h := fun n => N (a n) + N (b n)) ?_ ?_ (fun n => ?_) fun n => hadd _ _
    · simpa using ENNReal.Tendsto.sub h1 h2 (Or.inr ENNReal.zero_ne_top)
    · simpa using h1.add h2
    · refine tsub_le_iff_right.2 ?_
      have h4 := hadd (a n + b n) (-(b n))
      rwa [add_neg_cancel_right, hneg] at h4
  have h4 := ((ENNReal.continuous_rpow_const (y := 2)).tendsto _).comp h3
  have h5 (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [h5] at h4
  refine h4.congr fun n => ?_
  rw [Function.comp_apply, hN]
  exact h5 _

 
theorem tsum_ofReal_sq_le_sq (b : ℕ → ℝ) :
    ∑' j, ENNReal.ofReal (b j ^ 2) ≤ (∑' j, ENNReal.ofReal |b j|) ^ 2 := by
  rw [sq, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun j => ?_
  rw [← sq_abs, sq, ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_right (le_tsum (fun j => ENNReal.ofReal |b j|) j) _

 
theorem tendsto_sum_sq_add {a b : ℕ → ℕ → ℝ} {k : ℕ → ℕ} {u : ℝ}
    (ha : Tendsto (fun n => ∑ j ∈ range (k n), a n j ^ 2) atTop (𝓝 u))
    (hb : Tendsto (fun n => ∑ j ∈ range (k n), |b n j|) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j ∈ range (k n), (a n j + b n j) ^ 2) atTop (𝓝 u) := by
  have h1 : Tendsto (fun n => (2 * √(∑ j ∈ range (k n), a n j ^ 2) + ∑ j ∈ range (k n), |b n j|) *
      ∑ j ∈ range (k n), |b n j|) atTop (𝓝 0) := by
    have h2 := ((((Real.continuous_sqrt.tendsto _).comp ha).const_mul 2).add hb).mul hb
    rwa [mul_zero] at h2
  have h2 : Tendsto (fun n => ∑ j ∈ range (k n), (a n j + b n j) ^ 2 -
      ∑ j ∈ range (k n), a n j ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) h1
    rw [← sum_sub_distrib, Real.norm_eq_abs, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have h3 : |a n j| ≤ √(∑ j ∈ range (k n), a n j ^ 2) :=
      Real.abs_le_sqrt (single_le_sum (f := fun j => a n j ^ 2) (fun j _ => sq_nonneg _) hj)
    have h4 : |b n j| ≤ ∑ j ∈ range (k n), |b n j| :=
      single_le_sum (f := fun j => |b n j|) (fun j _ => abs_nonneg _) hj
    have h5 : (a n j + b n j) ^ 2 - a n j ^ 2 = (2 * a n j + b n j) * b n j := by ring
    rw [h5, abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ h4)) (abs_nonneg _)
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left h3 zero_le_two
  have h3 := h2.add ha
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

end Deterministic

section Measure

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}



theorem tendstoInMeasure_ofReal_of_subseq [IsFiniteMeasure μ] {S : ℕ → Ω → ℝ≥0∞} {U : Ω → ℝ}
    (hS : ∀ n, Measurable (S n)) (hU : Measurable U) (h : ∀ ns : ℕ → ℕ, StrictMono ns →
      ∃ ks : ℕ → ℕ, StrictMono ks ∧ ∀ᵐ ω ∂μ, Tendsto (fun i => S (ns (ks i)) ω) atTop
        (𝓝 (ENNReal.ofReal (U ω)))) :
    TendstoInMeasure μ S atTop fun ω => ENNReal.ofReal (U ω) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ → Ω → ℝ, e = fun n ω => (min (max (S n ω - ENNReal.ofReal (U ω))
      (ENNReal.ofReal (U ω) - S n ω)) 1).toReal := ⟨_, rfl⟩
  have hem (n : ℕ) : Measurable (e n) := by
    rw [he]
    exact ((((hS n).sub hU.ennreal_ofReal).max (hU.ennreal_ofReal.sub (hS n))).min
      measurable_const).ennreal_toReal
  have h1 : TendstoInMeasure μ e atTop fun _ => 0 := by
    refine (exists_seq_tendstoInMeasure_atTop_iff fun n => (hem n).aestronglyMeasurable).2
      fun ns hns => ?_
    obtain ⟨ks, hks, h2⟩ := h ns hns
    refine ⟨ks, hks, ?_⟩
    filter_upwards [h2] with ω hω
    have h3 := ENNReal.Tendsto.sub hω (tendsto_const_nhds (x := ENNReal.ofReal (U ω)))
      (Or.inr ENNReal.ofReal_ne_top)
    have h4 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ENNReal.ofReal (U ω))) hω
      (Or.inl ENNReal.ofReal_ne_top)
    have h5 := (h3.max h4).min (tendsto_const_nhds (x := (1 : ℝ≥0∞)))
    rw [tsub_self, max_self, min_eq_left (zero_le)] at h5
    rw [he]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h5
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h1 (min ε 1) (lt_min hε one_pos)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  have h2 : ε ≤ max (S n ω - ENNReal.ofReal (U ω)) (ENNReal.ofReal (U ω) - S n ω) := by
    rw [← ENNReal.edist_eq_max]
    exact hω
  have h3 : ENNReal.ofReal (e n ω) = min (max (S n ω - ENNReal.ofReal (U ω))
      (ENNReal.ofReal (U ω) - S n ω)) 1 := by
    rw [he]
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  have h4 : min ε 1 ≤ edist (e n ω) 0 := by
    rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (by rw [he]; exact ENNReal.toReal_nonneg),
      h3]
    exact min_le_min h2 le_rfl
  exact h4

 
theorem tendstoInMeasure_zero_of_lintegral {R : ℕ → Ω → ℝ}
    (hR : ∀ n, AEStronglyMeasurable (R n) μ)
    (h : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal |R n ω| ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ R atTop fun _ => 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero (h.congr fun n => ?_)
  have h1 : (R n - fun _ => 0) = R n := by
    funext ω
    exact sub_zero _
  rw [h1, eLpNorm_one_eq_lintegral_eNorm (hR n)]
  exact lintegral_congr fun ω => (Real.eNorm_eq_ofReal_abs _).symm

 
theorem tendstoInMeasure_tsum_sq_add [IsFiniteMeasure μ] {a b : ℕ → ℕ → Ω → ℝ} {V : Ω → ℝ}
    (ha : ∀ n j, Measurable (a n j)) (hb : ∀ n j, Measurable (b n j)) (hV : Measurable V)
    (h : TendstoInMeasure μ (fun n ω => ∑' j, ENNReal.ofReal (a n j ω ^ 2)) atTop
      fun ω => ENNReal.ofReal (V ω))
    (h0 : Tendsto (fun n => ∫⁻ ω, ∑' j, ENNReal.ofReal |b n j ω| ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ω => ∑' j, ENNReal.ofReal ((a n j ω + b n j ω) ^ 2)) atTop
      fun ω => ENNReal.ofReal (V ω) := by
  refine tendstoInMeasure_ofReal_of_subseq (fun n => Measurable.tsum fun j =>
    (((ha n j).add (hb n j)).pow_const 2).ennreal_ofReal) hV fun ns hns => ?_
  obtain ⟨ks, hks, h1⟩ := exists_seq_tendsto_ae_edist (h.comp hns.tendsto_atTop)
  obtain ⟨ms, hms, h2⟩ := exists_fast_subseq
    (h0.comp (hns.tendsto_atTop.comp hks.tendsto_atTop))
  refine ⟨fun i => ks (ms i), hks.comp hms, ?_⟩
  have h3 := ae_tendsto_zero_of_tsum (μ := μ)
    (S := fun i ω => ∑' j, ENNReal.ofReal |b (ns (ks (ms i))) j ω|)
    (fun i => (Measurable.tsum fun j => (hb _ j).norm.ennreal_ofReal).aemeasurable) h2
  filter_upwards [h1, h3] with ω h1 h3
  refine tendsto_tsum_sq_add (h1.comp hms.tendsto_atTop) ?_
  have h4 := ((ENNReal.continuous_pow 2).tendsto 0).comp h3
  rw [zero_pow two_ne_zero] at h4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
    fun i => tsum_ofReal_sq_le_sq _

 
theorem tendstoInMeasure_sum_sq_add [IsFiniteMeasure μ] {a b : ℕ → ℕ → Ω → ℝ} {k : ℕ → ℕ}
    {U : Ω → ℝ} (ha : ∀ n j, Measurable (a n j)) (hb : ∀ n j, Measurable (b n j))
    (h : TendstoInMeasure μ (fun n ω => ∑ j ∈ range (k n), a n j ω ^ 2) atTop U)
    (h0 : TendstoInMeasure μ (fun n ω => ∑ j ∈ range (k n), |b n j ω|) atTop fun _ => 0) :
    TendstoInMeasure μ (fun n ω => ∑ j ∈ range (k n), (a n j ω + b n j ω) ^ 2) atTop U := by
  refine (exists_seq_tendstoInMeasure_atTop_iff fun n => (Finset.measurable_fun_sum _ fun j _ =>
    ((ha n j).add (hb n j)).pow_const 2).aestronglyMeasurable).2 fun ns hns => ?_
  obtain ⟨ks, hks, h1⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ms, hms, h2⟩ :=
    (h0.comp (hns.tendsto_atTop.comp hks.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨fun i => ks (ms i), hks.comp hms, ?_⟩
  filter_upwards [h1, h2] with ω h1 h2
  exact tendsto_sum_sq_add (k := fun i => k (ns (ks (ms i)))) (h1.comp hms.tendsto_atTop) h2

end Measure

end CovarianceLoss.GaussianInterval
