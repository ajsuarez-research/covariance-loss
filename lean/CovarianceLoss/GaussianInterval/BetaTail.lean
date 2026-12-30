import CovarianceLoss.GaussianInterval.PosteriorLaw
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Binomial
import Mathlib.RingTheory.Polynomial.Bernstein












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Nat

section Tail

open Polynomial

 
theorem derivative_sum_bernstein {n k : ℕ} (hk : k ≤ n) :
    derivative (∑ j ∈ Finset.Ico k (n + 1), bernsteinPolynomial ℝ (n + 1) (j + 1)) =
      ((n : ℝ[X]) + 1) * bernsteinPolynomial ℝ n k := by
  have h1 := Finset.sum_Ico_sub (fun j => bernsteinPolynomial ℝ n j) (Nat.le_succ_of_le hk)
  rw [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n), zero_sub] at h1
  rw [derivative_sum]
  simp only [bernsteinPolynomial.derivative_succ_aux]
  rw [← Finset.mul_sum, ← neg_neg (bernsteinPolynomial ℝ n k), ← h1, ← Finset.sum_neg_distrib]
  simp only [neg_sub]

 
theorem betaPDFReal_natCast {n k : ℕ} (hk : k ≤ n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal (k + 1) ((n - k : ℕ) + 1) x =
      (((n : ℝ[X]) + 1) * bernsteinPolynomial ℝ n k).eval x := by
  have h1 : (k : ℝ) + 1 + (((n - k : ℕ) : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hk]
    push_cast
    ring
  have h2 : (n.choose k : ℝ) * k ! * (n - k)! = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h3 : (k ! : ℝ) ≠ 0 := by positivity
  have h4 : ((n - k)! : ℝ) ≠ 0 := by positivity
  have h5 : (n ! : ℝ) ≠ 0 := by positivity
  rw [betaPDFReal, ite_eq_left (show 0 < x ∧ x < 1 from hx), beta, h1, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, add_sub_cancel_right,
    add_sub_cancel_right, Real.rpow_natCast, Real.rpow_natCast, Nat.factorial_succ,
    bernsteinPolynomial]
  simp only [eval_mul, eval_add, eval_natCast, eval_one, eval_pow, eval_X, eval_sub]
  push_cast
  rw [← h2]
  field_simp

 
theorem betaMeasure_real_Iic {n k : ℕ} (hk : k ≤ n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (betaMeasure (k + 1) ((n - k : ℕ) + 1)).real (Iic x) =
      ∑ j ∈ Finset.Ico k (n + 1),
        ((n + 1).choose (j + 1) : ℝ) * x ^ (j + 1) * (1 - x) ^ (n - j) := by
  set P : ℝ[X] := ∑ j ∈ Finset.Ico k (n + 1), bernsteinPolynomial ℝ (n + 1) (j + 1) with hP
  set D : ℝ[X] := ((n : ℝ[X]) + 1) * bernsteinPolynomial ℝ n k with hD
  have h1 : ∫ t in (0 : ℝ)..x, D.eval t = P.eval x - P.eval 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => P.eval t) (fun t _ => by
      have h := Polynomial.hasDerivAt P t
      rwa [derivative_sum_bernstein hk] at h) (D.continuous.intervalIntegrable _ _)
  have h2 : P.eval 0 = 0 := by
    rw [hP, eval_finsetSum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [bernsteinPolynomial.eval_at_0, ite_eq_right (Nat.succ_ne_zero j)]
  have h3 : P.eval x = ∑ j ∈ Finset.Ico k (n + 1),
      ((n + 1).choose (j + 1) : ℝ) * x ^ (j + 1) * (1 - x) ^ (n - j) := by
    rw [hP, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bernsteinPolynomial]
    simp only [eval_mul, eval_natCast, eval_one, eval_pow, eval_X, eval_sub, Nat.add_sub_add_right]
  have hmem {t : ℝ} (ht : t ∈ Ioc 0 x) : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hx.2⟩
  have h4 : ∀ t ∈ Ioc 0 x, betaPDF (k + 1) ((n - k : ℕ) + 1) t = ENNReal.ofReal (D.eval t) :=
    fun t ht => congrArg ENNReal.ofReal (betaPDFReal_natCast hk (hmem ht))
  have h5 : ∀ t ∈ Ioc 0 x, 0 ≤ D.eval t := fun t ht => by
    rw [hD, ← betaPDFReal_natCast hk (hmem ht)]
    exact (betaPDFReal_pos (hmem ht).1 (hmem ht).2 (by positivity) (by positivity)).le
  have h6 : betaMeasure (k + 1) ((n - k : ℕ) + 1) (Iic x) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..x, D.eval t) := by
    rw [betaMeasure, withDensity_apply _ measurableSet_Iic, ← Iic_union_Ioc_eq_Iic hx.1.le,
      lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl),
      setLIntegral_eq_zero measurableSet_Iic (fun t ht => betaPDF_eq_zero_of_nonpos ht), zero_add,
      setLIntegral_congr_fun measurableSet_Ioc h4, intervalIntegral.integral_of_le hx.1.le,
      ofReal_integral_eq_lintegral_ofReal
        (D.continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc h5)]
  rw [measureReal_def, h6, ENNReal.toReal_ofReal (by
    rw [intervalIntegral.integral_of_le hx.1.le]
    exact setIntegral_nonneg measurableSet_Ioc h5), h1, h2, sub_zero, h3]



theorem betaMeasure_real_Iic_half {n k : ℕ} (hk : k ≤ n) :
    (betaMeasure (k + 1) ((n - k : ℕ) + 1)).real (Iic (1 / 2)) =
      ((∑ j ∈ Finset.Ico (k + 1) (n + 2), (n + 1).choose j : ℕ) : ℝ) / 2 ^ (n + 1) := by
  rw [betaMeasure_real_Iic hk ⟨by norm_num, by norm_num⟩, Nat.cast_sum, Finset.sum_div,
    ← Finset.sum_Ico_add' (fun j => (((n + 1).choose j : ℕ) : ℝ) / 2 ^ (n + 1)) k (n + 1) 1]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hj).2
  have h2 : n + 1 = j + 1 + (n - j) := by omega
  rw [mul_assoc, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, ← h2, one_div, inv_pow,
    div_eq_mul_inv]

end Tail

section Interval

 
theorem mem_equalTailed_iff_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] {α c : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (h0 : ν {c} = 0) (hpos : ∀ b < c, 0 < ν (Ioc b c)) :
    c ∈ equalTailed ν α ↔ α / 2 ≤ ν.real (Iic c) ∧ ν.real (Iic c) ≤ 1 - α / 2 := by
  have hp0 : 0 < 1 - α / 2 := by linarith [hα.2]
  have hp1 : 1 - α / 2 < 1 := by linarith [hα.1]
  have h1 : ν.real (Iio c) = ν.real (Iic c) := by
    refine measureReal_congr (Iio_ae_eq_Iic' h0)
  refine and_congr (lawQuantile_le_iff ν (by linarith [hα.1]) (by linarith [hα.2]))
    ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu1, hu2, hu3⟩ := exists_seq_strictMono_tendsto c
    have h2 := tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => Iic (u n))
      fun i j hij => Iic_subset_Iic.2 (hu1.monotone hij)
    rw [iUnion_Iic_eq_Iio_of_lt_of_tendsto hu2 hu3] at h2
    have h3 : Tendsto (fun n => ν.real (Iic (u n))) atTop (𝓝 (ν.real (Iio c))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h2
    rw [← h1]
    refine le_of_tendsto' h3 fun n => ?_
    by_contra hc
    exact absurd ((lawQuantile_le_iff ν hp0 hp1).2 (not_le.1 hc).le)
      (not_le.2 ((hu2 n).trans_le h))
  · by_contra hc
    have hq : lawQuantile ν (1 - α / 2) < c := not_le.1 hc
    have h2 := (lawQuantile_le_iff ν hp0 hp1).1 (le_refl (lawQuantile ν (1 - α / 2)))
    have h3 : ν.real (Iic c) = ν.real (Iic (lawQuantile ν (1 - α / 2))) +
        ν.real (Ioc (lawQuantile ν (1 - α / 2)) c) := by
      rw [← measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
        Iic_union_Ioc_eq_Iic hq.le]
    have h4 : 0 < ν.real (Ioc (lawQuantile ν (1 - α / 2)) c) :=
      ENNReal.toReal_pos (hpos _ hq).ne' (measure_ne_top _ _)
    linarith

end Interval

section Count

variable {E : Type*} [MeasurableSpace E]

 
def hitCount (A : Set E) [DecidablePred (· ∈ A)] {n : ℕ} (x : Fin n → E) : ℕ :=
  (Finset.univ.filter fun i => x i ∈ A).card

variable {A : Set E} [DecidablePred (· ∈ A)]

theorem measurable_hitCount (hA : MeasurableSet A) (n : ℕ) :
    Measurable (hitCount A : (Fin n → E) → ℕ) := by
  have h : (hitCount A : (Fin n → E) → ℕ) = fun x => ∑ i, if x i ∈ A then 1 else 0 :=
    funext fun x => Finset.card_filter _ _
  rw [h]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurable_pi_apply i hA) measurable_const measurable_const

omit [MeasurableSpace E] in
theorem hitCount_le {n : ℕ} (x : Fin n → E) : hitCount A x ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

 
theorem map_hitCount (P : Measure E) [IsProbabilityMeasure P] (hA : MeasurableSet A) (n : ℕ) :
    (Measure.pi fun _ : Fin n => P).map (hitCount A) =
      binomial n ⟨P.real A, measureReal_nonneg, measureReal_le_one⟩ := by
  have hm := measurable_hitCount hA n
  refine Measure.ext_of_measureReal_singleton fun k => ?_
  rw [map_measureReal_apply hm (measurableSet_singleton k), binomial_real_singleton]
  set B : Finset (Fin n) → Set (Fin n → E) := fun s => Set.pi univ fun i => if i ∈ s then A else Aᶜ
    with hB
  have h1 (s : Finset (Fin n)) (x : Fin n → E) :
      x ∈ B s ↔ (Finset.univ.filter fun i => x i ∈ A) = s := by
    simp only [hB, mem_univ_pi]
    constructor
    · intro h
      ext i
      have h2 := h i
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi] at h2
        simpa [hi] using h2
      · rw [ite_eq_right hi] at h2
        simpa [hi] using h2
    · intro h i
      rw [← h]
      by_cases hi : x i ∈ A
      · simp [hi]
      · simp [hi]
  have h2 : (hitCount A : (Fin n → E) → ℕ) ⁻¹' {k} =
      ⋃ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), B s := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, h1, Finset.mem_powersetCard,
      exists_prop]
    exact ⟨fun h => ⟨_, ⟨Finset.subset_univ _, h⟩, rfl⟩, fun ⟨s, hs, h⟩ => by
      rw [hitCount, h]
      exact hs.2⟩
  have h3 (s : Finset (Fin n)) : MeasurableSet (B s) := MeasurableSet.univ_pi fun i => by
    split_ifs
    exacts [hA, hA.compl]
  have h4 (s : Finset (Fin n)) (hs : s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n))) :
      (Measure.pi fun _ : Fin n => P).real (B s) = P.real A ^ k * (1 - P.real A) ^ (n - k) := by
    have hk : s.card = k := (Finset.mem_powersetCard.1 hs).2
    have h5 (i : Fin n) : (P (if i ∈ s then A else Aᶜ)).toReal =
        if i ∈ s then P.real A else 1 - P.real A := by
      split_ifs
      · rfl
      · exact probReal_compl_eq_one_sub hA
    rw [measureReal_def, hB, Measure.pi_pi, ENNReal.toReal_prod,
      Finset.prod_congr rfl fun i _ => h5 i, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter, hk, Finset.filter_not,
      Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, hk]
  rw [h2, measureReal_biUnion_finset (fun s _ t _ hst => Set.disjoint_left.2 fun x hx hy =>
    hst (((h1 s x).1 hx).symm.trans ((h1 t x).1 hy))) fun s _ => h3 s, Finset.sum_congr rfl h4,
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc]

end Count

end CovarianceLoss.GaussianInterval
