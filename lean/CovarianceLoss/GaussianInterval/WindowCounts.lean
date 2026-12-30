import CovarianceLoss.GaussianInterval.LindebergRows
import CovarianceLoss.GaussianInterval.WindowPearson













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal Topology

universe u

section Multinomial

variable {k : ℕ}

 
noncomputable def categorical (w : Fin k → ℝ) : Measure (Fin k) := weightedAtoms id w

theorem isProbabilityMeasure_categorical {w : Fin k → ℝ} (h0 : ∀ j, 0 ≤ w j)
    (h1 : ∑ j, w j = 1) : IsProbabilityMeasure (categorical w) :=
  ⟨by rw [categorical, weightedAtoms_univ id h0, h1, ENNReal.ofReal_one]⟩

theorem integral_categorical {w : Fin k → ℝ} (h0 : ∀ j, 0 ≤ w j) (v : Fin k → ℝ) :
    ∫ j, v j ∂(categorical w) = ∑ j, w j * v j := by
  rw [categorical, integral_weightedAtoms id h0 (measurable_of_finite v).stronglyMeasurable]
  rfl

 
def cellForm (p v : Fin k → ℝ) : ℝ := ∑ j, p j * v j ^ 2 - (∑ j, p j * v j) ^ 2

theorem continuous_cellForm (v : Fin k → ℝ) : Continuous fun p : Fin k → ℝ => cellForm p v := by
  unfold cellForm
  fun_prop



noncomputable def multinomialCharFun (n : ℕ) (w v : Fin k → ℝ) : ℂ :=
  ∫ z : Fin n → Fin k, Complex.exp (((√n * ((n : ℝ)⁻¹ * ∑ i, v (z i) - ∑ j, w j * v j) : ℝ) : ℂ) *
    Complex.I) ∂(Measure.pi fun _ : Fin n => categorical w)



theorem tendsto_multinomialCharFun {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {w : ℕ → Fin k → ℝ} {p : Fin k → ℝ} (h0 : ∀ i j, 0 ≤ w i j) (h1 : ∀ i, ∑ j, w i j = 1)
    (hw : Tendsto w atTop (𝓝 p)) (v : Fin k → ℝ) :
    Tendsto (fun i => multinomialCharFun (ns i) (w i) v) atTop
      (𝓝 (Real.exp (-(1 / 2 * cellForm p v)) : ℂ)) := by
  have hP (i : ℕ) : IsProbabilityMeasure (categorical (w i)) :=
    isProbabilityMeasure_categorical (h0 i) (h1 i)
  set s : ℕ → ℝ := fun i => ∑ j, w i j * v j with hs
  set C : ℝ := ∑ j, |v j| with hC
  have hv (j : Fin k) : |v j| ≤ C := Finset.single_le_sum (fun j _ => abs_nonneg (v j))
    (Finset.mem_univ j)
  have hsC (i : ℕ) : |s i| ≤ C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (h0 i j)]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [← h1 i]
    exact Finset.single_le_sum (fun j _ => h0 i j) (Finset.mem_univ j)
  have hform (i : ℕ) : ∫ j, (v j - s i) ^ 2 ∂(categorical (w i)) = cellForm (w i) v := by
    rw [integral_categorical (h0 i) fun j => (v j - s i) ^ 2, cellForm]
    have h2 (j : Fin k) : w i j * (v j - s i) ^ 2 =
        w i j * v j ^ 2 - 2 * s i * (w i j * v j) + s i ^ 2 * w i j := by ring
    simp only [h2]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1 i]
    change _ - 2 * s i * s i + s i ^ 2 * 1 = _ - s i ^ 2
    ring
  have hform0 : 0 ≤ cellForm p v := by
    refine ge_of_tendsto (((continuous_cellForm v).tendsto p).comp hw)
      (Eventually.of_forall fun i => ?_)
    rw [Function.comp_apply, ← hform i]
    exact integral_nonneg fun j => sq_nonneg _
  have hroot : Tendsto (fun i => (√(ns i : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hns))
  have hlim := tendsto_rowSum_of_bounded (ι := fun i => Fin (ns i)) (Ω := fun _ _ => Fin k)
    (Q := fun i _ => categorical (w i)) (Z := fun i _ y => (√(ns i : ℝ))⁻¹ * (v y - s i))
    (v := (cellForm p v).toNNReal) (c := fun i => (√(ns i : ℝ))⁻¹ * (2 * C))
    (fun i _ => measurable_of_finite _)
    (by simpa using hroot.mul_const (2 * C))
    (fun i _ y => by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
      exact (abs_sub _ _).trans (by linarith [hv y, hsC i]))
    (Eventually.of_forall fun i _ => by
      rw [integral_const_mul, integral_categorical (h0 i) fun j => v j - s i]
      have h2 (j : Fin k) : w i j * (v j - s i) = w i j * v j - s i * w i j := by ring
      simp only [h2]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1 i, mul_one]
      change _ * (s i - s i) = 0
      rw [sub_self, mul_zero])
    (by
      rw [Real.coe_toNNReal _ hform0]
      refine (((continuous_cellForm v).tendsto p).comp hw).congr' ?_
      filter_upwards [hns.eventually (eventually_gt_atTop 0)] with i hi
      have hi' : (ns i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hi.ne'
      simp only [mul_pow, integral_const_mul, hform, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Function.comp_apply]
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_assoc, mul_inv_cancel₀ hi', one_mul])
  have hchar := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hlim) 1
  have hg : charFun ((gaussianReal 0 (cellForm p v).toNNReal).toProbabilityMeasure : Measure ℝ) 1 =
      (Real.exp (-(1 / 2 * cellForm p v)) : ℂ) := by
    rw [Measure.coe_toProbabilityMeasure, charFun_gaussianReal, Real.coe_toNNReal _ hform0]
    push_cast
    congr 1
    ring
  rw [hg] at hchar
  refine hchar.congr' ?_
  filter_upwards [hns.eventually (eventually_gt_atTop 0)] with i hi
  have hi0 : 0 < (ns i : ℝ) := Nat.cast_pos.2 hi
  rw [Measure.coe_toProbabilityMeasure, charFun_apply_real, integral_map
    (measurable_of_finite _).aemeasurable (by fun_prop), multinomialCharFun]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h3 : ∑ l, (√(ns i : ℝ))⁻¹ * (v (z l) - s i) =
      √(ns i : ℝ) * ((ns i : ℝ)⁻¹ * ∑ l, v (z l) - ∑ j, w i j * v j) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h4 : √(ns i : ℝ) * √(ns i : ℝ) = ns i := Real.mul_self_sqrt hi0.le
    have h5 : √(ns i : ℝ) ≠ 0 := (Real.sqrt_pos.2 hi0).ne'
    change (√(ns i : ℝ))⁻¹ * (_ - (ns i : ℝ) * s i) = √(ns i : ℝ) * (_ - s i)
    field_simp
    rw [show √(ns i : ℝ) ^ 2 = ns i by rw [sq, h4]]
  simp only [Complex.ofReal_one, one_mul, h3]



theorem exists_multinomialCharFun_near (p v : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ w : Fin k → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 → dist w p < δ →
      ‖multinomialCharFun n w v - (Real.exp (-(1 / 2 * cellForm p v)) : ℂ)‖ < ε := by
  by_contra! h
  choose ns hns w h0 h1 hd hbad using fun i : ℕ => h (1 / ((i : ℝ) + 1)) (by positivity) i
  have hw : Tendsto w atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun i => dist_nonneg) (fun i => (hd i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := tendsto_multinomialCharFun (tendsto_atTop_mono hns tendsto_id) h0 h1 hw v
  rw [tendsto_iff_norm_sub_tendsto_zero] at h2
  obtain ⟨i, hi⟩ := (h2.eventually (gt_mem_nhds hε)).exists
  exact absurd hi (not_lt.2 (hbad i))

end Multinomial

end CovarianceLoss.GaussianInterval
