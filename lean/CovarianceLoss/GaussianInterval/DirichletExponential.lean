import CovarianceLoss.GaussianInterval.DirichletConjugacy
import CovarianceLoss.GaussianInterval.PartitionRoute
import CovarianceLoss.TraceClass.GammaRows













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling CovarianceLoss.TraceClass

open scoped ENNReal Topology

 
theorem one_div_one_sub_le_exp {v : ℝ} (hv : |v| ≤ 1 / 2) :
    1 / (1 - v) ≤ Real.exp (v + v ^ 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have h3 : 0 < 1 - v := by linarith
  rw [div_le_iff₀ h3]
  rcases le_total 0 v with h | h
  · have h4 := Real.quadratic_le_exp_of_nonneg (x := v + v ^ 2) (by positivity)
    have h5 : 1 ≤ (1 + (v + v ^ 2) + (v + v ^ 2) ^ 2 / 2) * (1 - v) := by
      have h6 : (1 + (v + v ^ 2) + (v + v ^ 2) ^ 2 / 2) * (1 - v) =
          1 + v ^ 2 * ((1 - v - v ^ 2 - v ^ 3) / 2) := by ring
      have h7 : v ^ 2 ≤ 1 / 4 := by nlinarith
      have h8 : v ^ 3 ≤ 1 / 8 := by nlinarith [sq_nonneg v]
      rw [h6]
      nlinarith [sq_nonneg v]
    exact h5.trans (mul_le_mul_of_nonneg_right h4 h3.le)
  · have h4 := Real.add_one_le_exp (v + v ^ 2)
    have h5 : 1 ≤ (v + v ^ 2 + 1) * (1 - v) := by
      have h6 : (v + v ^ 2 + 1) * (1 - v) = 1 - v ^ 3 := by ring
      have h7 : v ^ 3 ≤ 0 := by
        have h8 : v ^ 3 = v * v ^ 2 := by ring
        rw [h8]
        exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg v)
      rw [h6]
      linarith
    exact h5.trans (mul_le_mul_of_nonneg_right h4 h3.le)



theorem exp_mul_le_rpow {a v : ℝ} (ha : 0 ≤ a) (hv : v < 1) :
    Real.exp (a * v) ≤ (1 / (1 - v)) ^ a := by
  have h1 : 0 < 1 - v := sub_pos.2 hv
  have h2 : Real.exp v ≤ 1 / (1 - v) := by
    rw [le_div_iff₀ h1]
    have h3 := Real.add_one_le_exp (-v)
    calc Real.exp v * (1 - v) ≤ Real.exp v * Real.exp (-v) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos v).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [mul_comm, Real.exp_mul]
  exact Real.rpow_le_rpow (Real.exp_pos v).le h2 ha

theorem integrable_exp_gammaMeasure0 {a : ℝ} (ha : 0 ≤ a) {v : ℝ} (hv : v < 1) :
    Integrable (fun x => Real.exp (v * x)) (gammaMeasure0 a 1) := by
  rcases ha.eq_or_lt with h | h
  · subst h
    rw [gammaMeasure0, ite_eq_left rfl]
    exact integrable_dirac (by simp)
  · rw [gammaMeasure0, ite_eq_right h.ne']
    exact Iio_subset_integrableExpSet_gammaMeasure h (Set.mem_Iio.2 hv)

 
theorem integral_exp_gammaMeasure0 {a : ℝ} (ha : 0 ≤ a) {v : ℝ} (hv : v < 1) :
    ∫ x, Real.exp (v * x) ∂(gammaMeasure0 a 1) = (1 / (1 - v)) ^ a := by
  rcases ha.eq_or_lt with h | h
  · subst h
    rw [gammaMeasure0, ite_eq_left rfl, integral_dirac, mul_zero, Real.exp_zero, Real.rpow_zero]
  · rw [gammaMeasure0, ite_eq_right h.ne']
    exact mgf_gammaMeasure_one h hv

section Finite

variable {J : Type*} [Fintype J] {α b : J → ℝ}

 
theorem integral_exp_gammaVectorMeasure (hα : ∀ j, 0 ≤ α j) {u : ℝ} (hu : ∀ j, u * b j < 1) :
    Integrable (fun x : J → ℝ => Real.exp (u * ∑ j, x j * b j)) (gammaVectorMeasure α) ∧
      ∫ x, Real.exp (u * ∑ j, x j * b j) ∂(gammaVectorMeasure α) =
        ∏ j, (1 / (1 - u * b j)) ^ α j := by
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  have h1 : (fun x : J → ℝ => Real.exp (u * ∑ j, x j * b j)) =
      fun x => ∏ j, Real.exp (u * b j * x j) := by
    funext x
    rw [← Real.exp_sum, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
  constructor
  · rw [h1, gammaVectorMeasure]
    exact Integrable.fintype_prod (f := fun j (x : ℝ) => Real.exp (u * b j * x))
      fun j => integrable_exp_gammaMeasure0 (hα j) (hu j)
  · rw [h1, gammaVectorMeasure,
      integral_fintype_prod_eq_prod fun j (x : ℝ) => Real.exp (u * b j * x)]
    exact Finset.prod_congr rfl fun j _ => integral_exp_gammaMeasure0 (hα j) (hu j)

 
theorem integral_exp_gammaNormalizedLaw_le (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j)
    (h0 : ∑ j, α j * b j = 0) {u : ℝ} (hu : ∀ j, |u * b j| ≤ 1 / 2) :
    ∫ w, Real.exp (u * (∑ j, α j) * ∑ j, w j * b j) ∂(gammaNormalizedLaw α) ≤
      Real.exp (u ^ 2 * ∑ j, α j * b j ^ 2) := by
  classical
  set s := ∑ j, α j
  have hu1 (j : J) : u * b j < 1 := (abs_le.1 (hu j)).2.trans_lt (by norm_num)
  have hP := isProbabilityMeasure_gammaNormalizedLaw hα
  have hP0 := isProbabilityMeasure_gammaMeasure0 hs.le one_pos
  obtain ⟨hi, hv⟩ := integral_exp_gammaVectorMeasure hα hu1
  let F : ℝ × (J → ℝ) → ℝ := fun p => Real.exp (u * (p.1 * ∑ j, p.2 j * b j))
  have hF : Measurable F := by unfold F; fun_prop
  have hagg : (gammaVectorMeasure α).map gammaJoint =
      (gammaMeasure0 s 1).prod (gammaNormalizedLaw α) := gammaAggregation hα
  have hFe : F ∘ gammaJoint =ᵐ[gammaVectorMeasure α]
      fun x : J → ℝ => Real.exp (u * ∑ j, x j * b j) := by
    filter_upwards [ae_gammaTotal_pos hα hs] with x hx
    have h1 : gammaTotal x * ∑ j, gammaNormalized x j * b j = ∑ j, x j * b j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [gammaNormalized, ← mul_assoc, mul_div_cancel₀ _ hx.ne']
    exact congrArg (fun r => Real.exp (u * r)) h1
  have hFi : Integrable F ((gammaMeasure0 s 1).prod (gammaNormalizedLaw α)) := by
    rw [← hagg, integrable_map_measure hF.aestronglyMeasurable measurable_gammaJoint.aemeasurable]
    exact hi.congr hFe.symm
  have hFv : ∫ p, F p ∂((gammaMeasure0 s 1).prod (gammaNormalizedLaw α)) =
      ∏ j, (1 / (1 - u * b j)) ^ α j := by
    rw [← hagg, integral_map measurable_gammaJoint.aemeasurable hF.aestronglyMeasurable, ← hv]
    exact integral_congr_ae hFe
  have hw : ∀ᵐ w ∂(gammaNormalizedLaw α), |u * ∑ j, w j * b j| ≤ 1 / 2 := by
    filter_upwards [ae_nonneg_gammaNormalizedLaw hα, ae_sum_gammaNormalizedLaw hα hs] with w h1 h2
    calc |u * ∑ j, w j * b j| = |∑ j, w j * (u * b j)| := by
          rw [Finset.mul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
      _ ≤ ∑ j, |w j * (u * b j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, w j * (1 / 2) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (h1 j)]
          exact mul_le_mul_of_nonneg_left (hu j) (h1 j)
      _ = 1 / 2 := by rw [← Finset.sum_mul, h2, one_mul]
  have hinner : ∀ᵐ w ∂(gammaNormalizedLaw α), Real.exp (u * s * ∑ j, w j * b j) ≤
      ∫ T, F (T, w) ∂(gammaMeasure0 s 1) := by
    filter_upwards [hw] with w h1
    have h2 : u * ∑ j, w j * b j < 1 := (abs_le.1 h1).2.trans_lt (by norm_num)
    have h3 : (fun T => F (T, w)) = fun T => Real.exp (u * (∑ j, w j * b j) * T) := by
      funext T
      exact congrArg Real.exp (by ring)
    rw [h3, integral_exp_gammaMeasure0 hs.le h2]
    refine le_trans (le_of_eq (congrArg Real.exp ?_)) (exp_mul_le_rpow hs.le h2)
    ring
  have hIi := hFi.integral_prod_right
  have hm : Measurable fun w : J → ℝ => Real.exp (u * s * ∑ j, w j * b j) := by fun_prop
  have hLi : Integrable (fun w : J → ℝ => Real.exp (u * s * ∑ j, w j * b j))
      (gammaNormalizedLaw α) := by
    refine hIi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hinner] with w h1
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ∫ w, Real.exp (u * s * ∑ j, w j * b j) ∂(gammaNormalizedLaw α) ≤
        ∫ w, ∫ T, F (T, w) ∂(gammaMeasure0 s 1) ∂(gammaNormalizedLaw α) :=
        integral_mono_ae hLi hIi hinner
    _ = ∏ j, (1 / (1 - u * b j)) ^ α j := by rw [← hFv, integral_prod_symm F hFi]
    _ ≤ ∏ j, Real.exp (α j * (u * b j + (u * b j) ^ 2)) := by
        refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
        · exact Real.rpow_nonneg (one_div_nonneg.2 (sub_nonneg.2 (hu1 j).le)) _
        · have h1 : Real.exp (α j * (u * b j + (u * b j) ^ 2)) =
              Real.exp (u * b j + (u * b j) ^ 2) ^ α j := by
            rw [mul_comm (α j), Real.exp_mul]
          rw [h1]
          exact Real.rpow_le_rpow (one_div_nonneg.2 (sub_nonneg.2 (hu1 j).le))
            (one_div_one_sub_le_exp (hu j)) (hα j)
    _ = Real.exp (u ^ 2 * ∑ j, α j * b j ^ 2) := by
        rw [← Real.exp_sum]
        refine congrArg Real.exp ?_
        have h1 (j : J) : α j * (u * b j + (u * b j) ^ 2) =
            u * (α j * b j) + u ^ 2 * (α j * b j ^ 2) := by ring
        simp only [h1]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0, mul_zero, zero_add]

end Finite

section General

variable {E : Type*} [MeasurableSpace E] {s : ℝ} (hs : 0 < s) (q : Measure E)
  [IsProbabilityMeasure q] {g : E → ℝ}
include hs

theorem integrable_exp_mean (hg : Measurable g) {G : ℝ} (hG : ∀ y, |g y| ≤ G) (t : ℝ) :
    Integrable (fun M : ProbabilityMeasure E => Real.exp (t * (√s * ∫ y, g y ∂(M : Measure E))))
      (stickLaw s hs q) := by
  have hm : Measurable fun M : ProbabilityMeasure E =>
      Real.exp (t * (√s * ∫ y, g y ∂(M : Measure E))) :=
    Real.measurable_exp.comp (((measurable_mean hg).const_mul _).const_mul _)
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (|t| * (√s * G)))
    (ae_of_all _ fun M => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_integral_le_of_abs_le hG)
    (Real.sqrt_nonneg s)) (abs_nonneg t)

 
theorem integral_exp_stickLaw_cells_le {N : ℕ} {c : E → Fin N} (hc : Measurable c) (b : Fin N → ℝ)
    (h0 : ∫ y, b (c y) ∂q = 0) {t : ℝ} (ht : ∀ y, |t * b (c y)| ≤ √s / 2) :
    ∫ M : ProbabilityMeasure E, Real.exp (t * (√s * ∫ y, b (c y) ∂(M : Measure E)))
        ∂(stickLaw s hs q) ≤ Real.exp (t ^ 2 * ∫ y, b (c y) ^ 2 ∂q) := by
  classical
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  let d : Fin N → ℝ := fun j => if ∃ y, c y = j then b j else 0
  have hd (y : E) : d (c y) = b (c y) := ite_eq_left ⟨y, rfl⟩
  have hdt (j : Fin N) : |t / √s * d j| ≤ 1 / 2 := by
    by_cases h : ∃ y, c y = j
    · obtain ⟨y, rfl⟩ := h
      rw [hd, div_mul_eq_mul_div, abs_div, abs_of_pos hs', div_le_iff₀ hs']
      linarith [ht y]
    · simp only [d, h, ite_false, mul_zero, abs_zero]
      norm_num
  set α : Fin N → ℝ := fun j => s * q.real (c ⁻¹' {j})
  have hα (j : Fin N) : 0 ≤ α j := mul_nonneg hs.le measureReal_nonneg
  have hαs : ∑ j, α j = s := sum_scaled_weight hc q s
  have hsum (h : Fin N → ℝ) : ∑ j, α j * h j = s * ∫ y, h (c y) ∂q := by
    rw [integral_cells q hc h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_assoc]
  have h1 : ∑ j, α j * d j = 0 := by
    rw [hsum]
    simp only [hd, h0, mul_zero]
  have h2 : ∑ j, α j * d j ^ 2 = s * ∫ y, b (c y) ^ 2 ∂q := by
    rw [hsum fun j => d j ^ 2]
    simp only [hd]
  have h3 := integral_exp_gammaNormalizedLaw_le hα (hαs.symm ▸ hs) h1 hdt
  have hm : Measurable fun w : Fin N → ℝ => Real.exp (t / √s * s * ∑ j, w j * d j) := by fun_prop
  rw [hαs, h2, ← map_cellVector_stickLaw hs q hc, integral_map
    (measurable_cellVector hc).aemeasurable hm.aestronglyMeasurable] at h3
  have h4 (M : ProbabilityMeasure E) : t / √s * s * ∑ j, cellVector c M j * d j =
      t * (√s * ∫ y, b (c y) ∂(M : Measure E)) := by
    have h5 : ∫ y, b (c y) ∂(M : Measure E) = ∑ j, cellVector c M j * d j := by
      simp only [← hd]
      exact integral_cells (M : Measure E) hc d
    rw [h5]
    have h6 : t / √s * s = t * √s := by
      rw [div_mul_eq_mul_div, div_eq_iff hs'.ne', mul_assoc, Real.mul_self_sqrt hs.le]
    rw [h6, mul_assoc]
  simp only [h4] at h3
  refine h3.trans_eq (congrArg Real.exp ?_)
  rw [div_pow, Real.sq_sqrt hs.le]
  field_simp



theorem integral_exp_stickLaw_le (hg : Measurable g) {G : ℝ} (hG : ∀ y, |g y| ≤ G)
    (h0 : ∫ y, g y ∂q = 0) {t : ℝ} (ht : |t| * G < √s / 2) :
    ∫ M : ProbabilityMeasure E, Real.exp (t * (√s * ∫ y, g y ∂(M : Measure E)))
        ∂(stickLaw s hs q) ≤ Real.exp (t ^ 2 * ∫ y, g y ^ 2 ∂q) := by
  have hG0 : 0 ≤ G := by
    obtain ⟨y⟩ := q.nonempty_of_neZero
    exact (abs_nonneg _).trans (hG y)
  set v := ∫ y, g y ^ 2 ∂q
  let F : ℝ → ℝ := fun ε =>
    Real.exp (|t| * (√s * (2 * ε)) + t ^ 2 * (v + 2 * ε * (2 * G + 2 * ε)))
  have hF : Continuous F := by fun_prop
  have hF0 : F 0 = Real.exp (t ^ 2 * v) := by
    simp only [F, mul_zero, zero_mul, add_zero, zero_add]
  rw [← hF0]
  refine ge_of_tendsto ((hF.tendsto 0).mono_left nhdsWithin_le_nhds : Tendsto F (𝓝[>] 0) _) ?_
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |t| * (G + 2 * ε) < √s / 2 := by
    have h2 : Continuous fun ε : ℝ => |t| * (G + 2 * ε) := by fun_prop
    refine ((h2.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ?_)
    simpa using ht
  filter_upwards [h1, self_mem_nhdsWithin] with ε hε1 hε
  have hε : 0 < ε := hε
  obtain ⟨N, c, b, hc, hb0, hgb⟩ := exists_cells_approx q hg hG h0 hε
  have hbm : Measurable fun y => b (c y) := (measurable_of_countable b).comp hc
  have hbG (y : E) : |b (c y)| ≤ G + 2 * ε := by
    have h1 := abs_le.1 (hgb y)
    have h2 := abs_le.1 (hG y)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hint (M : ProbabilityMeasure E) : Integrable g (M : Measure E) :=
    Integrable.of_bound hg.aestronglyMeasurable G (ae_of_all _ hG)
  have hintb (M : ProbabilityMeasure E) : Integrable (fun y => b (c y)) (M : Measure E) :=
    Integrable.of_bound hbm.aestronglyMeasurable _ (ae_of_all _ hbG)
  have h2 := integral_exp_stickLaw_cells_le hs q hc b hb0 (t := t) fun y => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hbG y) (abs_nonneg t)).trans hε1.le
  have hsq {h : E → ℝ} (hh : Measurable h) {A : ℝ} (hA : ∀ y, |h y| ≤ A) :
      Integrable (fun y => h y ^ 2) q :=
    Integrable.of_bound (hh.pow_const 2).aestronglyMeasurable (A ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA y) 2)
  have h3 : ∫ y, b (c y) ^ 2 ∂q ≤ v + 2 * ε * (2 * G + 2 * ε) := by
    have h4 : ∫ y, b (c y) ^ 2 ∂q ≤ ∫ y, (g y ^ 2 + 2 * ε * (2 * G + 2 * ε)) ∂q := by
      refine integral_mono (hsq hbm hbG) ((hsq hg hG).add (integrable_const _)) fun y => ?_
      have h5 : b (c y) ^ 2 - g y ^ 2 = -(g y - b (c y)) * (b (c y) + g y) := by ring
      have h6 : |-(g y - b (c y)) * (b (c y) + g y)| ≤ 2 * ε * (2 * G + 2 * ε) := by
        rw [abs_mul, abs_neg]
        refine mul_le_mul (hgb y) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
        linarith [hbG y, hG y]
      have h7 := (le_abs_self _).trans h6
      change b (c y) ^ 2 ≤ g y ^ 2 + 2 * ε * (2 * G + 2 * ε)
      linarith
    rwa [integral_add (hsq hg hG) (integrable_const _), integral_const, probReal_univ,
      one_smul] at h4
  have h4 (M : ProbabilityMeasure E) : Real.exp (t * (√s * ∫ y, g y ∂(M : Measure E))) ≤
      Real.exp (|t| * (√s * (2 * ε))) * Real.exp (t * (√s * ∫ y, b (c y) ∂(M : Measure E))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 : |∫ y, g y ∂(M : Measure E) - ∫ y, b (c y) ∂(M : Measure E)| ≤ 2 * ε := by
      rw [← integral_sub (hint M) (hintb M)]
      have h6 := norm_integral_le_of_norm_le_const (μ := (M : Measure E))
        (f := fun y => g y - b (c y)) (C := 2 * ε) (ae_of_all _ hgb)
      rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h6
    have h7 : t * (√s * ∫ y, g y ∂(M : Measure E)) - t * (√s * ∫ y, b (c y) ∂(M : Measure E)) ≤
        |t| * (√s * (2 * ε)) := by
      rw [← mul_sub, ← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg s))
        (abs_nonneg t)
    linarith
  calc ∫ M : ProbabilityMeasure E, Real.exp (t * (√s * ∫ y, g y ∂(M : Measure E)))
        ∂(stickLaw s hs q) ≤ ∫ M : ProbabilityMeasure E, Real.exp (|t| * (√s * (2 * ε))) *
          Real.exp (t * (√s * ∫ y, b (c y) ∂(M : Measure E))) ∂(stickLaw s hs q) :=
        integral_mono (integrable_exp_mean hs q hg hG t)
          ((integrable_exp_mean hs q hbm hbG t).const_mul _) h4
    _ = Real.exp (|t| * (√s * (2 * ε))) * ∫ M : ProbabilityMeasure E,
          Real.exp (t * (√s * ∫ y, b (c y) ∂(M : Measure E))) ∂(stickLaw s hs q) :=
        integral_const_mul _ _
    _ ≤ Real.exp (|t| * (√s * (2 * ε))) *
          Real.exp (t ^ 2 * (v + 2 * ε * (2 * G + 2 * ε))) := by
        refine mul_le_mul_of_nonneg_left (h2.trans (Real.exp_le_exp.2 ?_)) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
    _ = F ε := (Real.exp_add _ _).symm

end General

end CovarianceLoss.GaussianInterval
