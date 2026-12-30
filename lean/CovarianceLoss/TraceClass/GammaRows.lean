import CovarianceLoss.GaussianInterval.DirichletCLT
import CovarianceLoss.GaussianInterval.StickPartition
























namespace CovarianceLoss.TraceClass

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.Dirichlet
open scoped ENNReal NNReal Topology

section Exponential

 
theorem norm_neg_log_one_sub_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - w) - w - w ^ 2 / 2‖ ≤ ‖w‖ ^ 3 := by
  have h1 := Complex.norm_log_sub_logTaylor_le 2 (z := -w) (by rw [norm_neg]; linarith)
  have h2 : Complex.logTaylor (2 + 1) (-w) = -w - w ^ 2 / 2 := by
    simp only [Complex.logTaylor_succ, Complex.logTaylor_zero, Pi.add_apply]
    push_cast
    ring
  rw [h2, norm_neg, ← sub_eq_add_neg] at h1
  have h3 : -Complex.log (1 - w) - w - w ^ 2 / 2 =
      -(Complex.log (1 - w) - (-w - w ^ 2 / 2)) := by ring
  rw [h3, norm_neg]
  refine h1.trans ?_
  have h5 : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have h6 : 0 ≤ ‖w‖ ^ 3 := by positivity
  calc ‖w‖ ^ (2 + 1) * (1 - ‖w‖)⁻¹ / ((2 : ℕ) + 1) ≤ ‖w‖ ^ 3 * 2 / ((2 : ℕ) + 1) := by gcongr
    _ ≤ ‖w‖ ^ 3 := by
        push_cast
        linarith

 
theorem norm_exp_sub_exp_le {z w : ℂ} (hz : z.re ≤ 0) (hw : w.re ≤ 0) :
    ‖Complex.exp z - Complex.exp w‖ ≤ ‖z - w‖ := by
  have h := (convex_halfSpace_re_le 0).norm_image_sub_le_of_norm_deriv_le (f := Complex.exp)
    (C := 1) (fun x _ => Complex.differentiableAt_exp) (fun x hx => ?_) hw hz
  · rwa [one_mul] at h
  · rw [Complex.deriv_exp, Complex.norm_exp]
    exact Real.exp_le_one_iff.2 hx

 
theorem norm_charFun_map_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∫⁻ ω, ENNReal.ofReal |X ω - Y ω| ∂μ ≤ ENNReal.ofReal δ) (t : ℝ) :
    ‖charFun (μ.map X) t - charFun (μ.map Y) t‖ ≤ |t| * δ := by
  have hm {Z : Ω → ℝ} (hZ : Measurable Z) :
      Measurable fun ω => Complex.exp (t * Z ω * Complex.I) := by fun_prop
  have hb (x : ℝ) : ‖Complex.exp (t * x * Complex.I)‖ ≤ 1 := by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hi {Z : Ω → ℝ} (hZ : Measurable Z) :
      Integrable (fun ω => Complex.exp (t * Z ω * Complex.I)) μ :=
    Integrable.of_bound (hm hZ).aestronglyMeasurable 1 (ae_of_all _ fun ω => hb _)
  rw [charFun_apply_real, charFun_apply_real, integral_map hX.aemeasurable (by fun_prop),
    integral_map hY.aemeasurable (by fun_prop), ← integral_sub (hi hX) (hi hY)]
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  have h1 (ω : Ω) : ENNReal.ofReal ‖Complex.exp (t * X ω * Complex.I) -
      Complex.exp (t * Y ω * Complex.I)‖ ≤ ENNReal.ofReal |t| * ENNReal.ofReal |X ω - Y ω| := by
    rw [← ENNReal.ofReal_mul (abs_nonneg t), ← abs_mul, mul_sub]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := norm_cexp_sub_cexp_le (t * X ω) (t * Y ω)
    push_cast at h2
    exact h2
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul (abs_nonneg t)]
  gcongr

end Exponential

section Cells

variable {E : Type*} [MeasurableSpace E] {J : Type*} [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J]

 
theorem integral_cells {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (q : Measure E) [IsProbabilityMeasure q] {c : E → J} (hc : Measurable c) (b : J → F) :
    ∫ y, b (c y) ∂q = ∑ j, q.real (c ⁻¹' {j}) • b j := by
  have h1 : StronglyMeasurable b := .of_discrete
  rw [← integral_map (f := b) hc.aemeasurable h1.aestronglyMeasurable,
    integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_measureReal_apply hc (measurableSet_singleton j)]

 
noncomputable def cellShape (s : ℝ) (q : Measure E) (c : E → J) (j : J) : ℝ :=
  s * q.real (c ⁻¹' {j})

 
noncomputable def gammaRow (s : ℝ) (b y : J → ℝ) : ℝ := (√s)⁻¹ * ∑ j, b j * y j

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem measurable_gammaRow (s : ℝ) (b : J → ℝ) : Measurable (gammaRow s b) := by
  unfold gammaRow
  fun_prop

variable {s : ℝ} (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q] {c : E → J}
  (hc : Measurable c)

include hs

omit [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [IsProbabilityMeasure q] in
theorem cellShape_nonneg (j : J) : 0 ≤ cellShape s q c j := mul_nonneg hs.le measureReal_nonneg

include hc



theorem charFun_gammaRow (b : J → ℝ) (t : ℝ) :
    charFun ((gammaVectorMeasure (cellShape s q c)).map (gammaRow s b)) t =
      Complex.exp (-(s * ∫ y, Complex.log (1 - (t * ((√s)⁻¹ * b (c y)) : ℝ) * Complex.I) ∂q)) := by
  have hα := cellShape_nonneg hs q (c := c)
  have (j : J) := isProbabilityMeasure_gammaMeasure0 (hα j) one_pos
  have h1 := charFun_rowSum (Q := fun j => gammaMeasure0 (cellShape s q c j) 1)
    (Z := fun j x => (√s)⁻¹ * b j * x) (fun j => by fun_prop) t
  have h2 : gammaRow s b = fun y : J → ℝ => ∑ j, (√s)⁻¹ * b j * y j := by
    funext y
    rw [gammaRow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  rw [h2, gammaVectorMeasure]
  refine h1.trans ?_
  have h3 := integral_cells q hc
    fun j => Complex.log (1 - (t * ((√s)⁻¹ * b j) : ℝ) * Complex.I)
  rw [h3, Finset.mul_sum, ← Finset.sum_neg_distrib, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h4 (x : ℝ) : Complex.exp (((t * ((√s)⁻¹ * b j * x) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t * ((√s)⁻¹ * b j) : ℝ) : ℂ) * x * Complex.I) := by
    congr 1
    push_cast
    ring
  simp only [h4]
  rw [← charFun_apply_real, charFun_gammaMeasure0 (hα j), Complex.real_smul, cellShape]
  congr 1
  push_cast
  ring




theorem norm_charFun_ratio_sub_le {b : J → ℝ} (h0 : ∫ y, b (c y) ∂q = 0) (t : ℝ) :
    ‖charFun ((stickLaw s hs q).map fun p : ProbabilityMeasure E =>
        √s * ∫ y, b (c y) ∂(p : Measure E)) t -
      charFun ((gammaVectorMeasure (cellShape s q c)).map (gammaRow s b)) t‖ ≤
        |t| * √((∫ y, b (c y) ^ 2 ∂q) / s) := by
  have hα := cellShape_nonneg hs q (c := c)
  have hsum : ∑ j, cellShape s q c j = s := sum_scaled_weight hc q s
  have := isProbabilityMeasure_gammaVectorMeasure hα
  have h1 : (stickLaw s hs q).map (fun p : ProbabilityMeasure E =>
      √s * ∫ y, b (c y) ∂(p : Measure E)) = dirichletSumLaw (√s) b (cellShape s q c) := by
    have h2 : (fun p : ProbabilityMeasure E => √s * ∫ y, b (c y) ∂(p : Measure E)) =
        (fun w : J → ℝ => √s * ∑ j, b j * w j) ∘ cellVector c := by
      funext p
      rw [Function.comp_apply, integral_cells (p : Measure E) hc b]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => mul_comm _ _)
    rw [h2, ← Measure.map_map (by fun_prop) (measurable_cellVector hc),
      map_cellVector_stickLaw hs q hc]
    rfl
  have h3 : ∑ j, b j * cellShape s q c j = 0 := by
    have h4 : ∑ j, b j * cellShape s q c j = s * ∫ y, b (c y) ∂q := by
      rw [integral_cells q hc b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cellShape, smul_eq_mul]
      ring
    rw [h4, h0, mul_zero]
  have h5 : ∑ j, b j ^ 2 * cellShape s q c j = s * ∫ y, b (c y) ^ 2 ∂q := by
    rw [integral_cells q hc fun j => b j ^ 2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cellShape, smul_eq_mul]
    ring
  have hw : 0 ≤ ∫ y, b (c y) ^ 2 ∂q := integral_nonneg fun y => sq_nonneg _
  have h6 : gammaSum (fun j => √s / (∑ j, cellShape s q c j) * b j) (cellShape s q c) =
      gammaRow s b := by
    funext y
    have h7 : √s / s = (√s)⁻¹ := Real.sqrt_div_self
    simp only [gammaSum, gammaRow, hsum, h7, mul_sub, Finset.sum_sub_distrib, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, h3, mul_zero, sub_zero]
  have hmX : Measurable fun y : J → ℝ => √s * ∑ j, b j * gammaNormalized y j := by
    have h7 : Measurable fun w : J → ℝ => √s * ∑ j, b j * w j := by fun_prop
    exact h7.comp measurable_gammaNormalized
  rw [h1, dirichletSumLaw_eq]
  refine norm_charFun_map_sub_le hmX (measurable_gammaRow s b) (Real.sqrt_nonneg _) ?_ t
  have h8 := lintegral_abs_ratio_sub_le hα (by rwa [hsum]) h3 (√s)
  rw [h6, hsum, h5, Real.sq_sqrt hs.le] at h8
  refine h8.trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.sqrt_eq_rpow]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  rw [div_eq_mul_inv (∫ y, b (c y) ^ 2 ∂q)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hs.le hw]

end Cells

section Expansion

variable {E : Type*} [MeasurableSpace E] {s : ℝ} (hs : 0 < s) (q : Measure E)
  [IsProbabilityMeasure q] {h : E → ℝ}

include hs



theorem norm_integral_log_sub_le (hh : Measurable h) {b : ℝ} (hb : ∀ y, |h y| ≤ b)
    (h0 : ∫ y, h y ∂q = 0) {t : ℝ} (ht : |t| * b ≤ √s / 2) :
    ‖-(s * ∫ y, Complex.log (1 - (t * ((√s)⁻¹ * h y) : ℝ) * Complex.I) ∂q) -
        ((-(t ^ 2 / 2 * ∫ y, h y ^ 2 ∂q) : ℝ) : ℂ)‖ ≤ |t| ^ 3 * b * (∫ y, h y ^ 2 ∂q) / √s := by
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  let u : E → ℝ := fun y => t * ((√s)⁻¹ * h y)
  let r : E → ℂ := fun y => -Complex.log (1 - u y * Complex.I) - u y * Complex.I -
    (u y * Complex.I) ^ 2 / 2
  have hum : Measurable u := by fun_prop
  have hnorm (y : E) : ‖(u y : ℂ) * Complex.I‖ = |u y| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hue (y : E) : |u y| = |t| * |h y| / √s := by
    simp only [u, abs_mul, abs_inv, abs_of_pos hs']
    ring
  have hu (y : E) : |u y| ≤ 1 / 2 := by
    rw [hue, div_le_iff₀ hs']
    have := mul_le_mul_of_nonneg_left (hb y) (abs_nonneg t)
    linarith
  have hr1 (y : E) : ‖r y‖ ≤ |u y| ^ 3 := by
    have h1 := norm_neg_log_one_sub_sub_le (w := u y * Complex.I) (by rw [hnorm]; exact hu y)
    rwa [hnorm] at h1
  have hr2 (y : E) : ‖r y‖ ≤ |t| ^ 3 * b / (s * √s) * h y ^ 2 := by
    refine (hr1 y).trans ?_
    have h1 : |h y| ^ 3 ≤ b * h y ^ 2 := by
      rw [pow_succ, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb y) (sq_nonneg _)
    have h2 : (√s) ^ 3 = s * √s := by rw [pow_succ, Real.sq_sqrt hs.le]
    rw [hue, div_pow, mul_pow, h2, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hrm : Measurable r := by fun_prop
  have hri : Integrable r q := Integrable.of_bound hrm.aestronglyMeasurable (1 / 8)
    (ae_of_all _ fun y => (hr1 y).trans (by
      have := pow_le_pow_left₀ (abs_nonneg _) (hu y) 3
      linarith))
  have hhi : Integrable h q := Integrable.of_bound hh.aestronglyMeasurable b (ae_of_all _ hb)
  have hh2 : Integrable (fun y => h y ^ 2) q :=
    Integrable.of_bound (hh.pow_const 2).aestronglyMeasurable (b ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2)
  have hui : Integrable (fun y => (u y : ℂ) * Complex.I) q :=
    ((hhi.const_mul _).const_mul t).ofReal.mul_const _
  have hu2 : Integrable (fun y => ((u y ^ 2 / 2 : ℝ) : ℂ)) q := by
    have h1 : (fun y => ((u y ^ 2 / 2 : ℝ) : ℂ)) =
        fun y => ((t ^ 2 * (√s)⁻¹ ^ 2 / 2 * h y ^ 2 : ℝ) : ℂ) := by
      funext y
      congr 1
      change (t * ((√s)⁻¹ * h y)) ^ 2 / 2 = _
      ring
    rw [h1]
    exact (hh2.const_mul _).ofReal
  have h1 (y : E) : Complex.log (1 - (t * ((√s)⁻¹ * h y) : ℝ) * Complex.I) =
      ((u y ^ 2 / 2 : ℝ) : ℂ) - u y * Complex.I - r y := by
    simp only [r, u]
    have h2 := Complex.I_sq
    push_cast
    linear_combination (-(((t : ℂ) * ((√s : ℂ)⁻¹ * h y)) ^ 2) / 2) * h2
  have h3 : ∫ y, (u y : ℂ) * Complex.I ∂q = 0 := by
    rw [integral_mul_const, integral_complex_ofReal]
    have h4 : ∫ y, u y ∂q = 0 := by
      simp only [u]
      rw [integral_const_mul, integral_const_mul, h0, mul_zero, mul_zero]
    rw [h4, Complex.ofReal_zero, zero_mul]
  have h5 : ∫ y, ((u y ^ 2 / 2 : ℝ) : ℂ) ∂q = ((t ^ 2 / (2 * s) * ∫ y, h y ^ 2 ∂q : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, ← integral_const_mul]
    refine congrArg _ (integral_congr_ae (ae_of_all _ fun y => ?_))
    simp only [u]
    have h6 : (√s)⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs.le]
    rw [mul_pow, mul_pow, h6]
    field_simp
  have h7 : -(s * ∫ y, Complex.log (1 - (t * ((√s)⁻¹ * h y) : ℝ) * Complex.I) ∂q) -
      ((-(t ^ 2 / 2 * ∫ y, h y ^ 2 ∂q) : ℝ) : ℂ) = s * ∫ y, r y ∂q := by
    have h9 : Integrable (fun y => ((u y ^ 2 / 2 : ℝ) : ℂ) - u y * Complex.I) q := hu2.sub hui
    simp only [h1]
    rw [integral_sub h9 hri, integral_sub hu2 hui, h3, h5]
    have h8 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast
    field_simp
    ring
  rw [h7, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have h9 : ‖∫ y, r y ∂q‖ ≤ |t| ^ 3 * b / (s * √s) * ∫ y, h y ^ 2 ∂q := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hh2.const_mul _) (ae_of_all _ hr2)
  refine (mul_le_mul_of_nonneg_left h9 hs.le).trans (le_of_eq ?_)
  field_simp

end Expansion

section Approximation

variable {E : Type*} [MeasurableSpace E] (q : Measure E) [IsProbabilityMeasure q] {g : E → ℝ}




theorem exists_cells_approx (hg : Measurable g) {G : ℝ} (hG : ∀ y, |g y| ≤ G)
    (h0 : ∫ y, g y ∂q = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : E → Fin (N + 1)) (b : Fin (N + 1) → ℝ), Measurable c ∧
      ∫ y, b (c y) ∂q = 0 ∧ ∀ y, |g y - b (c y)| ≤ 2 * ε := by
  let k : E → ℕ := fun y => ⌊(g y + G) / ε⌋₊
  let N : ℕ := ⌊2 * G / ε⌋₊
  have hk : Measurable k := Nat.measurable_floor.comp ((hg.add_const G).div_const ε)
  have hkN (y : E) : k y ≤ N := Nat.floor_le_floor
    (div_le_div_of_nonneg_right (by linarith [le_abs_self (g y), hG y]) hε.le)
  let c : E → Fin (N + 1) := fun y => ⟨k y, Nat.lt_succ_of_le (hkN y)⟩
  have hc : Measurable c := measurable_to_countable' fun j => by
    have h1 : c ⁻¹' {j} = k ⁻¹' {(j : ℕ)} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, Fin.ext_iff, c]
    rw [h1]
    exact hk (measurableSet_singleton _)
  let b₀ : Fin (N + 1) → ℝ := fun j => ε * (j : ℕ) - G
  have h1 (y : E) : |g y - b₀ (c y)| ≤ ε := by
    have h2 : 0 ≤ (g y + G) / ε := div_nonneg (by linarith [neg_abs_le (g y), hG y]) hε.le
    have h3 := Nat.floor_le h2
    have h4 := Nat.lt_floor_add_one ((g y + G) / ε)
    rw [le_div_iff₀ hε] at h3
    rw [div_lt_iff₀ hε] at h4
    change |g y - (ε * (⌊(g y + G) / ε⌋₊ : ℕ) - G)| ≤ ε
    rw [abs_le]
    constructor <;> nlinarith
  have hb₀ : Measurable fun y => b₀ (c y) := (measurable_of_countable b₀).comp hc
  have hgi : Integrable g q := Integrable.of_bound hg.aestronglyMeasurable G (ae_of_all _ hG)
  have hbi : Integrable (fun y => b₀ (c y)) q := by
    refine Integrable.of_bound hb₀.aestronglyMeasurable (G + ε) (ae_of_all _ fun y => ?_)
    have h2 := abs_le.1 (h1 y)
    have h3 := abs_le.1 (hG y)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hm : |∫ y, b₀ (c y) ∂q| ≤ ε := by
    have h2 : ∫ y, b₀ (c y) ∂q = -∫ y, (g y - b₀ (c y)) ∂q := by
      rw [integral_sub hgi hbi, h0]
      ring
    rw [h2, abs_neg]
    have h3 := norm_integral_le_of_norm_le_const (μ := q) (f := fun y => g y - b₀ (c y)) (C := ε)
      (ae_of_all _ h1)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h3
  refine ⟨N, c, fun j => b₀ j - ∫ y, b₀ (c y) ∂q, hc, ?_, fun y => ?_⟩
  · rw [integral_sub hbi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  · have h2 := abs_le.1 (h1 y)
    have h3 := abs_le.1 hm
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

variable {s : ℝ} (hs : 0 < s)

 
theorem integral_mean_stickLaw {f : E → ℝ} (hi : Integrable f q) :
    ∫ p : ProbabilityMeasure E, ∫ y, f y ∂(p : Measure E) ∂(stickLaw s hs q) = ∫ y, f y ∂q := by
  have he : evaluation E ∘ₘ stickLaw s hs q = q := HilbertCoupling.mixture_of_rectangles hs
    (HilbertCoupling.rectangles_of_beta hs (stickLaw_beta hs q))
  have h1 := HilbertCoupling.setIntegral_feature_mean (μ := stickLaw s hs q) (M := evaluation E)
    (Φ := f) (by rwa [he]) Set.univ
  rwa [Measure.restrict_univ, he] at h1

 
theorem variance_mean_stickLaw {f : E → ℝ} (hf : Measurable f) (hi : MemLp f 2 q) :
    Var[fun p : ProbabilityMeasure E => ∫ y, f y ∂(p : Measure E); stickLaw s hs q] =
      Var[f; q] / (s + 1) := by
  have h1 := HilbertCoupling.variance_of_beta hs (stickLaw_beta hs q) hf.stronglyMeasurable hi
  have hm : Measurable fun p : ProbabilityMeasure E => ∫ y, f y ∂(p : Measure E) :=
    (hf.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable
  rw [variance_eq_integral hm.aemeasurable, integral_mean_stickLaw q hs (hi.integrable one_le_two),
    variance_eq_integral hf.aemeasurable]
  rw [HilbertCoupling.featureVariance_eq hi] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1
  exact h1



theorem integral_sq_stickLaw {f : E → ℝ} (hf : Measurable f) (hi : MemLp f 2 q)
    (h0 : ∫ y, f y ∂q = 0) :
    ∫ p : ProbabilityMeasure E, (√s * ∫ y, f y ∂(p : Measure E)) ^ 2 ∂(stickLaw s hs q) =
      s / (s + 1) * ∫ y, f y ^ 2 ∂q := by
  have h1 := HilbertCoupling.variance_of_beta hs (stickLaw_beta hs q)
    hf.stronglyMeasurable hi
  simp only [HilbertCoupling.featureVariance, h0, sub_zero, norm_zero, Real.norm_eq_abs, sq_abs,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
  simp only [mul_pow, Real.sq_sqrt hs.le]
  rw [integral_const_mul]
  refine (congrArg (s * ·) h1).trans ?_
  ring

end Approximation

section Scalar

variable {E : Type*} [MeasurableSpace E] {s : ℝ} (hs : 0 < s) (q : Measure E)
  [IsProbabilityMeasure q] {f g : E → ℝ}

theorem measurable_mean (hf : Measurable f) :
    Measurable fun p : ProbabilityMeasure E => ∫ y, f y ∂(p : Measure E) :=
  (hf.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable

include hs



theorem lintegral_abs_stickLaw_le (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (h0 : ∫ y, f y ∂q = 0) :
    ∫⁻ p : ProbabilityMeasure E, ENNReal.ofReal |√s * ∫ y, f y ∂(p : Measure E)|
      ∂(stickLaw s hs q) ≤ ENNReal.ofReal B := by
  have hB0 : 0 ≤ B := by
    obtain ⟨y⟩ := q.nonempty_of_neZero
    exact (abs_nonneg _).trans (hB y)
  have hi : MemLp f 2 q := MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hm : Measurable fun p : ProbabilityMeasure E => √s * ∫ y, f y ∂(p : Measure E) :=
    (measurable_mean hf).const_mul _
  have hb (p : ProbabilityMeasure E) : |∫ y, f y ∂(p : Measure E)| ≤ B := by
    have h1 := norm_integral_le_of_norm_le_const (μ := (p : Measure E)) (f := f) (C := B)
      (ae_of_all _ hB)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  have h1 : Integrable (fun p : ProbabilityMeasure E =>
      (√s * ∫ y, f y ∂(p : Measure E)) ^ 2) (stickLaw s hs q) := by
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable ((√s * B) ^ 2)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hb p) (Real.sqrt_nonneg _)) 2
  have h2 : ∫⁻ p : ProbabilityMeasure E, ENNReal.ofReal ((√s * ∫ y, f y ∂(p : Measure E)) ^ 2)
      ∂(stickLaw s hs q) ≤ ENNReal.ofReal (B ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun p => sq_nonneg _),
      integral_sq_stickLaw q hs hf hi h0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : ∫ y, f y ^ 2 ∂q ≤ B ^ 2 := by
      have h4 := integral_mono_of_nonneg (μ := q) (f := fun y => f y ^ 2) (g := fun _ => B ^ 2)
        (ae_of_all _ fun y => sq_nonneg _) (integrable_const _) (ae_of_all _ fun y => by
          beta_reduce
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2)
      rwa [integral_const, probReal_univ, one_smul] at h4
    have h5 : s / (s + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h6 : 0 ≤ ∫ y, f y ^ 2 ∂q := integral_nonneg fun y => sq_nonneg _
    nlinarith
  have h3 := lintegral_abs_mul_le (μ := stickLaw s hs q) hm
    (measurable_const (a := (1 : ℝ)))
  simp only [mul_one, one_pow, ENNReal.ofReal_one, lintegral_const, measure_univ,
    ENNReal.one_rpow] at h3
  refine h3.trans ((ENNReal.rpow_le_rpow h2 (by norm_num)).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hB0]



theorem norm_charFun_stickLaw_sub_le_of_approx (hg : Measurable g) {G : ℝ} (hG : ∀ y, |g y| ≤ G)
    (h0 : ∫ y, g y ∂q = 0) {t ε : ℝ} (hε : 0 < ε) (ht : |t| * (G + 2 * ε) ≤ √s / 2) :
    ‖charFun ((stickLaw s hs q).map fun p : ProbabilityMeasure E =>
        √s * ∫ y, g y ∂(p : Measure E)) t -
      Complex.exp ((-(t ^ 2 / 2 * ∫ y, g y ^ 2 ∂q) : ℝ) : ℂ)‖ ≤
      |t| * (2 * ε) + |t| * √((∫ y, g y ^ 2 ∂q + 2 * ε * (2 * G + 2 * ε)) / s) +
        |t| ^ 3 * (G + 2 * ε) * (∫ y, g y ^ 2 ∂q + 2 * ε * (2 * G + 2 * ε)) / √s +
          t ^ 2 / 2 * (2 * ε * (2 * G + 2 * ε)) := by
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  have hG0 : 0 ≤ G := by
    obtain ⟨y⟩ := q.nonempty_of_neZero
    exact (abs_nonneg _).trans (hG y)
  obtain ⟨N, c, b, hc, hb0, hgb⟩ := exists_cells_approx q hg hG h0 hε
  have hbm : Measurable fun y => b (c y) := (measurable_of_countable b).comp hc
  have hbG (y : E) : |b (c y)| ≤ G + 2 * ε := by
    have h1 := abs_le.1 (hgb y)
    have h2 := abs_le.1 (hG y)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hgi : Integrable g q := Integrable.of_bound hg.aestronglyMeasurable G (ae_of_all _ hG)
  have hbi : Integrable (fun y => b (c y)) q :=
    Integrable.of_bound hbm.aestronglyMeasurable _ (ae_of_all _ hbG)
  have hg2 : Integrable (fun y => g y ^ 2) q :=
    Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (G ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hG y) 2)
  have hb2 : Integrable (fun y => b (c y) ^ 2) q :=
    Integrable.of_bound (hbm.pow_const 2).aestronglyMeasurable ((G + 2 * ε) ^ 2)
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbG y) 2)
  set v := ∫ y, g y ^ 2 ∂q with hv
  set w := ∫ y, b (c y) ^ 2 ∂q with hw
  have hw0 : 0 ≤ w := integral_nonneg fun y => sq_nonneg _
  have hv0 : 0 ≤ v := integral_nonneg fun y => sq_nonneg _
  have hwv : |w - v| ≤ 2 * ε * (2 * G + 2 * ε) := by
    rw [hw, hv, ← integral_sub hb2 hg2]
    have h1 := norm_integral_le_of_norm_le_const (μ := q)
      (f := fun y => b (c y) ^ 2 - g y ^ 2) (C := 2 * ε * (2 * G + 2 * ε)) (ae_of_all _ fun y => ?_)
    · rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1
    · have h2 : b (c y) ^ 2 - g y ^ 2 = -(g y - b (c y)) * (b (c y) + g y) := by ring
      rw [h2, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul (hgb y) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
      linarith [hbG y, hG y]
  have hwv' : w ≤ v + 2 * ε * (2 * G + 2 * ε) := by linarith [(abs_le.1 hwv).2]
  have e1 := norm_charFun_map_sub_le (μ := stickLaw s hs q)
    (X := fun p : ProbabilityMeasure E => √s * ∫ y, g y ∂(p : Measure E))
    (Y := fun p : ProbabilityMeasure E => √s * ∫ y, b (c y) ∂(p : Measure E))
    ((measurable_mean hg).const_mul _) ((measurable_mean hbm).const_mul _) (δ := 2 * ε)
    (by positivity) (by
      have h1 (p : ProbabilityMeasure E) : √s * ∫ y, g y ∂(p : Measure E) -
          √s * ∫ y, b (c y) ∂(p : Measure E) =
            √s * ∫ y, (g y - b (c y)) ∂(p : Measure E) := by
        rw [integral_sub (Integrable.of_bound hg.aestronglyMeasurable G (ae_of_all _ hG))
          (Integrable.of_bound hbm.aestronglyMeasurable _ (ae_of_all _ hbG)), mul_sub]
      have h2 : ∫ y, (g y - b (c y)) ∂q = 0 := by
        rw [integral_sub hgi hbi, h0, hb0, sub_zero]
      simp only [h1]
      exact lintegral_abs_stickLaw_le hs q (hg.sub hbm) hgb h2) t
  have e2 := norm_charFun_ratio_sub_le hs q hc hb0 t
  have hexp := norm_integral_log_sub_le hs q hbm hbG hb0 ht
  have e3 : ‖charFun ((gammaVectorMeasure (cellShape s q c)).map (gammaRow s b)) t -
      Complex.exp ((-(t ^ 2 / 2 * w) : ℝ) : ℂ)‖ ≤ |t| ^ 3 * (G + 2 * ε) * w / √s := by
    have := isProbabilityMeasure_gammaVectorMeasure (cellShape_nonneg hs q (c := c))
    have := (Measure.isProbabilityMeasure_map_iff (μ := gammaVectorMeasure (cellShape s q c))
      (measurable_gammaRow s b).aemeasurable).2 inferInstance
    have h1 := norm_charFun_le_one
      (μ := (gammaVectorMeasure (cellShape s q c)).map (gammaRow s b)) t
    rw [charFun_gammaRow hs q hc b t] at h1 ⊢
    refine (norm_exp_sub_exp_le ?_ ?_).trans hexp
    · rwa [Complex.norm_exp, Real.exp_le_one_iff] at h1
    · rw [Complex.ofReal_re, neg_nonpos]
      positivity
  have e4 : ‖Complex.exp ((-(t ^ 2 / 2 * w) : ℝ) : ℂ) - Complex.exp ((-(t ^ 2 / 2 * v) : ℝ) : ℂ)‖ ≤
      t ^ 2 / 2 * (2 * ε * (2 * G + 2 * ε)) := by
    refine (norm_exp_sub_exp_le ?_ ?_).trans ?_
    · rw [Complex.ofReal_re, neg_nonpos]
      positivity
    · rw [Complex.ofReal_re, neg_nonpos]
      positivity
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show -(t ^ 2 / 2 * w) - -(t ^ 2 / 2 * v) = -(t ^ 2 / 2) * (w - v) by ring, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
      gcongr
  have e2' : |t| * √(w / s) ≤ |t| * √((v + 2 * ε * (2 * G + 2 * ε)) / s) := by gcongr
  have e3' : |t| ^ 3 * (G + 2 * ε) * w / √s ≤
      |t| ^ 3 * (G + 2 * ε) * (v + 2 * ε * (2 * G + 2 * ε)) / √s := by gcongr
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (Complex.exp ((-(t ^ 2 / 2 * w) : ℝ) : ℂ)) _).trans (add_le_add ?_ e4)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (charFun ((gammaVectorMeasure (cellShape s q c)).map (gammaRow s b)) t) _).trans
      (add_le_add ?_ (e3.trans e3'))
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (charFun ((stickLaw s hs q).map fun p : ProbabilityMeasure E =>
      √s * ∫ y, b (c y) ∂(p : Measure E)) t) _).trans (add_le_add e1 (e2.trans e2'))




theorem norm_charFun_stickLaw_sub_le (hg : Measurable g) {G : ℝ} (hG : ∀ y, |g y| ≤ G)
    (h0 : ∫ y, g y ∂q = 0) {t : ℝ} (ht : |t| * G < √s / 2) :
    ‖charFun ((stickLaw s hs q).map fun p : ProbabilityMeasure E =>
        √s * ∫ y, g y ∂(p : Measure E)) t -
      Complex.exp ((-(t ^ 2 / 2 * ∫ y, g y ^ 2 ∂q) : ℝ) : ℂ)‖ ≤
      (|t| * √(∫ y, g y ^ 2 ∂q) + |t| ^ 3 * G * ∫ y, g y ^ 2 ∂q) / √s := by
  set v := ∫ y, g y ^ 2 ∂q with hv
  let F : ℝ → ℝ := fun ε => |t| * (2 * ε) + |t| * √((v + 2 * ε * (2 * G + 2 * ε)) / s) +
    |t| ^ 3 * (G + 2 * ε) * (v + 2 * ε * (2 * G + 2 * ε)) / √s +
      t ^ 2 / 2 * (2 * ε * (2 * G + 2 * ε))
  have hF : Continuous F := by fun_prop
  have hF0 : F 0 = (|t| * √v + |t| ^ 3 * G * v) / √s := by
    simp only [F, mul_zero, add_zero, zero_mul, zero_add, Real.sqrt_div' _ hs.le]
    ring
  rw [← hF0]
  refine ge_of_tendsto ((hF.tendsto 0).mono_left nhdsWithin_le_nhds : Tendsto F (𝓝[>] 0) _) ?_
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |t| * (G + 2 * ε) < √s / 2 := by
    have h2 : Continuous fun ε : ℝ => |t| * (G + 2 * ε) := by fun_prop
    refine ((h2.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ?_)
    simpa using ht
  filter_upwards [h1, self_mem_nhdsWithin] with ε hε1 hε2
  exact norm_charFun_stickLaw_sub_le_of_approx hs q hg hG h0 hε2 hε1.le

omit hs in



theorem tendsto_charFun_stickLaw {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs1 : Tendsto s atTop atTop)
    {q : ℕ → Measure E} [∀ n, IsProbabilityMeasure (q n)] {g : ℕ → E → ℝ}
    (hg : ∀ n, Measurable (g n)) {G : ℕ → ℝ} (hG : ∀ n y, |g n y| ≤ G n)
    (hGs : Tendsto (fun n => G n / √(s n)) atTop (𝓝 0)) (h0 : ∀ n, ∫ y, g n y ∂q n = 0) {v : ℝ}
    (hv : Tendsto (fun n => ∫ y, g n y ^ 2 ∂q n) atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun n => charFun ((stickLaw (s n) (hs n) (q n)).map fun p : ProbabilityMeasure E =>
      √(s n) * ∫ y, g n y ∂(p : Measure E)) t) atTop
        (𝓝 (Complex.exp ((-(t ^ 2 / 2 * v) : ℝ) : ℂ))) := by
  have h1 : Tendsto (fun n => Complex.exp ((-(t ^ 2 / 2 * ∫ y, g n y ^ 2 ∂q n) : ℝ) : ℂ)) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2 * v) : ℝ) : ℂ))) :=
    ((Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto _).comp
      (hv.const_mul (t ^ 2 / 2)).neg
  have hr : Tendsto (fun n => (√(s n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hs1)
  have h2 : Tendsto (fun n => (|t| * √(∫ y, g n y ^ 2 ∂q n) +
      |t| ^ 3 * G n * ∫ y, g n y ^ 2 ∂q n) / √(s n)) atTop (𝓝 0) := by
    have h3 := (((Real.continuous_sqrt.tendsto _).comp hv).const_mul |t|).mul hr
    have h4 := (hGs.const_mul (|t| ^ 3)).mul hv
    have h5 := h3.add h4
    rw [mul_zero, mul_zero, zero_mul, add_zero] at h5
    refine h5.congr fun n => ?_
    simp only [Function.comp_apply]
    ring
  refine h1.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h2)
  have h6 : ∀ᶠ n in atTop, |t| * (G n / √(s n)) < 1 / 2 := by
    have h7 := hGs.const_mul |t|
    rw [mul_zero] at h7
    exact h7.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h6] with n hn
  have hs' : 0 < √(s n) := Real.sqrt_pos.2 (hs n)
  rw [dist_comm, dist_eq_norm]
  refine norm_charFun_stickLaw_sub_le (hs n) (q n) (hg n) (hG n) (h0 n) ?_
  rw [← mul_div_assoc, div_lt_iff₀ hs'] at hn
  linarith

end Scalar

end CovarianceLoss.TraceClass
