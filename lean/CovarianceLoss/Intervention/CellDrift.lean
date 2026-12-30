import CovarianceLoss.Intervention.CellMeans
import CovarianceLoss.Intervention.RefiningGrid
import Mathlib.MeasureTheory.Covering.DensityTheorem















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

section CellMeans

variable {E : Type u} [MeasurableSpace E] {J : Type*} [Countable J] [MeasurableSpace J]
  [MeasurableSingletonClass J] {Q : Measure E} [IsProbabilityMeasure Q] {c : E → J}

omit [Countable J] [IsProbabilityMeasure Q] in
 
theorem cellKernel_congr [Countable J] (hc : ChargesCells Q c) {x y : E} (h : c y = c x) :
    cellKernel Q hc y = cellKernel Q hc x := by
  rw [cellKernel_apply, cellKernel_apply, h]

 
theorem setIntegral_cell (hc : ChargesCells Q c) (f : E → ℝ) (x : E) :
    ∫ y in c ⁻¹' {c x}, f y ∂Q = Q.real (c ⁻¹' {c x}) * ∫ z, f z ∂(cellKernel Q hc x) := by
  have h : 0 < Q.real (c ⁻¹' {c x}) := ENNReal.toReal_pos (hc.ne_zero x) (measure_ne_top _ _)
  rw [cellKernel_apply, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul]
  exact (mul_inv_cancel_left₀ h.ne' _).symm

 
theorem integral_cellKernel (hc : ChargesCells Q c) {f : E → ℝ} (hf : Integrable f Q) :
    ∫ x, ∫ z, f z ∂(cellKernel Q hc x) ∂Q = ∫ x, f x ∂Q := by
  have h1 := (isReversible_cellKernel hc (Q₀ := Q) measurable_one fun _ _ _ => rfl).invariant
  rw [withDensity_one] at h1
  have h2 := measurePreserving_snd_compProd (ν := Q) (κ := cellKernel Q hc) h1
  have h3 := h2.integrable_comp_of_integrable hf
  have h4 : ∫ p, f p.2 ∂(Q ⊗ₘ cellKernel Q hc) = ∫ x, ∫ z, f z ∂(cellKernel Q hc x) ∂Q :=
    Measure.integral_compProd h3
  have h5 : ∫ y, f y ∂((Q ⊗ₘ cellKernel Q hc).map Prod.snd) =
      ∫ p, f p.2 ∂(Q ⊗ₘ cellKernel Q hc) :=
    integral_map h2.measurable.aemeasurable (h2.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [← h4, ← h5, h2.map_eq]

variable {P : Measure E} [IsProbabilityMeasure P] {ψ f : E → ℝ} {B δ m : ℝ}



theorem abs_integral_cellKernel_sub_le (hc : ChargesCells Q c) (hψ : Measurable ψ)
    (hP : P = Q.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y))) (hcP : ChargesCells P c)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (hδ : ∀ y z, c y = c z → |f z - f y| ≤ δ) (x : E)
    (hm : ∀ y z, c y = c x → c z = c x → |ψ z - ψ y| ≤ m) :
    |∫ z, f z ∂(cellKernel Q hc x) - ∫ z, f z ∂(cellKernel P hcP x)| ≤ δ * m := by
  set A : Set E := c ⁻¹' {c x} with hAdef
  have hA : MeasurableSet A := hc.measurableSet_cell (c x)
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm x x rfl rfl)
  have hPA : P.restrict A = (Q.restrict A).withDensity fun y =>
      ENNReal.ofReal (Real.exp (A.indicator ψ y)) := by
    rw [hP, restrict_withDensity hA]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hA] with y hy
    rw [Set.indicator_of_mem hy]
  have hrev : (cellKernel Q hc).IsReversible (Q.restrict A) := by
    have h := isReversible_cellKernel hc (g := A.indicator 1) (measurable_one.indicator hA)
      fun y z hyz => by
        have h1 : y ∈ A ↔ z ∈ A := by
          rw [hAdef, Set.mem_preimage, Set.mem_preimage, hyz]
        by_cases hy : y ∈ A
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (h1.1 hy)]
          rfl
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt h1.2 hy)]
    rwa [withDensity_indicator_one hA] at h
  have h1 := norm_integral_drift_le (P := P.restrict A) (M := fun _ => m) (c := δ) (w := 1) hrev
    hf.stronglyMeasurable hB (hψ.indicator hA) hPA measurable_const (integrable_const _)
    (fun y => (ae_cellKernel hc y).mono fun z hz => hδ y z hz.symm)
    (fun y => (ae_cellKernel hc y).mono fun z hz => by
      rw [one_mul, and_self]
      by_cases hy : y ∈ A
      · have hz' : z ∈ A := hz.trans hy
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hz']
        exact hm y z hy hz'
      · have hz' : z ∉ A := fun h => hy (hz.symm.trans h)
        rwa [Set.indicator_of_notMem hy, Set.indicator_of_notMem hz', sub_zero, abs_zero])
  have hfi : Integrable f (P.restrict A) :=
    Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have h2 : ∫ y in A, (∫ z, f z ∂(cellKernel Q hc y) - f y) ∂P =
      P.real A * (∫ z, f z ∂(cellKernel Q hc x) - ∫ z, f z ∂(cellKernel P hcP x)) := by
    have h3 : ∫ y in A, (∫ z, f z ∂(cellKernel Q hc y) - f y) ∂P =
        ∫ y in A, (∫ z, f z ∂(cellKernel Q hc x) - f y) ∂P := by
      refine setIntegral_congr_fun hA fun y hy => ?_
      rw [cellKernel_congr hc hy]
    rw [h3, integral_sub (integrable_const _) hfi, integral_const, setIntegral_cell hcP,
      measureReal_restrict_apply_univ, smul_eq_mul, mul_sub]
  have hp : 0 < P.real A := ENNReal.toReal_pos (hcP.ne_zero x) (measure_ne_top _ _)
  rw [h2, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, norm_mul,
    Real.norm_of_nonneg hp.le, Real.norm_eq_abs, mul_one, mul_left_comm] at h1
  exact le_of_mul_le_mul_left h1 hp

end CellMeans

section Dyadic

variable {q f ψ : ℝ → ℝ} {Q P : Measure ℝ}

 
theorem setIntegral_dyadic_cell (hq : Measurable q) (hq0 : ∀ y, 0 < q y) (g : ℝ → ℝ) (j : ℕ)
    (k : ℤ) :
    ∫ y in dyadicIndex j ⁻¹' {k}, g y ∂(volume.withDensity fun y => ENNReal.ofReal (q y)) =
      (2 ^ j)⁻¹ * ∫ s in (0 : ℝ)..1, g (k * (2 ^ j)⁻¹ + (2 ^ j)⁻¹ * s) *
        q (k * (2 ^ j)⁻¹ + (2 ^ j)⁻¹ * s) := by
  have hw : (0 : ℝ) < (2 ^ j)⁻¹ := by positivity
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun y => g y * q y) ((2 : ℝ) ^ j)⁻¹ (k * (2 ^ j)⁻¹)
  rw [smul_eq_mul, mul_zero, add_zero, mul_one] at h
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hq.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g
    (measurable_dyadicIndex j (measurableSet_singleton k)), preimage_dyadicIndex,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), h, add_mul,
    one_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [ENNReal.toReal_ofReal (hq0 y).le, smul_eq_mul, mul_comm]

 
theorem integrable_of_law [IsProbabilityMeasure Q] (hq : Measurable q) (hq0 : ∀ y, 0 < q y)
    (hQ : Q = volume.withDensity fun y => ENNReal.ofReal (q y)) : Integrable q := by
  have h : 0 ≤ᵐ[volume] q := ae_of_all _ fun y => (hq0 y).le
  refine ⟨hq.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal h, ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ, ← hQ, measure_univ]
  exact ENNReal.one_lt_top

theorem intervalIntegrable_cell (hq : Integrable q) (l : ℝ) {w : ℝ} (hw : w ≠ 0) :
    IntervalIntegrable (fun s => q (l + w * s)) volume 0 1 :=
  ((hq.comp_add_left l).comp_mul_left' hw).intervalIntegrable

 
theorem integral_cellKernel_dyadic [IsProbabilityMeasure Q] (hq : Measurable q)
    (hq0 : ∀ y, 0 < q y) (hQ : Q = volume.withDensity fun y => ENNReal.ofReal (q y)) {j : ℕ}
    (hc : ChargesCells Q (dyadicIndex j)) (f : ℝ → ℝ) (x : ℝ) :
    ∫ z, f z ∂(cellKernel Q hc x) =
      cellMean q f (dyadicIndex j x * (2 ^ j)⁻¹) (2 ^ j)⁻¹ := by
  have hw : (0 : ℝ) < (2 ^ j)⁻¹ := by positivity
  have h1 := setIntegral_cell hc f x
  have h2 : Q.real (dyadicIndex j ⁻¹' {dyadicIndex j x}) =
      ∫ _y in dyadicIndex j ⁻¹' {dyadicIndex j x}, (1 : ℝ) ∂Q := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  have h4 (g : ℝ → ℝ) : ∫ y in dyadicIndex j ⁻¹' {dyadicIndex j x}, g y ∂Q =
      (2 ^ j)⁻¹ * ∫ s in (0 : ℝ)..1, g (dyadicIndex j x * (2 ^ j)⁻¹ + (2 ^ j)⁻¹ * s) *
        q (dyadicIndex j x * (2 ^ j)⁻¹ + (2 ^ j)⁻¹ * s) := by
    rw [hQ]
    exact setIntegral_dyadic_cell hq hq0 g j _
  rw [h2, h4, h4, mul_assoc] at h1
  have h3 := integral_unit_pos (intervalIntegrable_cell (integrable_of_law hq hq0 hQ)
    (dyadicIndex j x * (2 ^ j)⁻¹) hw.ne') hq0
  have h5 := mul_left_cancel₀ hw.ne' h1
  simp only [one_mul] at h5
  rw [cellMean, eq_div_iff h3.ne', h5, mul_comm]

theorem dyadic_cell_bounds (j : ℕ) (x : ℝ) : (dyadicIndex j x : ℝ) * (2 ^ j)⁻¹ ≤ x ∧
    x < dyadicIndex j x * (2 ^ j)⁻¹ + (2 ^ j)⁻¹ := by
  have h : x ∈ dyadicIndex j ⁻¹' {dyadicIndex j x} := rfl
  rw [preimage_dyadicIndex, add_mul, one_mul] at h
  exact h

theorem tendsto_inv_two_pow : Tendsto (fun j : ℕ => ((2 : ℝ) ^ j)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

 
theorem tendsto_dyadic_lower (x : ℝ) :
    Tendsto (fun j => (dyadicIndex j x : ℝ) * (2 ^ j)⁻¹) atTop (𝓝 x) := by
  have h1 : Tendsto (fun j : ℕ => x - ((2 : ℝ) ^ j)⁻¹) atTop (𝓝 x) := by
    simpa using tendsto_inv_two_pow.const_sub x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun j => ?_)
    fun j => (dyadic_cell_bounds j x).1
  linarith [(dyadic_cell_bounds j x).2]




theorem ae_weightLimit_dyadic (hq : Integrable q) : ∀ᵐ x, WeightLimit
    (fun j s => q (dyadicIndex j x * (2 ^ j)⁻¹ + (2 ^ j)⁻¹ * s)) (q x) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hq.locallyIntegrable
    1] with x hx
  have hw (j : ℕ) : (0 : ℝ) < (2 ^ j)⁻¹ := by positivity
  refine ⟨fun j => intervalIntegrable_cell hq _ (hw j).ne', ?_⟩
  have h1 : Tendsto (fun j : ℕ => ((2 : ℝ) ^ j)⁻¹ / 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => half_pos (hw j)⟩
    simpa using tendsto_inv_two_pow.div_const 2
  have h2 := hx (fun j : ℕ => (dyadicIndex j x : ℝ) * (2 ^ j)⁻¹ + (2 ^ j)⁻¹ / 2) _ h1
    (Eventually.of_forall fun j => by
      have h3 := dyadic_cell_bounds j x
      rw [one_mul, Real.closedBall_eq_Icc]
      constructor <;> linarith [h3.1, h3.2])
  refine h2.congr fun j => ?_
  set l : ℝ := dyadicIndex j x * (2 ^ j)⁻¹ with hl
  have h3 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun y => |q y - q x|) ((2 : ℝ) ^ j)⁻¹ l
  rw [smul_eq_mul, mul_zero, add_zero, mul_one] at h3
  rw [setAverage_eq, Real.closedBall_eq_Icc, integral_Icc_eq_integral_Ioc,
    show l + (2 ^ j)⁻¹ / 2 - (2 ^ j)⁻¹ / 2 = l by ring,
    show l + (2 ^ j)⁻¹ / 2 + (2 ^ j)⁻¹ / 2 = l + (2 ^ j)⁻¹ by ring, Measure.real, Real.volume_Icc,
    add_sub_cancel_left, ENNReal.toReal_ofReal (hw j).le, smul_eq_mul,
    ← intervalIntegral.integral_of_le (by linarith [hw j])]
  simp only [Real.norm_eq_abs]
  rw [← h3, inv_mul_cancel_left₀ (hw j).ne']



theorem abs_sub_le_mul_unitEnvelope_of_mem (hψ : ContDiff ℝ 1 ψ) {w x y z : ℝ} (hw : w ≤ 1)
    (hy : |y - x| ≤ w) (hz : |z - x| ≤ w) (h : |z - y| ≤ w) :
    |ψ z - ψ y| ≤ w * unitEnvelope (deriv ψ) x := by
  have hd := hψ.continuous_deriv le_rfl
  have h1 := (convex_uIcc y z).norm_image_sub_le_of_norm_deriv_le (f := ψ)
    (C := unitEnvelope (deriv ψ) x) (fun t _ => (hψ.differentiable one_ne_zero) t)
    (fun t ht => abs_le_unitEnvelope hd (by
      rw [Set.mem_uIcc] at ht
      rw [abs_le] at hy hz ⊢
      rcases ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2]))
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_comm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right h
    ((abs_nonneg _).trans (abs_le_unitEnvelope hd (x := x) (y := x) (by simp))))







theorem tendsto_dyadic_drift [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (hq : Measurable q)
    (hq0 : ∀ y, 0 < q y) (hQ : Q = volume.withDensity fun y => ENNReal.ofReal (q y))
    (hc : ∀ j, ChargesCells Q (dyadicIndex j)) (hψ : ContDiff ℝ 1 ψ)
    (hP : P = Q.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y)))
    (hM : Integrable (unitEnvelope (deriv ψ)) P) (hf : ContDiff ℝ 1 f) {B L : ℝ}
    (hB : ∀ y, |f y| ≤ B) (hL : ∀ y, |deriv f y| ≤ L) :
    Tendsto (fun j => (∫ x, (∫ z, f z ∂(cellKernel Q (hc j) x) - f x) ∂P) / ((2 ^ j)⁻¹) ^ 2) atTop
      (𝓝 (-(∫ x, deriv f x * deriv ψ x ∂P) / 12)) := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hLip (y z : ℝ) : |f z - f y| ≤ L * |z - y| := by
    have h1 := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f) (C := L)
      (fun t _ => (hf.differentiable one_ne_zero) t) (fun t _ => hL t) (Set.mem_univ y)
      (Set.mem_univ z)
    simpa only [Real.norm_eq_abs] using h1
  have hr : ContDiff ℝ 1 fun y => Real.exp (ψ y) := Real.contDiff_exp.comp hψ
  have hP' : P = volume.withDensity fun y => ENNReal.ofReal (Real.exp (ψ y) * q y) := by
    rw [hP, hQ, ← withDensity_mul _ hq.ennreal_ofReal
      hr.continuous.measurable.ennreal_ofReal]
    refine congrArg _ (funext fun y => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hq0 y).le, mul_comm]
  have hrq : Measurable fun y => Real.exp (ψ y) * q y := hr.continuous.measurable.mul hq
  have hrq0 (y : ℝ) : 0 < Real.exp (ψ y) * q y := mul_pos (Real.exp_pos _) (hq0 y)
  have hcP (j : ℕ) : ChargesCells P (dyadicIndex j) :=
    chargesCells_dyadicIndex (hP' ▸ volume_absolutelyContinuous hrq hrq0) j
  have hfP : Integrable f P := Integrable.of_bound hf.continuous.aestronglyMeasurable B
    (ae_of_all _ hB)
  have hiK {Q' : Measure ℝ} [IsProbabilityMeasure Q'] (j : ℕ)
      (hc' : ChargesCells Q' (dyadicIndex j)) :
      Integrable (fun x => ∫ z, f z ∂(cellKernel Q' hc' x)) P := by
    refine Integrable.of_bound
      (hf.continuous.stronglyMeasurable.integral_kernel).aestronglyMeasurable B
      (ae_of_all _ fun x => ?_)
    have h1 := norm_integral_le_of_norm_le_const (μ := cellKernel Q' hc' x) (f := f) (C := B)
      (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h1
  have h1 (j : ℕ) : ∫ x, (∫ z, f z ∂(cellKernel Q (hc j) x) - f x) ∂P =
      ∫ x, (∫ z, f z ∂(cellKernel Q (hc j) x) - ∫ z, f z ∂(cellKernel P (hcP j) x)) ∂P := by
    rw [integral_sub (hiK j (hc j)) hfP, integral_sub (hiK j (hc j)) (hiK j (hcP j)),
      integral_cellKernel (hcP j) hfP]
  simp_rw [h1, ← integral_div]
  have h2 : -(∫ x, deriv f x * deriv ψ x ∂P) / 12 = ∫ x, -(deriv f x * deriv ψ x) / 12 ∂P := by
    rw [integral_div, integral_neg]
  have hW : ∀ᵐ x ∂P, WeightLimit
      (fun j s => q (dyadicIndex j x * (2 ^ j)⁻¹ + (2 ^ j)⁻¹ * s)) (q x) := by
    rw [hP']
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_weightLimit_dyadic (integrable_of_law hq hq0 hQ))
  rw [h2]
  refine tendsto_integral_of_dominated_convergence (fun x => L * unitEnvelope (deriv ψ) x)
    (fun j => (((hiK j (hc j)).sub (hiK j (hcP j))).div_const _).aestronglyMeasurable)
    (hM.const_mul L) (fun j => ae_of_all _ fun x => ?_) (hW.mono fun x hx => ?_)
  · have hw : (0 : ℝ) < (2 ^ j)⁻¹ := by positivity
    have hw1 : ((2 : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have h3 := abs_integral_cellKernel_sub_le (hc j) hψ.continuous.measurable hP (hcP j)
      hf.continuous.measurable hB (δ := L * (2 ^ j)⁻¹)
      (fun y z h => (hLip y z).trans
        (mul_le_mul_of_nonneg_left (abs_sub_le_of_dyadicIndex_eq h) hL0)) x
      (m := (2 ^ j)⁻¹ * unitEnvelope (deriv ψ) x)
      (fun y z hy hz => abs_sub_le_mul_unitEnvelope_of_mem hψ hw1
        (abs_sub_le_of_dyadicIndex_eq hy.symm) (abs_sub_le_of_dyadicIndex_eq hz.symm)
        (abs_sub_le_of_dyadicIndex_eq (hy.trans hz.symm)))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hw 2), div_le_iff₀ (pow_pos hw 2)]
    refine h3.trans_eq ?_
    ring
  · have h3 := tendsto_cellMean_sub_of_weight hf hr hq0 (fun y => Real.exp_pos (ψ y))
      (tendsto_dyadic_lower x) tendsto_inv_two_pow (fun j => by positivity) (hq0 x) hx
    have h4 : deriv (fun y => Real.exp (ψ y)) x / Real.exp (ψ x) = deriv ψ x := by
      rw [deriv_exp ((hψ.differentiable one_ne_zero) x),
        mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    rw [h4] at h3
    refine h3.congr fun j => ?_
    rw [integral_cellKernel_dyadic hq hq0 hQ (hc j) f x,
      integral_cellKernel_dyadic hrq hrq0 hP' (hcP j) f x]

end Dyadic

end CovarianceLoss.Intervention
