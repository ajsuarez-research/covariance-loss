import CovarianceLoss.ContinuationLimit.WithinCellLinear
import CovarianceLoss.RankOneLimit




















namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.SpectralCollapse
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

 
theorem integral_mul_le_sqrt_mul_sqrt {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, f ω * g ω ∂μ ≤ √(∫ ω, f ω ^ 2 ∂μ) * √(∫ ω, g ω ^ 2 ∂μ) := by
  have h1 {f : Ω → ℝ} (hf : MemLp f 2 μ) : (eLpNorm f 2 μ).toReal = √(∫ ω, f ω ^ 2 ∂μ) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
    simp
  have h2 := integral_norm_mul_bound hf hg
  rwa [h1 hf, h1 hg] at h2

 
theorem tendstoInMeasure_of_tendsto_integral_norm {F : Type*} [NormedAddCommGroup F]
    {X : ℕ → Ω → F} (hX : ∀ n, Integrable (X n) μ)
    (h : Tendsto (fun n => ∫ ω, ‖X n ω‖ ∂μ) atTop (𝓝 0)) : TendstoInMeasure μ X atTop 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
  have h1 (n : ℕ) : eLpNorm (X n - 0) 1 μ = ENNReal.ofReal (∫ ω, ‖X n ω‖ ∂μ) := by
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hX n).aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_eNorm (hX n)]
  simp only [h1]
  simpa using ENNReal.tendsto_ofReal h

end Moments

variable {E : Type u} [MeasurableSpace E] {J : Type v} {cell : E → J} {a c : ℝ}
  {R : HarmonicRule E a} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H}
  {B : ℝ}

 
noncomputable def cellNoise (c : ℝ) (R : HarmonicRule E a) (cell : E → J) (P : Measure E)
    (Φ : E → H) (i : ℕ) (x : Fin i → E) (y : E) : H :=
  refreshWeight a c i • cellError R cell P Φ i x (cell y)

variable [Fintype J]

 
noncomputable def cellDrift (R : HarmonicRule E a) (cell : E → J) (P : Measure E) (Φ : E → H)
    (n : ℕ) (x : Fin n → E) : H :=
  ∑ j, (P.real (cell ⁻¹' {j}) - (R.opinion n x).real (cell ⁻¹' {j})) • cellError R cell P Φ n x j

variable [MeasurableSpace J] [MeasurableSingletonClass J]

section Measurability

variable (hcell : Measurable cell) (hΦ : StronglyMeasurable Φ)
include hcell hΦ

theorem stronglyMeasurable_cellDrift (R : HarmonicRule E a) (P : Measure E) (n : ℕ) :
    StronglyMeasurable (cellDrift R cell P Φ n) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun j _ => StronglyMeasurable.smul ?_
    (stronglyMeasurable_cellError hcell hΦ R P n j)
  exact (measurable_const.sub (Kernel.measurable_coe _
    (hcell (measurableSet_singleton j))).ennreal_toReal).stronglyMeasurable

omit [MeasurableSpace E] [MeasurableSpace J] [MeasurableSingletonClass J] hcell hΦ in
theorem cellNoise_eq_sum [MeasurableSpace E] (c : ℝ) (R : HarmonicRule E a) (P : Measure E) (i : ℕ)
    (x : Fin i → E) (y : E) : cellNoise c R cell P Φ i x y =
      ∑ j, (cell ⁻¹' {j}).indicator (fun _ => (1 : ℝ)) y •
        (refreshWeight a c i • cellError R cell P Φ i x j) := by
  rw [Finset.sum_eq_single (cell y)]
  · have h1 : y ∈ cell ⁻¹' {cell y} := rfl
    rw [Set.indicator_of_mem h1, one_smul]
    rfl
  · intro j _ hj
    have h1 : y ∉ cell ⁻¹' {j} := fun h2 => hj (h2 : cell y = j).symm
    rw [Set.indicator_of_notMem h1, zero_smul]
  · exact fun h1 => absurd (Finset.mem_univ _) h1

theorem stronglyMeasurable_cellNoise (c : ℝ) (R : HarmonicRule E a) (P : Measure E) (i : ℕ) :
    StronglyMeasurable fun z : (Fin i → E) × E => cellNoise c R cell P Φ i z.1 z.2 := by
  simp only [cellNoise_eq_sum]
  refine Finset.stronglyMeasurable_fun_sum _ fun j _ => StronglyMeasurable.smul ?_ ?_
  · exact ((measurable_const.indicator (hcell (measurableSet_singleton j))).comp
      measurable_snd).stronglyMeasurable
  · exact ((stronglyMeasurable_cellError hcell hΦ R P i j).comp_measurable
      measurable_fst).const_smul _

omit hΦ in
theorem nextMean_cellNoise (c : ℝ) (R : HarmonicRule E a) (P : Measure E) [IsProbabilityMeasure P]
    [CompleteSpace H] (i : ℕ) (x : Fin i → E) : nextMean P (cellNoise c R cell P Φ) i x =
      refreshWeight a c i • ∑ j, P.real (cell ⁻¹' {j}) • cellError R cell P Φ i x j := by
  have hA (j : J) : MeasurableSet (cell ⁻¹' {j}) := hcell (measurableSet_singleton j)
  rw [nextMean]
  simp only [cellNoise_eq_sum]
  rw [integral_finsetSum _ fun j _ => ((integrable_const (1 : ℝ)).indicator (hA j)).smul_const _,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_const, integral_indicator_const _ (hA j), smul_eq_mul, mul_one, smul_comm]

end Measurability

variable (h : SmoothsWithinCells R cell c) (hcell : Measurable cell) (hc0 : 0 < c) (hc1 : c ≤ 1)
  (ha : 0 < a) {P : Measure E} [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0)
  [CompleteSpace H] (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)

include h hcell hP hΦ hB in
 
theorem SmoothsWithinCells.cellDrift_eq (n : ℕ) (x : Fin n → E) : cellDrift R cell P Φ n x =
    ∑ j, P.real (cell ⁻¹' {j}) • cellError R cell P Φ n x j -
      ∫ z, cellDeviation cell P Φ z ∂R.opinion n x := by
  rw [integral_cellDeviation_eq_sum hP hB hcell hΦ _ (h.cell_pos n x), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => sub_smul _ _ _

include h hcell hc0 hc1 ha hP hΦ hB in


theorem SmoothsWithinCells.integral_sub_eq (ω : ℕ → E) (n : ℕ) :
    ∫ z, Φ z ∂R.opinion n (samplePrefix n ω) - ∫ z, Φ z ∂P =
      ∑ i ∈ Finset.range n, ((a + n)⁻¹ • (cellAverage cell P Φ (ω i) - ∫ z, Φ z ∂P) +
        (decay a c n * refreshWeight a c i) • cellDeviation cell P Φ (ω i)) +
      ((a * (a + n)⁻¹) •
          (∫ z, cellAverage cell P Φ z ∂R.opinion 0 (samplePrefix 0 ω) - ∫ z, Φ z ∂P) +
        decay a c n • ∫ z, cellDeviation cell P Φ z ∂R.opinion 0 (samplePrefix 0 ω)) +
      (decay a c n * ((1 - c) / c)) • (centredSum P (cellNoise c R cell P Φ) n ω +
        ∑ i ∈ Finset.range n, refreshWeight a c i • cellDrift R cell P Φ i (samplePrefix i ω)) := by
  have h0 : 0 < a + n := by positivity
  have h1 : ∫ z, cellAverage cell P Φ z ∂R.opinion n (samplePrefix n ω) - ∫ z, Φ z ∂P =
      (a + n)⁻¹ • (a • (∫ z, cellAverage cell P Φ z ∂R.opinion 0 (samplePrefix 0 ω) -
        ∫ z, Φ z ∂P) + ∑ i ∈ Finset.range n, (cellAverage cell P Φ (ω i) - ∫ z, Φ z ∂P)) := by
    rw [← h.smul_integral_cellAverage hcell hc0 hc1 ha hP hB, smul_smul, inv_mul_cancel₀ h0.ne',
      one_smul]
  have h2 (i : ℕ) : refreshWeight a c i • (cellDeviation cell P Φ (ω i) +
      ((1 - c) / c) • (cellError R cell P Φ i (samplePrefix i ω) (cell (ω i)) -
        ∫ z, cellDeviation cell P Φ z ∂R.opinion i (samplePrefix i ω))) =
      refreshWeight a c i • cellDeviation cell P Φ (ω i) + ((1 - c) / c) •
        ((cellNoise c R cell P Φ i (samplePrefix i ω) (ω i) -
          nextMean P (cellNoise c R cell P Φ) i (samplePrefix i ω)) +
        refreshWeight a c i • cellDrift R cell P Φ i (samplePrefix i ω)) := by
    rw [nextMean_cellNoise hcell, h.cellDrift_eq hcell hP hΦ hB, cellNoise]
    module
  have h3 := h.integral_cellDeviation_eq hcell hc0 hc1 ha hP hΦ hB ω n
  simp only [h2] at h3
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_add_distrib] at h3
  rw [integral_cellAverage_add hP hB hcell hΦ, add_sub_right_comm, h1, h3, Finset.sum_add_distrib,
    ← Finset.smul_sum, centredSum]
  simp only [mul_smul (decay a c n) (refreshWeight a c _), ← Finset.smul_sum]
  module

section Bounds

variable [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

include h hcell hc0 hc1 ha hP hΦ hB

omit [Fintype J] in
 
theorem SmoothsWithinCells.tendsto_integral_sq_cellError (j : J) :
    Tendsto (fun n => ∫ ω, ‖cellError R cell P Φ n (samplePrefix n ω) j‖ ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P)) atTop (𝓝 0) := by
  have hm (n : ℕ) := (stronglyMeasurable_cellError hcell hΦ R P n j).comp_measurable
    (measurable_samplePrefix (E := E) n)
  have h1 := tendsto_integral_of_dominated_convergence (μ := Measure.infinitePi fun _ : ℕ => P)
    (F := fun n ω => ‖cellError R cell P Φ n (samplePrefix n ω) j‖ ^ 2) (f := fun _ => 0)
    (fun _ => (2 * B) ^ 2) (fun n => ((hm n).norm.pow 2).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_cellError_le h hP hB n _ j) 2) (by
      filter_upwards [h.ae_tendsto_cell_feature hcell hc0 hc1 ha hP hΦ hB j] with ω hω
      have h2 := ((hω.1.sub_const (∫ z, Φ z ∂P[|cell ⁻¹' {j}])).norm).pow 2
      rw [sub_self, norm_zero, zero_pow two_ne_zero] at h2
      exact h2)
  rwa [integral_zero] at h1

variable [StandardBorelSpace E] [Nonempty E]

omit [Fintype J] hP hΦ hB [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H]
  [BorelSpace H] [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
 
theorem SmoothsWithinCells.integral_sq_sub_cellMass_le (j : J) (n : ℕ) :
    ∫ ω, (P.real (cell ⁻¹' {j}) - (R.opinion n (samplePrefix n ω)).real (cell ⁻¹' {j})) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P) ≤ 2 * (1 + a⁻¹) * (a + 4) * ((n : ℝ) + 1)⁻¹ := by
  have hA : MeasurableSet (cell ⁻¹' {j}) := hcell (measurableSet_singleton j)
  set A := cell ⁻¹' {j} with hAdef
  set p := P.real A with hp
  set g : ∀ n : ℕ, (Fin n → E) → E → ℝ := fun _ _ y => A.indicator (fun _ => 1) y with hg
  have hgm (n : ℕ) : StronglyMeasurable fun z : (Fin n → E) × E => g n z.1 z.2 :=
    ((measurable_const.indicator hA).comp measurable_snd).stronglyMeasurable
  have hgC (n : ℕ) (x : Fin n → E) (y : E) : ‖g n x y‖ ≤ 1 := by
    rw [hg, Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
    exact Set.indicator_le_self' (fun _ _ => zero_le_one) y
  have hnext (i : ℕ) (x : Fin i → E) : nextMean P g i x = p := by
    change ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂P = p
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
  have h0 : 0 < a + n := by positivity
  have hu (μ : Measure E) [IsProbabilityMeasure μ] : 0 ≤ μ.real A ∧ μ.real A ≤ 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hkey (ω : ℕ → E) : (p - (R.opinion n (samplePrefix n ω)).real A) ^ 2 ≤
      2 * ((a + n) ^ 2)⁻¹ * (a ^ 2 + ‖centredSum P g n ω‖ ^ 2) := by
    have h1 := h.measureReal_opinion_prefix hcell hc0.le hc1 ha ω j n
    rw [← hAdef] at h1
    have h2 : centredSum P g n ω =
        ∑ i ∈ Finset.range n, A.indicator (fun _ => (1 : ℝ)) (ω i) - n * p := by
      rw [centredSum, Finset.sum_sub_distrib]
      simp only [hnext, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rfl
    set q := (R.opinion n (samplePrefix n ω)).real A with hq
    set r := (R.opinion 0 (samplePrefix 0 ω)).real A with hr
    have h3 : (a + n) * (p - q) = a * (p - r) - centredSum P g n ω := by
      rw [h2, mul_sub, h1]
      ring
    have h4 : (p - r) ^ 2 ≤ 1 := by
      have h5 := hu P
      have h6 := hu (R.opinion 0 (samplePrefix 0 ω))
      rw [sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
    have h5 : (a + n) ^ 2 * (p - q) ^ 2 ≤ 2 * (a ^ 2 + ‖centredSum P g n ω‖ ^ 2) := by
      rw [← mul_pow, h3, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (a * (p - r) + centredSum P g n ω),
        mul_le_mul_of_nonneg_left h4 (sq_nonneg a)]
    calc (p - q) ^ 2 = ((a + n) ^ 2)⁻¹ * ((a + n) ^ 2 * (p - q) ^ 2) := by
          rw [inv_mul_cancel_left₀ (by positivity)]
      _ ≤ ((a + n) ^ 2)⁻¹ * (2 * (a ^ 2 + ‖centredSum P g n ω‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  have hS := boundedMartingale_centredSum (P := P) hgm hgC
  have hi : Integrable (fun ω => ‖centredSum P g n ω‖ ^ 2) (Measure.infinitePi fun _ : ℕ => P) :=
    (hS.memLp n 2).norm.integrable_sq
  have hsq : ∫ ω, ‖centredSum P g n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤ 4 * n := by
    rw [integral_sq_centredSum hgm hgC]
    have h1 (i : ℕ) : ∫ ω, nextVariance P g i (samplePrefix i ω)
        ∂(Measure.infinitePi fun _ : ℕ => P) ≤ 4 := by
      have h2 := norm_integral_le_of_norm_le_const (μ := Measure.infinitePi fun _ : ℕ => P)
        (f := fun ω => nextVariance P g i (samplePrefix i ω)) (C := 4) (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (nextVariance_nonneg i _)]
          exact (nextVariance_le hgC i _).trans (by norm_num))
      rw [probReal_univ, mul_one] at h2
      exact (Real.le_norm_self _).trans h2
    refine (Finset.sum_le_card_nsmul _ _ 4 fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul, mul_comm]
  calc ∫ ω, (p - (R.opinion n (samplePrefix n ω)).real A) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P)
      ≤ ∫ ω, 2 * ((a + n) ^ 2)⁻¹ * (a ^ 2 + ‖centredSum P g n ω‖ ^ 2)
          ∂(Measure.infinitePi fun _ : ℕ => P) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          (((integrable_const _).add hi).const_mul _) (ae_of_all _ hkey)
    _ = 2 * ((a + n) ^ 2)⁻¹ * (a ^ 2 + ∫ ω, ‖centredSum P g n ω‖ ^ 2
          ∂(Measure.infinitePi fun _ : ℕ => P)) := by
        rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const, probReal_univ,
          one_smul]
    _ ≤ 2 * ((a + n) ^ 2)⁻¹ * (a ^ 2 + 4 * n) := by gcongr
    _ ≤ 2 * (1 + a⁻¹) * (a + 4) * ((n : ℝ) + 1)⁻¹ := by
        have h1 : (0 : ℝ) < n + 1 := by positivity
        have h2 : (n : ℝ) + 1 ≤ (1 + a⁻¹) * (a + n) := by
          have h3 : (1 + a⁻¹) * (a + n) = n + 1 + (a + a⁻¹ * n) := by
            field_simp
            ring
          rw [h3]
          exact le_add_of_nonneg_right (by positivity)
        have h3 : a ^ 2 + 4 * n ≤ (a + 4) * (a + n) := by
          nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) n)]
        rw [← div_eq_mul_inv _ ((n : ℝ) + 1), le_div_iff₀ h1]
        calc 2 * ((a + n) ^ 2)⁻¹ * (a ^ 2 + 4 * n) * ((n : ℝ) + 1)
            ≤ 2 * ((a + n) ^ 2)⁻¹ * ((a + 4) * (a + n)) * ((1 + a⁻¹) * (a + n)) := by gcongr
          _ = _ := by field_simp



theorem SmoothsWithinCells.exists_integral_norm_cellDrift_le :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n : ℕ,
      ∫ ω, ‖cellDrift R cell P Φ n (samplePrefix n ω)‖ ∂(Measure.infinitePi fun _ : ℕ => P) ≤
        (√((n : ℝ) + 1))⁻¹ * ε n := by
  set S := Measure.infinitePi fun _ : ℕ => P with hS
  set C := 2 * (1 + a⁻¹) * (a + 4) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨fun n => ∑ j, √C * √(∫ ω, ‖cellError R cell P Φ n (samplePrefix n ω) j‖ ^ 2 ∂S), ?_,
    fun n => ?_⟩
  · have h1 := tendsto_finsetSum (Finset.univ : Finset J) fun j _ =>
      ((Real.continuous_sqrt.tendsto 0).comp
        (h.tendsto_integral_sq_cellError hcell hc0 hc1 ha hP hΦ hB j)).const_mul √C
    simpa using h1
  · have hA (j : J) : MeasurableSet (cell ⁻¹' {j}) := hcell (measurableSet_singleton j)
    have hx (j : J) : MemLp (fun ω : ℕ → E => |P.real (cell ⁻¹' {j}) -
        (R.opinion n (samplePrefix n ω)).real (cell ⁻¹' {j})|) 2 S := by
      refine (MemLp.of_bound (measurable_const.sub ((Kernel.measurable_coe (R.opinion n)
        (hA j)).ennreal_toReal.comp (measurable_samplePrefix n))).aestronglyMeasurable 1
        (ae_of_all _ fun ω => ?_)).norm
      have h1 := measureReal_le_one (μ := P) (s := cell ⁻¹' {j})
      have h2 := measureReal_le_one (μ := R.opinion n (samplePrefix n ω)) (s := cell ⁻¹' {j})
      have h3 := measureReal_nonneg (μ := P) (s := cell ⁻¹' {j})
      have h4 := measureReal_nonneg (μ := R.opinion n (samplePrefix n ω)) (s := cell ⁻¹' {j})
      change |P.real (cell ⁻¹' {j}) - (R.opinion n (samplePrefix n ω)).real (cell ⁻¹' {j})| ≤ 1
      rw [abs_le]
      constructor <;> linarith
    have hu (j : J) : MemLp (fun ω : ℕ → E => ‖cellError R cell P Φ n (samplePrefix n ω) j‖) 2 S :=
      (MemLp.of_bound ((stronglyMeasurable_cellError hcell hΦ R P n j).comp_measurable
        (measurable_samplePrefix n)).aestronglyMeasurable (2 * B)
        (ae_of_all _ fun ω => norm_cellError_le h hP hB n _ j)).norm
    have hxu (j : J) := (hx j).integrable_mul (hu j)
    calc ∫ ω, ‖cellDrift R cell P Φ n (samplePrefix n ω)‖ ∂S
        ≤ ∫ ω, ∑ j, |P.real (cell ⁻¹' {j}) -
            (R.opinion n (samplePrefix n ω)).real (cell ⁻¹' {j})| *
              ‖cellError R cell P Φ n (samplePrefix n ω) j‖ ∂S := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_finsetSum _ fun j _ => hxu j) (ae_of_all _ fun ω => ?_)
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
          rw [norm_smul, Real.norm_eq_abs]
      _ = ∑ j, ∫ ω, |P.real (cell ⁻¹' {j}) -
            (R.opinion n (samplePrefix n ω)).real (cell ⁻¹' {j})| *
              ‖cellError R cell P Φ n (samplePrefix n ω) j‖ ∂S :=
          integral_finsetSum _ fun j _ => hxu j
      _ ≤ ∑ j, √(C * ((n : ℝ) + 1)⁻¹) *
            √(∫ ω, ‖cellError R cell P Φ n (samplePrefix n ω) j‖ ^ 2 ∂S) := by
          refine Finset.sum_le_sum fun j _ => (integral_mul_le_sqrt_mul_sqrt (hx j) (hu j)).trans
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
          simp only [sq_abs]
          exact h.integral_sq_sub_cellMass_le hcell hc0 hc1 ha j n
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.sqrt_mul hC0, Real.sqrt_inv]
          ring

omit hc0 [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] in
 
theorem SmoothsWithinCells.integral_sq_centredSum_cellNoise_le (n : ℕ) :
    ∫ ω, ‖centredSum P (cellNoise c R cell P Φ) n ω‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) ≤
      ∑ i ∈ Finset.range n, refreshWeight a c i ^ 2 *
        ∑ j, ∫ ω, ‖cellError R cell P Φ i (samplePrefix i ω) j‖ ^ 2
          ∂(Measure.infinitePi fun _ : ℕ => P) := by
  have hm := stronglyMeasurable_cellNoise hcell hΦ c R P
  obtain ⟨W, hW0, hW⟩ := exists_refreshWeight_bound ha hc1
  have hC (i : ℕ) (x : Fin i → E) (y : E) : ‖cellNoise c R cell P Φ i x y‖ ≤ W * (2 * B) := by
    rw [cellNoise, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hW i) (norm_cellError_le h hP hB i x _) (norm_nonneg _) hW0
  rw [integral_sq_centredSum hm hC]
  refine Finset.sum_le_sum fun i _ => ?_
  have hu (j : J) : Integrable (fun ω : ℕ → E => ‖cellError R cell P Φ i (samplePrefix i ω) j‖ ^ 2)
      (Measure.infinitePi fun _ : ℕ => P) :=
    ((MemLp.of_bound ((stronglyMeasurable_cellError hcell hΦ R P i j).comp_measurable
      (measurable_samplePrefix i)).aestronglyMeasurable (2 * B)
      (ae_of_all _ fun ω => norm_cellError_le h hP hB i _ j)).norm).integrable_sq
  have h1 (x : Fin i → E) : nextVariance P (cellNoise c R cell P Φ) i x ≤
      refreshWeight a c i ^ 2 * ∑ j, ‖cellError R cell P Φ i x j‖ ^ 2 := by
    have hL : MemLp (cellNoise c R cell P Φ i x) 2 P :=
      MemLp.of_bound ((hm i).comp_measurable measurable_prodMk_left).aestronglyMeasurable _
        (ae_of_all _ (hC i x))
    have h2 : nextVariance P (cellNoise c R cell P Φ) i x =
        featureVariance P (cellNoise c R cell P Φ i x) := (featureVariance_eq hL).symm
    have h3 : ∫ y, ‖cellNoise c R cell P Φ i x y‖ ^ 2 ∂P ≤
        refreshWeight a c i ^ 2 * ∑ j, ‖cellError R cell P Φ i x j‖ ^ 2 := by
      have h4 := norm_integral_le_of_norm_le_const (μ := P)
        (f := fun y => ‖cellNoise c R cell P Φ i x y‖ ^ 2)
        (C := refreshWeight a c i ^ 2 * ∑ j, ‖cellError R cell P Φ i x j‖ ^ 2)
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), cellNoise, norm_smul, mul_pow,
            Real.norm_eq_abs, sq_abs]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (f := fun j => ‖cellError R cell P Φ i x j‖ ^ 2) (fun j _ => sq_nonneg _)
            (Finset.mem_univ (cell y))) (sq_nonneg _))
      rw [probReal_univ, mul_one] at h4
      exact (Real.le_norm_self _).trans h4
    rw [h2, featureVariance]
    linarith [sq_nonneg ‖∫ y, cellNoise c R cell P Φ i x y ∂P‖]
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => nextVariance_nonneg i _)
    ((integrable_finsetSum _ fun j _ => hu j).const_mul _)
    (ae_of_all _ fun ω => h1 (samplePrefix i ω))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hu j]




theorem SmoothsWithinCells.tendstoInMeasure_remainder (hc : 1 / 2 < c) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) (ω : ℕ → E) =>
      √(n : ℝ) • (∫ z, Φ z ∂R.opinion n (samplePrefix n ω) - ∫ z, Φ z ∂P) -
        √(n : ℝ) • ∑ i ∈ Finset.range n,
          ((a + n)⁻¹ • (cellAverage cell P Φ (ω i) - ∫ z, Φ z ∂P) +
            (decay a c n * refreshWeight a c i) • cellDeviation cell P Φ (ω i))) atTop 0 := by
  set S := Measure.infinitePi fun _ : ℕ => P with hS
  set K := (1 - c) / c with hK
  have hK0 : 0 ≤ K := div_nonneg (sub_nonneg.2 hc1) hc0.le
  have hm := stronglyMeasurable_cellNoise hcell hΦ c R P
  obtain ⟨W, hW0, hW⟩ := exists_refreshWeight_bound ha hc1
  have hC (i : ℕ) (x : Fin i → E) (y : E) : ‖cellNoise c R cell P Φ i x y‖ ≤ W * (2 * B) := by
    rw [cellNoise, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hW i) (norm_cellError_le h hP hB i x _) (norm_nonneg _) hW0
  have hM := boundedMartingale_centredSum (P := P) hm hC
  have hw (i : ℕ) : 0 ≤ refreshWeight a c i := refreshWeight_nonneg ha hc0.le hc1 i
  have hd (n : ℕ) : 0 ≤ decay a c n := (decay_pos ha hc1 n).le
  have hD (i : ℕ) : StronglyMeasurable fun ω : ℕ → E => cellDrift R cell P Φ i (samplePrefix i ω) :=
    (stronglyMeasurable_cellDrift hcell hΦ R P i).comp_measurable (measurable_samplePrefix i)
  have hDi (i : ℕ) : Integrable (fun ω : ℕ → E => cellDrift R cell P Φ i (samplePrefix i ω)) S := by
    refine Integrable.of_bound (hD i).aestronglyMeasurable (∑ _j : J, 1 * (2 * B))
      (ae_of_all _ fun ω => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ?_ (norm_cellError_le h hP hB i _ j) (norm_nonneg _) zero_le_one
    have h1 := measureReal_le_one (μ := P) (s := cell ⁻¹' {j})
    have h2 := measureReal_le_one (μ := R.opinion i (samplePrefix i ω)) (s := cell ⁻¹' {j})
    have h3 := measureReal_nonneg (μ := P) (s := cell ⁻¹' {j})
    have h4 := measureReal_nonneg (μ := R.opinion i (samplePrefix i ω)) (s := cell ⁻¹' {j})
    rw [abs_le]
    constructor <;> linarith
   
  have hY : TendstoInMeasure S (fun (n : ℕ) ω =>
      (√(n : ℝ) * (decay a c n * K)) • centredSum P (cellNoise c R cell P Φ) n ω) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_integral_sq (fun n => (hM.memLp n 2).const_smul _) ?_
    have h1 : Tendsto (fun i => ∑ j, ∫ ω, ‖cellError R cell P Φ i (samplePrefix i ω) j‖ ^ 2 ∂S)
        atTop (𝓝 0) := by
      have h2 := tendsto_finsetSum (Finset.univ : Finset J) fun j _ =>
        h.tendsto_integral_sq_cellError hcell hc0 hc1 ha hP hΦ hB j
      simpa using h2
    have h2 := (tendsto_mul_decay_sq_mul_sum ha hc hc1 h1).const_mul (K ^ 2)
    rw [mul_zero, mul_zero] at h2
    refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => ?_) h2
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h.integral_sq_centredSum_cellNoise_le hcell hc1 ha hP hΦ hB
      n) (by positivity)).trans (le_of_eq (by ring))
   
  have hZ : TendstoInMeasure S (fun (n : ℕ) (ω : ℕ → E) => (√(n : ℝ) * (decay a c n * K)) •
      ∑ i ∈ Finset.range n, refreshWeight a c i • cellDrift R cell P Φ i (samplePrefix i ω))
        atTop 0 := by
    have hi (i : ℕ) := (hDi i).smul (refreshWeight a c i)
    refine tendstoInMeasure_of_tendsto_integral_norm
      (fun n => (integrable_finsetSum _ fun i _ => hi i).smul _) ?_
    obtain ⟨ε, hε, hεb⟩ := h.exists_integral_norm_cellDrift_le hcell hc0 hc1 ha hP hΦ hB
    have h2 := (tendsto_sqrt_mul_decay_mul_sum ha hc hc1 hε).const_mul K
    rw [mul_zero, mul_zero] at h2
    refine squeeze_zero (fun n => integral_nonneg fun ω => norm_nonneg _) (fun n => ?_) h2
    have h3 : ∫ ω, ‖∑ i ∈ Finset.range n, refreshWeight a c i •
        cellDrift R cell P Φ i (samplePrefix i ω)‖ ∂S ≤
          ∑ i ∈ Finset.range n, refreshWeight a c i * ((√((i : ℝ) + 1))⁻¹ * ε i) := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (integrable_finsetSum _ fun i _ => (hi i).norm)
        (ae_of_all _ fun ω => norm_sum_le _ _)).trans ?_
      rw [integral_finsetSum _ fun i _ => (hi i).norm]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hεb i) (hw i)
    simp only [norm_smul, Real.norm_eq_abs]
    rw [integral_const_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (hd n) hK0))]
    exact (mul_le_mul_of_nonneg_left h3 (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (hd n) hK0))).trans (le_of_eq (by ring))
   
  have hc2 : Tendsto (fun n : ℕ => √(n : ℝ) * decay a 1 n * (2 * B) +
      √(n : ℝ) * decay a c n * (2 * B)) atTop (𝓝 0) := by
    have h1 := ((tendsto_sqrt_mul_decay ha (by norm_num) le_rfl).mul_const (2 * B)).add
      ((tendsto_sqrt_mul_decay ha hc hc1).mul_const (2 * B))
    simpa using h1
  refine tendstoInMeasure_of_norm_le_add hc2 hY hZ (Eventually.of_forall fun n ω => ?_)
  rw [h.integral_sub_eq hcell hc0 hc1 ha hP hΦ hB, ← smul_sub, add_assoc, add_sub_cancel_left,
    smul_add, smul_add, smul_add, smul_add, ← add_assoc, smul_smul, smul_smul, smul_smul, smul_smul,
    ← hK]
  refine (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) le_rfl)
  have hmean (μ : Measure E) [IsProbabilityMeasure μ] {g : E → H} {C : ℝ} (hg : ∀ y, ‖g y‖ ≤ C) :
      ‖∫ z, g z ∂μ‖ ≤ C := by
    have h1 := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hg)
    rwa [probReal_univ, mul_one] at h1
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, decay_one ha, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
    linarith [hmean (R.opinion 0 (samplePrefix 0 ω)) (norm_cellAverage_le (cell := cell) hP hB),
      hmean P hB]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hd n))]
    exact mul_le_mul_of_nonneg_left (hmean _ (norm_cellDeviation_le hP hB))
      (mul_nonneg (Real.sqrt_nonneg _) (hd n))

end Bounds

end CovarianceLoss.ContinuationLimit
