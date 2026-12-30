import CovarianceLoss.Intervention.DirichletBerryEsseen













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval
open CovarianceLoss.Dirichlet
open scoped Topology

section Approximation

variable {E : Type*} [MeasurableSpace E] {f g : E → ℝ} {B ε : ℝ}

 
noncomputable def roundDown (B ε : ℝ) (j : ℤ) : ℝ := max (-B) (min B (ε * j))

theorem abs_roundDown_le (hB : 0 ≤ B) (j : ℤ) : |roundDown B ε j| ≤ B :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_roundDown_sub_le (hε : 0 < ε) {t : ℝ} (ht : |t| ≤ B) :
    |roundDown B ε ⌊t / ε⌋ - t| ≤ ε := by
  have h1 : ε * ⌊t / ε⌋ ≤ t := by
    have h := Int.floor_le (t / ε)
    rwa [le_div_iff₀ hε, mul_comm] at h
  have h2 : t < ε * ⌊t / ε⌋ + ε := by
    have h := Int.lt_floor_add_one (t / ε)
    rw [div_lt_iff₀ hε] at h
    linarith
  obtain ⟨h3, h4⟩ := abs_le.1 ht
  rw [roundDown, min_eq_right (h1.trans h4), abs_le]
  exact ⟨by linarith [le_max_right (-B) (ε * (⌊t / ε⌋ : ℝ))],
    by linarith [max_le h3 h1]⟩

 
theorem exists_finite_approx (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (hB0 : 0 ≤ B)
    (hε : 0 < ε) : ∃ (K : ℤ) (c : E → Icc (-K) K) (g : Icc (-K) K → ℝ), Measurable c ∧
      (∀ j, |g j| ≤ B) ∧ ∀ y, |g (c y) - f y| ≤ ε := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, B / ε + 1 ≤ K := exists_nat_ge _
  have hmem (y : E) : ⌊f y / ε⌋ ∈ Icc (-(K : ℤ)) K := by
    obtain ⟨h1, h2⟩ := abs_le.1 (hB y)
    have h3 : f y / ε ≤ B / ε := div_le_div_of_nonneg_right h2 hε.le
    have h4 : -(B / ε) ≤ f y / ε := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right h1 hε.le
    constructor
    · rw [Int.le_floor]
      push_cast
      linarith
    · have h5 : ⌊f y / ε⌋ < (K : ℤ) := by
        rw [Int.floor_lt]
        push_cast
        linarith
      exact h5.le
  refine ⟨K, fun y => ⟨⌊f y / ε⌋, hmem y⟩, fun j => roundDown B ε j,
    (Int.measurable_floor.comp (hf.div_const ε)).subtype_mk, fun j => abs_roundDown_le hB0 _,
    fun y => abs_roundDown_sub_le hε (hB y)⟩

 
theorem abs_variance_sub_le (q : Measure E) [IsProbabilityMeasure q] (hf : Measurable f)
    (hg : Measurable g) (hB : ∀ y, |f y| ≤ B) (hB' : ∀ y, |g y| ≤ B) (h : ∀ y, |g y - f y| ≤ ε) :
    |Var[g; q] - Var[f; q]| ≤ 4 * B * ε := by
  have hfL : MemLp f 2 q := MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have hgL : MemLp g 2 q := MemLp.of_bound hg.aestronglyMeasurable B (ae_of_all _ hB')
  have hbound {k : E → ℝ} {C : ℝ} (hk : ∀ y, |k y| ≤ C) : |∫ y, k y ∂q| ≤ C := by
    have h1 := norm_integral_le_of_norm_le_const (μ := q) (f := k) (C := C) (ae_of_all _ hk)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  have h1 : |∫ y, (g y ^ 2 - f y ^ 2) ∂q| ≤ 2 * B * ε := by
    refine hbound fun y => ?_
    rw [sq_sub_sq, abs_mul]
    refine mul_le_mul ?_ (h y) (abs_nonneg _) (by linarith [abs_nonneg (f y), hB y])
    linarith [abs_add_le (g y) (f y), hB y, hB' y]
  have h2 : |(∫ y, g y ∂q) ^ 2 - (∫ y, f y ∂q) ^ 2| ≤ 2 * B * ε := by
    rw [sq_sub_sq, abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by linarith [abs_nonneg (∫ y, f y ∂q), hbound hB])
    · linarith [abs_add_le (∫ y, g y ∂q) (∫ y, f y ∂q), hbound hB, hbound hB']
    · rw [← integral_sub (hgL.integrable one_le_two) (hfL.integrable one_le_two)]
      exact hbound h
  rw [variance_eq_sub hfL, variance_eq_sub hgL]
  simp only [Pi.pow_apply]
  rw [integral_sub hgL.integrable_sq hfL.integrable_sq] at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Approximation

section Stick

variable {E : Type*} [MeasurableSpace E] {f : E → ℝ} {B s : ℝ}

theorem measurable_integral_probabilityMeasure (hf : Measurable f) :
    Measurable fun p : ProbabilityMeasure E => ∫ y, f y ∂(p : Measure E) :=
  (hf.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable

 
theorem kolmogorovBound_stickLaw_of_finite (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {c : E → J}
    (hc : Measurable c) {g : J → ℝ} (hg : ∀ j, |g j| ≤ B) (hv : 0 < Var[fun y => g (c y); q]) :
    KolmogorovBound ((stickLaw s hs q).map fun p : ProbabilityMeasure E =>
        ∫ y, g (c y) ∂(p : Measure E) - ∫ y, g (c y) ∂q)
      (fun d => stdCDF (√s * d / √Var[fun y => g (c y); q]))
      ((420 * B / √Var[fun y => g (c y); q] + 212) / √s) := by
  have hgm : Measurable fun y => g (c y) := (measurable_of_countable g).comp hc
  have hsum : ∑ j, q.real (c ⁻¹' {j}) = 1 := by
    have h := sum_scaled_weight hc q 1
    simpa only [one_mul] using h
  have hvar : ∑ j, q.real (c ⁻¹' {j}) * (g j - ∫ y, g (c y) ∂q) ^ 2 =
      Var[fun y => g (c y); q] := by
    rw [variance_eq_integral hgm.aemeasurable]
    exact (integral_comp_cell q hc fun j => (g j - ∫ y, g (c y) ∂q) ^ 2).symm
  have h := kolmogorovBound_dirichletSum hs (q := fun j => q.real (c ⁻¹' {j})) (g := g)
    (fun j => measureReal_nonneg) hsum hg (integral_comp_cell q hc g).symm hvar hv
  rw [← map_cellVector_stickLaw hs q hc, Measure.map_map (by fun_prop) (measurable_cellVector hc)]
    at h
  convert h using 2
  funext p
  change _ = ∑ j, g j * (p : Measure E).real (c ⁻¹' {j}) - _
  rw [integral_comp_cell (p : Measure E) hc g]
  exact congrArg (· - _) (Finset.sum_congr rfl fun j _ => mul_comm _ _)




theorem kolmogorovBound_stickLaw (hs : 0 < s) (q : Measure E) [IsProbabilityMeasure q]
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (hv : 0 < Var[f; q]) :
    KolmogorovBound ((stickLaw s hs q).map fun p : ProbabilityMeasure E =>
        ∫ y, f y ∂(p : Measure E) - ∫ y, f y ∂q)
      (fun d => stdCDF (√s * d / √Var[f; q])) ((420 * B / √Var[f; q] + 212) / √s) := by
  have hB0 : 0 ≤ B := by
    obtain ⟨y⟩ := q.nonempty_of_neZero
    exact (abs_nonneg _).trans (hB y)
  let η (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hη (k : ℕ) : 0 < η k := by positivity
  have hη0 : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose K c g hc hg hgf using fun k => exists_finite_approx hf hB hB0 (hη k)
  have hgm (k : ℕ) : Measurable fun y => g k (c k y) := (measurable_of_countable _).comp (hc k)
  set v : ℕ → ℝ := fun k => Var[fun y => g k (c k y); q] with hvdef
  have hvlim : Tendsto v atTop (𝓝 Var[f; q]) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun k => abs_variance_sub_le q hf (hgm k) hB (fun y => hg k _) (hgf k)) ?_)
    simpa using hη0.const_mul (4 * B)
  have hsqrt : Tendsto (fun k => √(v k)) atTop (𝓝 √Var[f; q]) :=
    (Real.continuous_sqrt.tendsto _).comp hvlim
  have hne : √Var[f; q] ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have hint (k : ℕ) (p : Measure E) [IsProbabilityMeasure p] :
      |∫ y, g k (c k y) ∂p - ∫ y, f y ∂p| ≤ η k := by
    rw [← integral_sub
      ((MemLp.of_bound (p := 2) (hgm k).aestronglyMeasurable B
        (ae_of_all _ fun y => hg k _)).integrable one_le_two)
      ((MemLp.of_bound (p := 2) hf.aestronglyMeasurable B (ae_of_all _ hB)).integrable one_le_two)]
    have h1 := norm_integral_le_of_norm_le_const (μ := p) (f := fun y => g k (c k y) - f y)
      (C := η k) (ae_of_all _ (hgf k))
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  have hG {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 x)) :
      Tendsto (fun k => stdCDF (√s * u k / √(v k))) atTop (𝓝 (stdCDF (√s * x / √Var[f; q]))) :=
    (continuous_stdCDF.tendsto _).comp ((hu.const_mul _).div hsqrt hne)
  have h2η : Tendsto (fun k => 2 * η k) atTop (𝓝 0) := by simpa using hη0.const_mul 2
  have hSm (k : ℕ) : Measurable fun p : ProbabilityMeasure E =>
      ∫ y, g k (c k y) ∂(p : Measure E) - ∫ y, g k (c k y) ∂q :=
    (measurable_integral_probabilityMeasure (hgm k)).sub_const _
  have hTm : Measurable fun p : ProbabilityMeasure E =>
      ∫ y, f y ∂(p : Measure E) - ∫ y, f y ∂q :=
    (measurable_integral_probabilityMeasure hf).sub_const _
  refine KolmogorovBound.of_uniform_limit (ε := fun k => 2 * η k)
    (δ := fun k => (420 * B / √(v k) + 212) / √s) (Gs := fun k d => stdCDF (√s * d / √(v k)))
    hTm hSm (fun k p => ?_) ?_
    (fun x => hG (by simpa using h2η.const_add x)) (fun x => hG (by simpa using h2η.const_sub x)) ?_
  · have h1 := abs_le.1 (hint k (p : Measure E))
    have h2 := abs_le.1 (hint k q)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · filter_upwards [hvlim.eventually (lt_mem_nhds hv)] with k hk
    exact kolmogorovBound_stickLaw_of_finite hs q (hc k) (hg k) hk
  · exact ((tendsto_const_nhds.div hsqrt hne).add_const 212).div_const _

end Stick

end CovarianceLoss.Intervention
