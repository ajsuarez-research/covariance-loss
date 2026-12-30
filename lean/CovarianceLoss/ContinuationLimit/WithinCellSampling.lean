import CovarianceLoss.ContinuationLimit.WithinCellRemainder
import CovarianceLoss.GaussianProjections

















namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.SpectralCollapse
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

section Rows

variable {E : Type u} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]



theorem tendsto_map_sum_gaussianReal {ζ : ℕ → ℕ → E → ℝ} (hζ : ∀ n i, Measurable (ζ n i))
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hζb : ∀ n i y, |ζ n i y| ≤ b n)
    (hmean : ∀ n i, ∫ y, ζ n i y ∂P = 0) {v : ℝ≥0}
    (hv : Tendsto (fun n => ∑ i ∈ Finset.range n, ∫ y, ζ n i y ^ 2 ∂P) atTop (𝓝 (v : ℝ))) :
    Tendsto (fun n => ((Measure.infinitePi fun _ : ℕ => P).map
      fun ω => ∑ i ∈ Finset.range n, ζ n i (ω i)).toProbabilityMeasure) atTop
        (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  have hb0 (n : ℕ) : 0 ≤ b n := (abs_nonneg _).trans (hζb n 0 P.nonempty_of_neZero.some)
  have hL (n i : ℕ) (p : ℝ≥0∞) : MemLp (ζ n i) p P :=
    MemLp.of_bound (hζ n i).aestronglyMeasurable (b n) (ae_of_all _ (hζb n i))
  have hsq (n i : ℕ) : ∫ y, ζ n i y ^ 2 ∂P ≤ b n ^ 2 := by
    have h1 := norm_integral_le_of_norm_le_const (μ := P) (f := fun y => ζ n i y ^ 2)
      (C := b n ^ 2) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hζb n i y) 2)
    rw [probReal_univ, mul_one] at h1
    exact (Real.le_norm_self _).trans h1
  have hrow := tendsto_rowSum_gaussianReal (Q := fun n (_ : Fin n) => P)
    (Z := fun n (i : Fin n) => ζ n i) (c := fun n => b n + b n ^ 2) (v := v)
    (fun n i => hζ n i) (fun n i => hL n i 3) (by simpa using hb.add (hb.pow 2))
    (Eventually.of_forall fun n i => hmean n i)
    (Eventually.of_forall fun n i => (hsq n i).trans (le_add_of_nonneg_left (hb0 n)))
    (Eventually.of_forall fun n i => by
      have h1 : ∫ y, |ζ n i y| ^ 3 ∂P ≤ ∫ y, b n * ζ n i y ^ 2 ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
          ((hL n i 2).integrable_sq.const_mul _) (ae_of_all _ fun y => ?_)
        beta_reduce
        rw [pow_succ, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hζb n i y) (sq_nonneg _)
      rw [integral_const_mul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun y => sq_nonneg _))
      linarith [sq_nonneg (b n)])
    (hv.congr fun n => Finset.sum_range fun i => ∫ y, ζ n i y ^ 2 ∂P)
  refine hrow.congr fun n => Subtype.ext ?_
  have h0 : Measurable fun x : Fin n → E => ∑ i : Fin n, ζ n i (x i) :=
    Finset.measurable_fun_sum _ fun i _ => (hζ n i).comp (measurable_pi_apply i)
  change (Measure.pi fun _ : Fin n => P).map (fun x => ∑ i : Fin n, ζ n i (x i)) =
    (Measure.infinitePi fun _ : ℕ => P).map fun ω => ∑ i ∈ Finset.range n, ζ n i (ω i)
  rw [← map_samplePrefix P n, Measure.map_map h0 (measurable_samplePrefix n)]
  congr 1
  funext ω
  rw [Finset.sum_range]
  rfl

variable [StandardBorelSpace E] [Nonempty E]

 
theorem integral_norm_sq_sum {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {ζ : ℕ → E → F} (hζ : ∀ i, StronglyMeasurable (ζ i)) {b : ℝ}
    (hb : ∀ i y, ‖ζ i y‖ ≤ b) (hmean : ∀ i, ∫ y, ζ i y ∂P = 0) (n : ℕ) :
    ∫ ω, ‖∑ i ∈ Finset.range n, ζ i (ω i)‖ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) =
      ∑ i ∈ Finset.range n, ∫ y, ‖ζ i y‖ ^ 2 ∂P := by
  have h1 := integral_sq_centredSum (P := P) (g := fun i _ y => ζ i y) (C := b)
    (fun i => (hζ i).comp_measurable measurable_snd) (fun i _ y => hb i y) n
  simpa only [centredSum, nextVariance, nextMean, hmean, sub_zero, integral_const, probReal_univ,
    one_smul] using h1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]





theorem exists_gaussian_limit_sum {ζ : ℕ → ℕ → E → H} (hζ : ∀ n i, StronglyMeasurable (ζ n i))
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hζb : ∀ n i y, ‖ζ n i y‖ ≤ b n)
    (hmean : ∀ n i, ∫ y, ζ n i y ∂P = 0) {Ψ : E → H} (hΨ : MemLp Ψ 2 P)
    (hV : Tendsto (fun n => ∑ i ∈ Finset.range n, ∫ y, ‖ζ n i y‖ ^ 2 ∂P) atTop
      (𝓝 (featureVariance P Ψ)))
    (hv : ∀ u : H, Tendsto (fun n => ∑ i ∈ Finset.range n, ∫ y, ‖⟪u, ζ n i y⟫‖ ^ 2 ∂P) atTop
      (𝓝 (featureVariance P fun y => ⟪u, Ψ y⟫))) :
    ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ (∫ x, x ∂(G : Measure H)) = 0 ∧
      featureCovariance (G : Measure H) id = featureCovariance P Ψ ∧
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => ∑ i ∈ Finset.range n, ζ n i (ω i)) atTop id
        (fun _ => Measure.infinitePi fun _ : ℕ => P) (G : Measure H) := by
  set S := Measure.infinitePi fun _ : ℕ => P with hS
  set Z : ℕ → (ℕ → E) → H := fun n ω => ∑ i ∈ Finset.range n, ζ n i (ω i) with hZ
  have hZm (n : ℕ) : StronglyMeasurable (Z n) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ => (hζ n i).comp_measurable (measurable_pi_apply i)
  have hL (n : ℕ) : MemLp (Z n) 2 S := by
    refine MemLp.of_bound (hZm n).aestronglyMeasurable (∑ _i ∈ Finset.range n, b n)
      (ae_of_all _ fun ω => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hζb n i _)
  have hum (u : H) (n i : ℕ) : StronglyMeasurable fun y => ⟪u, ζ n i y⟫ :=
    stronglyMeasurable_inner_left (hζ n i) u
  have hub (u : H) (n i : ℕ) (y : E) : |⟪u, ζ n i y⟫| ≤ ‖u‖ * b n :=
    abs_inner_le_of_norm_le (hζb n i) u y
  have hu0 (u : H) (n i : ℕ) : ∫ y, ⟪u, ζ n i y⟫ ∂P = 0 := by
    rw [integral_inner (integrable_of_norm_le (hζ n i) (hζb n i) P), hmean, inner_zero_right]
  let μ : ℕ → ProbabilityMeasure H := fun n => (S.map (Z n)).toProbabilityMeasure
  obtain ⟨G, h1, h2, h3, -, h4⟩ := gaussian_limit_of_projections hΨ (μ := μ)
    (fun n => (memLp_map_measure_iff aestronglyMeasurable_id (hL n).aemeasurable).2 (hL n))
    (hV.congr fun n => by
      rw [Measure.coe_toProbabilityMeasure, integral_map (hL n).aemeasurable (by fun_prop)]
      exact (integral_norm_sq_sum (hζ n) (hζb n) (hmean n) n).symm)
    (fun u => (hv u).congr fun n => by
      rw [Measure.coe_toProbabilityMeasure, integral_map (hL n).aemeasurable (by fun_prop)]
      rw [← integral_norm_sq_sum (P := P) (ζ := fun i y => ⟪u, ζ n i y⟫) (hum u n) (hub u n)
        (hu0 u n) n]
      simp only [hZ, inner_sum, hS])
    (fun u => by
      have h := tendsto_map_sum_gaussianReal (P := P) (ζ := fun n i y => ⟪u, ζ n i y⟫)
        (fun n i => (hum u n i).measurable) (b := fun n => ‖u‖ * b n)
        (by simpa using hb.const_mul ‖u‖) (hub u) (hu0 u)
        (v := (featureVariance P fun y => ⟪u, Ψ y⟫).toNNReal) (by
          have h5 : 0 ≤ featureVariance P fun y => ⟪u, Ψ y⟫ := by
            rw [featureVariance_eq_variance (hΨ.const_inner (𝕜 := ℝ) u)]
            exact variance_nonneg _ _
          rw [Real.coe_toNNReal _ h5]
          simpa only [Real.norm_eq_abs, sq_abs] using hv u)
      refine h.congr fun n => ?_
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
        Measure.coe_toProbabilityMeasure,
        AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hL n).aemeasurable]
      refine congrArg (S.map ·) (funext fun ω => ?_)
      simp only [Function.comp_apply, hZ, inner_sum])
  refine ⟨G, h1, h2, h3, fun n => (hL n).aemeasurable, aemeasurable_id, ?_⟩
  have h5 : ((G : Measure H).map id).toProbabilityMeasure = G := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Measure.coe_toProbabilityMeasure, Measure.map_id]
  rw [h5]
  exact h4

end Rows

section Split

variable {E : Type u} [MeasurableSpace E] {J : Type v} {cell : E → J}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
 
theorem cellSmoothing_eq_cellAverage_add (P : Measure E) (κ : ℝ) (Φ : E → F) (y : E) :
    cellSmoothing cell P κ Φ y = cellAverage cell P Φ y + κ • cellDeviation cell P Φ y := by
  change κ • Φ y + (1 - κ) • cellAverage cell P Φ y =
    cellAverage cell P Φ y + κ • (Φ y - cellAverage cell P Φ y)
  module

variable {P : Measure E} [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) {Φ : E → F}
  {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B) (hΦ : StronglyMeasurable Φ)

include hP hB hΦ in
theorem inner_cellAverage (u : F) (y : E) :
    ⟪u, cellAverage cell P Φ y⟫ = cellAverage cell P (fun z => ⟪u, Φ z⟫) y := by
  have := cond_isProbabilityMeasure (hP (cell y))
  exact (integral_inner (integrable_of_norm_le hΦ hB _) u).symm

include hP hB hΦ in
theorem inner_cellDeviation (u : F) (y : E) :
    ⟪u, cellDeviation cell P Φ y⟫ = cellDeviation cell P (fun z => ⟪u, Φ z⟫) y := by
  rw [cellDeviation, inner_sub_right, inner_cellAverage hP hB hΦ]
  rfl

variable [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (hcell : Measurable cell)
include hP hB hΦ hcell

omit [CompleteSpace F] in
theorem integrable_inner_cellAverage_cellDeviation (w : F) :
    Integrable (fun y => ⟪cellAverage cell P Φ y - w, cellDeviation cell P Φ y⟫) P := by
  have ha := stronglyMeasurable_cellAverage hcell P Φ
  have hd := stronglyMeasurable_cellDeviation hcell hΦ P
  refine Integrable.of_bound ((ha.sub stronglyMeasurable_const).inner hd).aestronglyMeasurable
    ((B + ‖w‖) * (2 * B)) (ae_of_all _ fun y => (norm_inner_le_norm _ _).trans ?_)
  refine mul_le_mul ((norm_sub_le _ _).trans (by gcongr; exact norm_cellAverage_le hP hB y))
    (norm_cellDeviation_le hP hB y) (norm_nonneg _) ?_
  exact add_nonneg ((norm_nonneg _).trans (hB y)) (norm_nonneg _)

 
theorem integral_inner_cellAverage_cellDeviation (w : F) :
    ∫ y, ⟪cellAverage cell P Φ y - w, cellDeviation cell P Φ y⟫ ∂P = 0 := by
  have hd := stronglyMeasurable_cellDeviation hcell hΦ P
  rw [integral_eq_sum_smul_cond hcell P hP
    (integrable_inner_cellAverage_cellDeviation hP hB hΦ hcell w)]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := cond_isProbabilityMeasure (hP j)
  have h1 : (fun y => ⟪cellAverage cell P Φ y - w, cellDeviation cell P Φ y⟫)
      =ᵐ[P[|cell ⁻¹' {j}]]
        fun y => ⟪∫ z, Φ z ∂P[|cell ⁻¹' {j}] - w, cellDeviation cell P Φ y⟫ := by
    filter_upwards [ae_cond_mem (hcell (measurableSet_singleton j))] with y hy
    have h2 : cell y = j := hy
    rw [show cellAverage cell P Φ y = ∫ z, Φ z ∂P[|cell ⁻¹' {cell y}] from rfl, h2]
  rw [integral_congr_ae h1,
    integral_inner (integrable_of_norm_le hd (norm_cellDeviation_le hP hB) _),
    integral_cond_cellDeviation hP hB hcell hΦ P (hP j), sub_self, inner_zero_right, smul_zero]

 
theorem integral_norm_sq_cellSplit (α β : ℝ) :
    ∫ y, ‖α • (cellAverage cell P Φ y - ∫ z, Φ z ∂P) + β • cellDeviation cell P Φ y‖ ^ 2 ∂P =
      α ^ 2 * ∫ y, ‖cellAverage cell P Φ y - ∫ z, Φ z ∂P‖ ^ 2 ∂P +
        β ^ 2 * ∫ y, ‖cellDeviation cell P Φ y‖ ^ 2 ∂P := by
  have h1 : MemLp (fun y => cellAverage cell P Φ y - ∫ z, Φ z ∂P) 2 P :=
    (memLp_two_of_norm_le (stronglyMeasurable_cellAverage hcell P Φ)
      (norm_cellAverage_le hP hB) P).sub (memLp_const _)
  have h2 : MemLp (cellDeviation cell P Φ) 2 P :=
    memLp_two_of_norm_le (stronglyMeasurable_cellDeviation hcell hΦ P)
      (norm_cellDeviation_le hP hB) P
  have i1 : Integrable (fun y => α ^ 2 * ‖cellAverage cell P Φ y - ∫ z, Φ z ∂P‖ ^ 2) P :=
    h1.norm.integrable_sq.const_mul _
  have i2 : Integrable (fun y => 2 * (α * β) *
      ⟪cellAverage cell P Φ y - ∫ z, Φ z ∂P, cellDeviation cell P Φ y⟫) P :=
    (integrable_inner_cellAverage_cellDeviation hP hB hΦ hcell _).const_mul _
  have i3 : Integrable (fun y => β ^ 2 * ‖cellDeviation cell P Φ y‖ ^ 2) P :=
    h2.norm.integrable_sq.const_mul _
  have i4 : Integrable (fun y => α ^ 2 * ‖cellAverage cell P Φ y - ∫ z, Φ z ∂P‖ ^ 2 +
      2 * (α * β) * ⟪cellAverage cell P Φ y - ∫ z, Φ z ∂P, cellDeviation cell P Φ y⟫) P := i1.add i2
  have h3 (y : E) :
      ‖α • (cellAverage cell P Φ y - ∫ z, Φ z ∂P) + β • cellDeviation cell P Φ y‖ ^ 2 =
        α ^ 2 * ‖cellAverage cell P Φ y - ∫ z, Φ z ∂P‖ ^ 2 +
          2 * (α * β) * ⟪cellAverage cell P Φ y - ∫ z, Φ z ∂P, cellDeviation cell P Φ y⟫ +
            β ^ 2 * ‖cellDeviation cell P Φ y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  simp only [h3]
  rw [integral_add i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_inner_cellAverage_cellDeviation hP hB hΦ hcell, mul_zero, add_zero]

 
theorem featureVariance_cellSmoothing_eq (κ : ℝ) :
    featureVariance P (cellSmoothing cell P κ Φ) =
      ∫ y, ‖cellAverage cell P Φ y - ∫ z, Φ z ∂P‖ ^ 2 ∂P +
        κ ^ 2 * ∫ y, ‖cellDeviation cell P Φ y‖ ^ 2 ∂P := by
  have h1 : MemLp (cellAverage cell P Φ) 2 P :=
    memLp_two_of_norm_le (stronglyMeasurable_cellAverage hcell P Φ) (norm_cellAverage_le hP hB) P
  have h2 : MemLp (cellDeviation cell P Φ) 2 P :=
    memLp_two_of_norm_le (stronglyMeasurable_cellDeviation hcell hΦ P)
      (norm_cellDeviation_le hP hB) P
  have h3 : cellSmoothing cell P κ Φ =
      fun y => cellAverage cell P Φ y + κ • cellDeviation cell P Φ y :=
    funext fun y => cellSmoothing_eq_cellAverage_add P κ Φ y
  have i1 : Integrable (cellAverage cell P Φ) P := h1.integrable (by norm_num)
  have i2 : Integrable (fun y => κ • cellDeviation cell P Φ y) P :=
    (h2.integrable (by norm_num)).smul κ
  have h4 : ∫ y, (cellAverage cell P Φ y + κ • cellDeviation cell P Φ y) ∂P = ∫ z, Φ z ∂P := by
    rw [integral_add i1 i2, integral_smul, integral_cellDeviation hP hB hcell hΦ, smul_zero,
      add_zero, integral_cellAverage hP hB hcell hΦ]
  have h5 := integral_norm_sq_cellSplit hP hB hΦ hcell 1 κ
  rw [one_pow, one_mul] at h5
  rw [h3, featureVariance_eq (Φ := fun y => cellAverage cell P Φ y + κ • cellDeviation cell P Φ y)
    (h1.add (h2.const_smul κ)), h4, ← h5]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  rw [one_smul, add_sub_right_comm]

end Split

section Covariance

variable {E : Type u} [MeasurableSpace E] {J : Type v} {cell : E → J} [Fintype J]
  [MeasurableSpace J] [MeasurableSingletonClass J] (hcell : Measurable cell)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {P : Measure E} [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) {Φ : E → H} {B : ℝ}
  (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
include hcell hP hΦ hB

omit [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [CompleteSpace H] in
theorem memLp_two_cellSmoothing (κ : ℝ) : MemLp (cellSmoothing cell P κ Φ) 2 P := by
  have h1 : MemLp (cellAverage cell P Φ) 2 P :=
    memLp_two_of_norm_le (stronglyMeasurable_cellAverage hcell P Φ) (norm_cellAverage_le hP hB) P
  have h2 : MemLp (cellDeviation cell P Φ) 2 P :=
    memLp_two_of_norm_le (stronglyMeasurable_cellDeviation hcell hΦ P)
      (norm_cellDeviation_le hP hB) P
  have h3 : cellSmoothing cell P κ Φ =
      fun y => cellAverage cell P Φ y + κ • cellDeviation cell P Φ y :=
    funext fun y => cellSmoothing_eq_cellAverage_add P κ Φ y
  rw [h3]
  exact h1.add (h2.const_smul κ)

 
theorem inner_covariance_self (u : H) :
    ⟪betweenCovariance cell P Φ u, u⟫ =
        ∫ y, ‖cellAverage cell P (fun z => ⟪u, Φ z⟫) y - ∫ z, ⟪u, Φ z⟫ ∂P‖ ^ 2 ∂P ∧
      ⟪withinCovariance cell P Φ u, u⟫ =
        ∫ y, ‖cellDeviation cell P (fun z => ⟪u, Φ z⟫) y‖ ^ 2 ∂P := by
  have h1 (κ : ℝ) := featureVariance_cellSmoothing_eq (cell := cell) hP
    (abs_inner_le_of_norm_le hB u) (stronglyMeasurable_inner_left hΦ u) hcell κ
  have h2 {κ : ℝ} (h0 : 0 ≤ κ) (h3 : κ ≤ 1) : ⟪betweenCovariance cell P Φ u, u⟫ +
      κ ^ 2 * ⟪withinCovariance cell P Φ u, u⟫ =
        featureVariance P (cellSmoothing cell P κ fun z => ⟪u, Φ z⟫) := by
    have h4 := featureCovariance_diagonal (memLp_two_cellSmoothing hcell hP hΦ hB κ) u
    simp only [inner_cellSmoothing hP κ hΦ hB u] at h4
    rw [← h4, featureCovariance_cellSmoothing hcell hP hΦ hB h0 h3, add_apply, smul_apply,
      inner_add_left, real_inner_smul_left]
  have h5 := (h2 le_rfl zero_le_one).trans (h1 0)
  have h6 := (h2 zero_le_one le_rfl).trans (h1 1)
  constructor <;> linarith

 
theorem featureCovariance_cellSmoothing_real (κ : ℝ) :
    featureCovariance P (cellSmoothing cell P κ Φ) =
      betweenCovariance cell P Φ + κ ^ 2 • withinCovariance cell P Φ := by
  have hpos : (betweenCovariance cell P Φ + κ ^ 2 • withinCovariance cell P Φ).IsPositive :=
    (isPositive_betweenCovariance cell P Φ).add
      ((isPositive_withinCovariance cell P Φ).smul_of_nonneg (sq_nonneg κ))
  have h (u : H) : ⟪featureCovariance P (cellSmoothing cell P κ Φ) u, u⟫ =
      ⟪(betweenCovariance cell P Φ + κ ^ 2 • withinCovariance cell P Φ) u, u⟫ := by
    obtain ⟨h1, h2⟩ := inner_covariance_self hcell hP hΦ hB u
    rw [featureCovariance_diagonal (memLp_two_cellSmoothing hcell hP hΦ hB κ)]
    simp only [inner_cellSmoothing hP κ hΦ hB u]
    rw [featureVariance_cellSmoothing_eq (cell := cell) hP (abs_inner_le_of_norm_le hB u)
      (stronglyMeasurable_inner_left hΦ u) hcell κ, add_apply, smul_apply, inner_add_left,
      real_inner_smul_left, h1, h2]
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
  rw [real_polarize _ (featureCovariance_positive P _) u v, real_polarize _ hpos u v, h, h, h]

end Covariance

section Terms

variable {E : Type u} [MeasurableSpace E] {J : Type v} {cell : E → J} {a c : ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

 
noncomputable def samplingTerm (a c : ℝ) (cell : E → J) (P : Measure E) (Φ : E → F) (n i : ℕ)
    (y : E) : F :=
  √(n : ℝ) • ((a + n)⁻¹ • (cellAverage cell P Φ y - ∫ z, Φ z ∂P) +
    (decay a c n * refreshWeight a c i) • cellDeviation cell P Φ y)

variable {P : Measure E} [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) {Φ : E → F}
  {B : ℝ} (hB : ∀ y, ‖Φ y‖ ≤ B) (hΦ : StronglyMeasurable Φ)

include hP hB hΦ in
theorem inner_samplingTerm (a c : ℝ) (u : F) (n i : ℕ) (y : E) :
    ⟪u, samplingTerm a c cell P Φ n i y⟫ =
      samplingTerm a c cell P (fun z => ⟪u, Φ z⟫) n i y := by
  rw [samplingTerm, samplingTerm, real_inner_smul_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_sub_right, inner_cellAverage hP hB hΦ,
    inner_cellDeviation hP hB hΦ, integral_inner (integrable_of_norm_le hΦ hB P)]
  rfl

omit [CompleteSpace F] in
include hP hB in
 
theorem exists_norm_samplingTerm_le (ha : 0 < a) (hc : 1 / 2 < c) (hc1 : c ≤ 1) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ n i y, ‖samplingTerm a c cell P Φ n i y‖ ≤ b n := by
  obtain ⟨W, hW0, hW⟩ := exists_refreshWeight_bound ha hc1
  refine ⟨fun n => √(n : ℝ) * decay a 1 n * (a⁻¹ * (2 * B)) +
    √(n : ℝ) * decay a c n * (W * (2 * B)), ?_, fun n i y => ?_⟩
  · simpa using ((tendsto_sqrt_mul_decay ha (by norm_num) le_rfl).mul_const (a⁻¹ * (2 * B))).add
      ((tendsto_sqrt_mul_decay ha hc hc1).mul_const (W * (2 * B)))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y)
  have h0 : 0 < a + n := by positivity
  have h1 : ‖∫ z, Φ z ∂P‖ ≤ B := by
    have h2 := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h2
  have h3 : ‖cellAverage cell P Φ y - ∫ z, Φ z ∂P‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by linarith [norm_cellAverage_le hP hB y])
  have hd := (decay_pos ha hc1 n).le
  have h4 : decay a 1 n * a⁻¹ = (a + n)⁻¹ := by
    rw [decay_one ha]
    field_simp
  rw [samplingTerm, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h5 : ‖(a + n)⁻¹ • (cellAverage cell P Φ y - ∫ z, Φ z ∂P) +
      (decay a c n * refreshWeight a c i) • cellDeviation cell P Φ y‖ ≤
        decay a 1 n * a⁻¹ * (2 * B) + decay a c n * W * (2 * B) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [h4, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
      exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 h0.le)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hW i) hd) (norm_cellDeviation_le hP hB y)
        (norm_nonneg _) (mul_nonneg hd hW0)
  exact (mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)).trans (le_of_eq (by ring))

variable [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (hcell : Measurable cell)
include hΦ hcell

omit [CompleteSpace F] [IsProbabilityMeasure P] in
theorem stronglyMeasurable_samplingTerm (n i : ℕ) :
    StronglyMeasurable (samplingTerm a c cell P Φ n i) :=
  ((((stronglyMeasurable_cellAverage hcell P Φ).sub stronglyMeasurable_const).const_smul _).add
    ((stronglyMeasurable_cellDeviation hcell hΦ P).const_smul _)).const_smul _

include hP hB

theorem integral_samplingTerm (n i : ℕ) : ∫ y, samplingTerm a c cell P Φ n i y ∂P = 0 := by
  have i0 : Integrable (cellAverage cell P Φ) P := integrable_of_norm_le
    (stronglyMeasurable_cellAverage hcell P Φ) (norm_cellAverage_le hP hB) P
  have i1 : Integrable (fun y => (a + n)⁻¹ • (cellAverage cell P Φ y - ∫ z, Φ z ∂P)) P :=
    (i0.sub (integrable_const _)).smul _
  have i2 : Integrable (fun y =>
      (decay a c n * refreshWeight a c i) • cellDeviation cell P Φ y) P :=
    (integrable_of_norm_le (stronglyMeasurable_cellDeviation hcell hΦ P)
      (norm_cellDeviation_le hP hB) P).smul _
  simp only [samplingTerm]
  rw [integral_smul, integral_add i1 i2, integral_smul, integral_smul,
    integral_sub i0 (integrable_const _), integral_cellAverage hP hB hcell hΦ, integral_const,
    probReal_univ, one_smul, sub_self, smul_zero, integral_cellDeviation hP hB hcell hΦ, smul_zero,
    add_zero, smul_zero]



theorem tendsto_sum_integral_norm_sq_samplingTerm (ha : 0 < a) (hc : 1 / 2 < c) (hc1 : c ≤ 1) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, ∫ y, ‖samplingTerm a c cell P Φ n i y‖ ^ 2 ∂P) atTop
      (𝓝 (featureVariance P (cellSmoothing cell P (c / √(2 * c - 1)) Φ))) := by
  have hκ : (0 : ℝ) < 2 * c - 1 := by linarith
  rw [featureVariance_cellSmoothing_eq hP hB hΦ hcell, div_pow, Real.sq_sqrt hκ.le]
  set Vb := ∫ y, ‖cellAverage cell P Φ y - ∫ z, Φ z ∂P‖ ^ 2 ∂P with hVb
  set Vw := ∫ y, ‖cellDeviation cell P Φ y‖ ^ 2 ∂P with hVw
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) / (n + a)) ^ 2 * Vb) atTop (𝓝 Vb) := by
    simpa using ((tendsto_natCast_div_add_atTop a).pow 2).mul_const Vb
  have h2 := (tendsto_mul_decay_sq_mul_sum ha hc hc1
    (tendsto_const_nhds (x := (1 : ℝ)))).mul_const Vw
  rw [mul_one] at h2
  refine (h1.add h2).congr fun n => ?_
  have h3 (i : ℕ) : ∫ y, ‖samplingTerm a c cell P Φ n i y‖ ^ 2 ∂P =
      n * (((a + n)⁻¹) ^ 2 * Vb + (decay a c n * refreshWeight a c i) ^ 2 * Vw) := by
    simp only [samplingTerm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [integral_const_mul, integral_norm_sq_cellSplit hP hB hΦ hcell, mul_pow]
  simp only [h3]
  have h4 : ∑ i ∈ Finset.range n, (decay a c n * refreshWeight a c i) ^ 2 * Vw =
      decay a c n ^ 2 * (∑ i ∈ Finset.range n, refreshWeight a c i ^ 2 * 1) * Vw := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    h4, add_comm (n : ℝ) a]
  ring

end Terms

section Limit

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {J : Type v}
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {cell : E → J} {a c : ℝ}
  {R : HarmonicRule E a} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (h : SmoothsWithinCells R cell c) (hcell : Measurable cell) (hc : 1 / 2 < c) (hc1 : c ≤ 1)
  (ha : 0 < a) {P : Measure E} [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0) {Φ : E → H}
  {B : ℝ} (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
include h hcell hc hc1 ha hP hΦ hB




theorem SmoothsWithinCells.exists_sampling_limit :
    ∃ N : ProbabilityMeasure H, IsGaussian (N : Measure H) ∧ (∫ x, x ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id =
        betweenCovariance cell P Φ + (c ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ ∧
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
        √(n : ℝ) • (∫ z, Φ z ∂R.opinion n (samplePrefix n ω) - ∫ z, Φ z ∂P)) atTop id
          (fun _ => Measure.infinitePi fun _ : ℕ => P) (N : Measure H) := by
  have hκ : (0 : ℝ) < 2 * c - 1 := by linarith
  obtain ⟨b, hb, hζb⟩ := exists_norm_samplingTerm_le (cell := cell) hP hB ha hc hc1
  obtain ⟨N, h1, h2, h3, h4⟩ := exists_gaussian_limit_sum
    (stronglyMeasurable_samplingTerm (a := a) (c := c) hΦ hcell) hb hζb
    (integral_samplingTerm hP hB hΦ hcell)
    (memLp_two_cellSmoothing hcell hP hΦ hB (c / √(2 * c - 1)))
    (tendsto_sum_integral_norm_sq_samplingTerm hP hB hΦ hcell ha hc hc1) fun u => by
      simp only [inner_samplingTerm hP hB hΦ, inner_cellSmoothing hP _ hΦ hB]
      exact tendsto_sum_integral_norm_sq_samplingTerm hP (abs_inner_le_of_norm_le hB u)
        (stronglyMeasurable_inner_left hΦ u) hcell ha hc hc1
  refine ⟨N, h1, h2, ?_, ?_⟩
  · rw [h3, featureCovariance_cellSmoothing_real hcell hP hΦ hB, div_pow, Real.sq_sqrt hκ.le]
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ id h4 ?_ fun n => ?_
  · refine (h.tendstoInMeasure_remainder hcell (by linarith) hc1 ha hP hΦ hB hc).congr_left
      fun n => ae_of_all _ fun ω => ?_
    simp only [Pi.sub_apply, samplingTerm, Finset.smul_sum]
  · exact ((((hΦ.integral_kernel (κ := R.opinion n)).comp_measurable (measurable_samplePrefix
      n)).sub stronglyMeasurable_const).const_smul _).measurable.aemeasurable



theorem SmoothsWithinCells.tendstoInDistribution_inner (ℓ : H) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
        √(n : ℝ) * (∫ z, ⟪ℓ, Φ z⟫ ∂R.opinion n (samplePrefix n ω) - ∫ z, ⟪ℓ, Φ z⟫ ∂P)) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => P)
      (gaussianReal 0 (⟪betweenCovariance cell P Φ ℓ, ℓ⟫ +
        c ^ 2 / (2 * c - 1) * ⟪withinCovariance cell P Φ ℓ, ℓ⟫).toNNReal) := by
  have hκ : (0 : ℝ) < 2 * c - 1 := by linarith
  obtain ⟨N, h1, h2, h3, h4⟩ := h.exists_sampling_limit hcell hc hc1 ha hP hΦ hB
  have h5 : featureCovariance (N : Measure H) id =
      featureCovariance P (cellSmoothing cell P (c / √(2 * c - 1)) Φ) := by
    rw [h3, featureCovariance_cellSmoothing_real hcell hP hΦ hB, div_pow, Real.sq_sqrt hκ.le]
  have hL := memLp_two_cellSmoothing hcell hP hΦ hB (c / √(2 * c - 1))
  have h6 := HarmonicRule.inner_feature_gaussian hL h2 h5 ℓ
  rw [← featureCovariance_diagonal hL, ← h5, h3, add_apply, smul_apply, inner_add_left,
    real_inner_smul_left] at h6
  have h7 : Continuous fun z : H => ⟪ℓ, z⟫ := by fun_prop
  have h8 := TendstoInDistribution.continuous_comp h7 h4
  have h9 : (fun (n : ℕ) (ω : ℕ → E) => √(n : ℝ) *
      (∫ z, ⟪ℓ, Φ z⟫ ∂R.opinion n (samplePrefix n ω) - ∫ z, ⟪ℓ, Φ z⟫ ∂P)) = fun (n : ℕ) =>
        (fun z : H => ⟪ℓ, z⟫) ∘ fun (ω : ℕ → E) =>
          √(n : ℝ) • (∫ z, Φ z ∂R.opinion n (samplePrefix n ω) - ∫ z, Φ z ∂P) := by
    funext n ω
    rw [Function.comp_apply, real_inner_smul_right, inner_sub_right,
      integral_inner (integrable_of_norm_le hΦ hB _),
      integral_inner (integrable_of_norm_le hΦ hB P)]
  rw [h9]
  refine ⟨h8.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert h8.tendsto using 2
  apply ProbabilityMeasure.toMeasure_injective
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure, Measure.map_id, ← h6]
  rfl

omit h ha in



theorem withinCellRule_sampling_limit (ha : 0 < a) (q₀ : ProbabilityMeasure E)
    (h0 : ∀ j, (q₀ : Measure E) (cell ⁻¹' {j}) ≠ 0) :
    ∃ N : ProbabilityMeasure H, IsGaussian (N : Measure H) ∧ (∫ x, x ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id =
        betweenCovariance cell P Φ + (c ^ 2 / (2 * c - 1)) • withinCovariance cell P Φ ∧
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) => √(n : ℝ) •
        (∫ z, Φ z ∂(withinCellRule ha q₀ hcell (one_half_pos.trans hc).le hc1).opinion n
          (samplePrefix n ω) - ∫ z, Φ z ∂P)) atTop id
          (fun _ => Measure.infinitePi fun _ : ℕ => P) (N : Measure H) :=
  (smoothsWithinCells_withinCellRule ha q₀ hcell (one_half_pos.trans hc).le hc1
    h0).exists_sampling_limit hcell hc hc1 ha hP hΦ hB

end Limit

end CovarianceLoss.ContinuationLimit
