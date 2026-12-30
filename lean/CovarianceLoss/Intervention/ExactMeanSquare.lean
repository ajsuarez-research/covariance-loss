import CovarianceLoss.GaussianInterval.PastOccupation
import CovarianceLoss.Intervention.RefiningPartition
import Mathlib.Probability.Independence.InfinitePi
import CovarianceLoss.Intervention.IndependentVariance










namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]

 
theorem integral_sq_const_add_sum {ζ : ℕ → E → ℝ} (hm : ∀ i, Measurable (ζ i))
    (hζ : ∀ i, MemLp (ζ i) 2 P) (c : ℝ) (n : ℕ) :
    ∫ ω, (c + ∑ i ∈ range n, ζ i (ω i)) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) =
      (c + ∑ i ∈ range n, ∫ y, ζ i y ∂P) ^ 2 + ∑ i ∈ range n, Var[ζ i; P] := by
  set μ := Measure.infinitePi fun _ : ℕ => P
  have he (i : ℕ) : MeasurePreserving (fun ω : ℕ → E => ω i) μ P :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
  have hL (i : ℕ) : MemLp (fun ω : ℕ → E => ζ i (ω i)) 2 μ :=
    (hζ i).comp_measurePreserving (he i)
  have hS : MemLp (fun ω : ℕ → E => ∑ i ∈ range n, ζ i (ω i)) 2 μ :=
    memLp_finsetSum _ fun i _ => hL i
  have h1 := variance_eq_sub ((memLp_const c).add hS)
  have h2 : ∫ ω, (c + ∑ i ∈ range n, ζ i (ω i)) ∂μ = c + ∑ i ∈ range n, ∫ y, ζ i y ∂P := by
    rw [integral_add (integrable_const _) (hS.integrable (by norm_num)), integral_const,
      probReal_univ, one_smul, integral_finsetSum _ fun i _ => (hL i).integrable (by norm_num)]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [← (he i).map_eq, integral_map (he i).measurable.aemeasurable
      (hm i).aestronglyMeasurable]
  have h3 : Var[fun ω : ℕ → E => c + ∑ i ∈ range n, ζ i (ω i); μ] =
      ∑ i ∈ range n, Var[ζ i; P] := by
    rw [variance_const_add hS.aestronglyMeasurable]
    exact variance_sum_infinitePi hm hζ n
  have h6 : ∫ ω, (c + ∑ i ∈ range n, ζ i (ω i)) ^ 2 ∂μ =
      Var[fun ω : ℕ → E => c + ∑ i ∈ range n, ζ i (ω i); μ] +
        (∫ ω, (c + ∑ i ∈ range n, ζ i (ω i)) ∂μ) ^ 2 := by
    have h7 : Var[fun ω : ℕ → E => c + ∑ i ∈ range n, ζ i (ω i); μ] =
        ∫ ω, (c + ∑ i ∈ range n, ζ i (ω i)) ^ 2 ∂μ -
          (∫ ω, (c + ∑ i ∈ range n, ζ i (ω i)) ∂μ) ^ 2 := h1
    linarith
  rw [h6, h3, h2, add_comm]

section Nested

variable {Q₀ : Measure E} [IsProbabilityMeasure Q₀] {K : ℕ → Kernel E E} [∀ i, IsMarkovKernel (K i)]
  {a B : ℝ} {f : E → ℝ}

omit [IsProbabilityMeasure Q₀] [∀ i, IsMarkovKernel (K i)] in
theorem nestedOpinion_zero (ha : 0 < a) (x : Fin 0 → E) : nestedOpinion Q₀ K a 0 x = Q₀ := by
  rw [nestedOpinion_apply, univ_eq_empty, sum_empty, add_zero, Nat.cast_zero, add_zero,
    div_self ha.ne', ENNReal.ofReal_one, one_smul]

 
noncomputable def kernelDisplacement (K : ℕ → Kernel E E) (f : E → ℝ) (i : ℕ) (y : E) : ℝ :=
  ∫ z, f z ∂(K i y) - f y

omit [∀ i, IsMarkovKernel (K i)] in
theorem measurable_kernelDisplacement (hf : Measurable f) (i : ℕ) :
    Measurable (kernelDisplacement K f i) :=
  ((hf.stronglyMeasurable.integral_kernel (κ := K i)).measurable).sub hf

theorem abs_kernelDisplacement_le (hB : ∀ y, |f y| ≤ B) (i : ℕ) (y : E) :
    |kernelDisplacement K f i y| ≤ 2 * B := by
  have h1 := norm_integral_le_of_norm_le_const (μ := K i y) (f := f) (C := B) (ae_of_all _ hB)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  exact (abs_sub _ _).trans (by linarith [hB y])

 
theorem centering_eq_sum (ha : 0 < a) (hK : NestedKernels Q₀ K) (hf : Measurable f)
    (hB : ∀ y, |f y| ≤ B) {n : ℕ} (hn : 0 < n) (ω : ℕ → E) :
    (a + n) * (∫ y, f y ∂((nestedRule ha hK).opinion n (samplePrefix n ω)) -
        empiricalMean f n (samplePrefix n ω)) =
      a * ∫ y, f y ∂Q₀ + ∑ i ∈ range n, (kernelDisplacement K f i (ω i) - a / n * f (ω i)) := by
  have h1 := (nestedRule ha hK).telescoped_centering ha.le hf.stronglyMeasurable hB n ω
  have h2 : empiricalMean f n (samplePrefix n ω) = (n : ℝ)⁻¹ * ∑ i ∈ range n, f (ω i) :=
    congrArg ((n : ℝ)⁻¹ * ·) (Fin.sum_univ_eq_sum_range (fun i => f (ω i)) n)
  have h3 : (nestedRule ha hK).opinion 0 (samplePrefix 0 ω) = Q₀ := nestedOpinion_zero ha _
  have h4 (i : ℕ) : (nestedRule ha hK).displacement f i (samplePrefix i ω) (ω i) =
      kernelDisplacement K f i (ω i) := rfl
  simp only [smul_eq_mul, h3, h4] at h1
  have h5 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [h1, sum_sub_distrib, ← mul_sum, mul_sub]
  have h6 : a * empiricalMean f n (samplePrefix n ω) = a / n * ∑ i ∈ range n, f (ω i) := by
    rw [h2, ← mul_assoc, ← div_eq_mul_inv]
  rw [h6]
  ring



theorem integral_sq_centering_nestedRule (ha : 0 < a) (hK : NestedKernels Q₀ K)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) {n : ℕ} (hn : 0 < n) :
    ∫ ω, n * (∫ y, f y ∂((nestedRule ha hK).opinion n (samplePrefix n ω)) -
        empiricalMean f n (samplePrefix n ω)) ^ 2 ∂(Measure.infinitePi fun _ : ℕ => P) =
      n / (a + n) ^ 2 *
        ((a * (∫ y, f y ∂Q₀ - ∫ y, f y ∂P) +
            ∑ i ∈ range n, ∫ y, kernelDisplacement K f i y ∂P) ^ 2 +
          ∑ i ∈ range n, Var[fun y => kernelDisplacement K f i y - a / n * f y; P]) := by
  have hn' : (0 : ℝ) < a + n := by positivity
  have h5 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hR (i : ℕ) : MemLp (kernelDisplacement K f i) 2 P :=
    MemLp.of_bound (measurable_kernelDisplacement hf i).aestronglyMeasurable (2 * B)
      (ae_of_all _ (abs_kernelDisplacement_le hB i))
  have hfL : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
  have h1 := integral_sq_const_add_sum (P := P)
    (ζ := fun i y => kernelDisplacement K f i y - a / n * f y)
    (fun i => (measurable_kernelDisplacement hf i).sub (hf.const_mul _))
    (fun i => (hR i).sub (hfL.const_mul _)) (a * ∫ y, f y ∂Q₀) n
  have h2 (ω : ℕ → E) : n * (∫ y, f y ∂((nestedRule ha hK).opinion n (samplePrefix n ω)) -
      empiricalMean f n (samplePrefix n ω)) ^ 2 = n / (a + n) ^ 2 * (a * ∫ y, f y ∂Q₀ +
        ∑ i ∈ range n, (kernelDisplacement K f i (ω i) - a / n * f (ω i))) ^ 2 := by
    rw [← centering_eq_sum ha hK hf hB hn ω]
    field_simp
  simp_rw [h2]
  rw [integral_const_mul, h1]
  congr 3
  have h3 (i : ℕ) : ∫ y, (kernelDisplacement K f i y - a / n * f y) ∂P =
      ∫ y, kernelDisplacement K f i y ∂P - a / n * ∫ y, f y ∂P := by
    rw [integral_sub ((hR i).integrable (by norm_num)) ((hfL.integrable (by norm_num)).const_mul _),
      integral_const_mul]
  simp_rw [h3]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

end Nested

end CovarianceLoss.Intervention
