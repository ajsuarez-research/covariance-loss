import CovarianceLoss.MetropolisSequences.ConditionalImages
import CovarianceLoss.MetropolisSequences.RowLimits











namespace CovarianceLoss.MetropolisSequences

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.PersistentCoverage
open CovarianceLoss.StationaryPrediction CovarianceLoss.GeneralGains
open scoped ENNReal Topology Matrix

universe u

variable {E : Type u} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  {ι : Type*} {φ : ι → E → ℝ} {P : Measure (ℕ → E)} [IsProbabilityMeasure P]
  {Q : ∀ n, Kernel (Fin n → E) E} [∀ n, IsMarkovKernel (Q n)] {M : Kernel (ℕ → E) E}
  [IsMarkovKernel M] {K : ∀ n, Kernel ((Fin n → E) × E) E} [∀ n, IsMarkovKernel (K n)]
  {γ b : ℕ → ℝ} {c : ℝ}



noncomputable def stepCovariance (Q : ∀ n, Kernel (Fin n → E) E)
    (K : ∀ n, Kernel ((Fin n → E) × E) E) (φ : ι → E → ℝ) (n : ℕ) (x : Fin n → E) :
    Matrix ι ι ℝ :=
  limitCovariance ((K n).sectR x) (Q n x) φ

 
theorem ae_tendsto_stepCovariance (hM : IsDirectingMeasure P Q M) {L : (ℕ → E) → Kernel E E}
    [∀ ω, IsMarkovKernel (L ω)] (hL : ∀ᵐ ω ∂P, ∀ y, (M ω).real {y} ≠ 0 → ∀ z, Tendsto (fun n =>
      (K n (samplePrefix n ω, y)).real {z}) atTop (𝓝 ((L ω y).real {z})))
    (hC : ∀ i, ∃ C, ∀ y, |φ i y| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n => stepCovariance Q K φ n (samplePrefix n ω)) atTop
      (𝓝 (limitCovariance (L ω) (M ω) φ)) := by
  filter_upwards [ae_tendsto_mass hM, hL] with ω h1 h2
  exact tendsto_limitCovariance (κ := fun n => (K n).sectR (samplePrefix n ω)) h1 h2 hC

variable [Fintype ι]

omit [IsProbabilityMeasure P] in
 
theorem ae_posSemidef_stepCovariance (h : GainRecursion P Q K γ)
    (hC : ∀ i, ∃ C, ∀ y, |φ i y| ≤ C) :
    ∀ᵐ ω ∂P, ∀ n, (stepCovariance Q K φ n (samplePrefix n ω)).PosSemidef := by
  have hm (i : ι) : Measurable (φ i) := measurable_of_countable _
  choose B hB using hC
  have hC' (i : ι) (y : E) : |φ i y| ≤ ∑ j, |B j| :=
    ((hB i y).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    ae_rowCovariance_eq h (fun i => ⟨B i, hB i⟩) i j] with ω hω n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => ?_)
    fun u => ?_
  · rw [star_trivial]
    exact (hω j i n).symm.trans ((rowCovariance_comm _ _ n ω).trans (hω i j n))
  · have h1 : u ⬝ᵥ stepCovariance Q K φ n (samplePrefix n ω) *ᵥ u =
        rowCovariance Q K (fun y => ∑ i, u i * φ i y) (fun y => ∑ i, u i * φ i y) n ω := by
      rw [rowCovariance_sum hm hC']
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hω i j n, stepCovariance]
      ring
    have h2 (y : E) : |∑ i, u i * φ i y| ≤ ∑ i, |u i| * ∑ j, |B j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC' i y) (abs_nonneg _)
    rw [star_trivial, h1]
    exact (rowCovariance_self_mem h2 n ω).1

variable [DecidableEq ι] [Nonempty E]




theorem ae_tendsto_condLaw_standardized (h : GainRecursion P Q K γ) (hb : IsScale γ b c)
    (hM : IsDirectingMeasure P Q M) {L : (ℕ → E) → Kernel E E} [∀ ω, IsMarkovKernel (L ω)]
    (hL : ∀ᵐ ω ∂P, ∀ y, (M ω).real {y} ≠ 0 → ∀ z, Tendsto (fun n =>
      (K n (samplePrefix n ω, y)).real {z}) atTop (𝓝 ((L ω y).real {z})))
    (hC : ∀ i, ∃ C, ∀ y, |φ i y| ≤ C) {κ : ∀ n, Kernel (Fin n → E) (EuclideanSpace ℝ ι)}
    [∀ n, IsMarkovKernel (κ n)] (hκ : ∀ n, HasCondDistrib
      (fun ω => whitening (stepCovariance Q K φ n (samplePrefix n ω)) (limitErrors Q M b φ n ω))
      (samplePrefix n) (κ n) P) :
    ∀ᵐ ω ∂P, (limitCovariance (L ω) (M ω) φ).PosDef →
      Tendsto (fun n => (κ n (samplePrefix n ω)).toProbabilityMeasure) atTop
        (𝓝 (multivariateGaussian 0 (c • (1 : Matrix ι ι ℝ))).toProbabilityMeasure) := by
  let κ₁ (n : ℕ) : Kernel (Fin n → E) (EuclideanSpace ℝ ι) :=
    condDistrib (limitErrors Q M b φ n) (samplePrefix n) P
  have h1 (n : ℕ) : HasCondDistrib (limitErrors Q M b φ n) (samplePrefix n) (κ₁ n) P :=
    hasCondDistrib_condDistrib (measurable_samplePrefix n).aemeasurable
      (measurable_limitErrors n).aemeasurable
  have hg (n : ℕ) : Measurable fun p : (Fin n → E) × EuclideanSpace ℝ ι =>
      whitening (stepCovariance Q K φ n p.1) p.2 := by
    refine measurable_from_prod_countable_right fun x => ?_
    exact (whitening (stepCovariance Q K φ n x)).continuous.measurable
  have h2 : ∀ᵐ ω ∂P, ∀ n, κ n (samplePrefix n ω) = (κ₁ n (samplePrefix n ω)).map
      (whitening (stepCovariance Q K φ n (samplePrefix n ω))) := by
    refine ae_all_iff.2 fun n => ?_
    have := isMarkovKernel_imageKernel (κ := κ₁ n) (hg n)
    filter_upwards [ae_eq_of_hasCondDistrib (hκ n) (hasCondDistrib_image (h1 n) (hg n))] with ω hω
    rw [hω, imageKernel_apply (hg n)]
  filter_upwards [ae_tendsto_condLaw_of_rows h hb hM hL hC h1, ae_tendsto_stepCovariance hM hL hC,
    ae_posSemidef_stepCovariance h hC, h2] with ω h3 h4 h5 h6 h7
  have h8 := tendsto_map_whitening hb.nonneg h5 h7 h4 h3.2
  refine h8.congr fun n => ?_
  exact Subtype.ext (h6 n).symm

end CovarianceLoss.MetropolisSequences
