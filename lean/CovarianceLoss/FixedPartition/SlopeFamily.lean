import CovarianceLoss.FixedPartition.SlopeDomain
import CovarianceLoss.FixedPartition.UniformCalibration
















namespace CovarianceLoss.FixedPartition

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology

universe u v

section Family

variable {E : Type*} [MeasurableSpace E] {P : Measure E} {f g φ : E → ℝ} {B C G : ℝ}
  {c l u : ℝ} {D : Set ℝ}

 
def slopeFamily (P : Measure E) (g : E → ℝ) (D : Set ℝ) : Set (ProbabilityMeasure E) :=
  {R | ∃ c ∈ D, (R : Measure E) = scoreTilt P g c}

variable [IsProbabilityMeasure P]

 
noncomputable def slopeLaw (hg : IsBoundedScore P g G) (hD : D ⊆ slopeDomain P g) (c : D) :
    slopeFamily P g D :=
  ⟨⟨scoreTilt P g c, isProbabilityMeasure_scoreTilt_of_mem hg (hD c.2)⟩, c, c.2, rfl⟩

theorem slopeLaw_surjective (hg : IsBoundedScore P g G) (hD : D ⊆ slopeDomain P g) :
    Function.Surjective (slopeLaw hg hD) := by
  rintro ⟨R, c, hc, hR⟩
  exact ⟨⟨c, hc⟩, Subtype.ext (Subtype.ext hR.symm)⟩

theorem slopeFamily_nonempty (hg : IsBoundedScore P g G) (hD : D ⊆ slopeDomain P g)
    (hne : D.Nonempty) : (slopeFamily P g D).Nonempty :=
  hne.elim fun c hc => ⟨_, (slopeLaw hg hD ⟨c, hc⟩).2⟩

 
theorem iInf_slopeFamily (hg : IsBoundedScore P g G) (hD : D ⊆ slopeDomain P g)
    (V : Measure E → ℝ) :
    ⨅ R : slopeFamily P g D, V ((R : ProbabilityMeasure E) : Measure E) =
      ⨅ c : D, V (scoreTilt P g c) :=
  ((slopeLaw_surjective hg hD).iInf_comp fun R : slopeFamily P g D =>
    V ((R : ProbabilityMeasure E) : Measure E)).symm



theorem calibrationError_slopeFamily (hg : IsBoundedScore P g G) (hD : D ⊆ slopeDomain P g)
    (κ : ∀ n, Kernel (Fin n → E) ℝ) (n : ℕ) : calibrationError κ f (slopeFamily P g D) n =
      ⨆ c : D, ⨆ α : Ioo (0 : ℝ) 1, |lawCoverage κ f (scoreTilt P g c) n α - (1 - α)| :=
  ((slopeLaw_surjective hg hD).iSup_comp fun R : slopeFamily P g D => ⨆ α : Ioo (0 : ℝ) 1,
    |lawCoverage κ f ((R : ProbabilityMeasure E) : Measure E) n α - (1 - α)|).symm

 
theorem sq_integral_score_mul (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (hσ : 0 < Var[f; P]) (hcov : cov[φ, f; P] = Var[f; P]) :
    (∫ x, score P f x * φ x ∂P) ^ 2 = Var[f; P] := by
  rw [integral_score_mul hf hB hφ hC, hcov, Real.div_sqrt, Real.sq_sqrt hσ.le]



theorem variance_mul_le_variance_scoreTilt (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (hσ : 0 < Var[f; P])
    (hcov : cov[φ, f; P] = Var[f; P]) (hl : l ∈ slopeDomain P (score P f))
    (hu : u ∈ slopeDomain P (score P f)) (hc : c ∈ Icc l u) :
    Var[f; P] * ((u - c) * (c - l)) ≤ Var[φ; scoreTilt P (score P f) c] := by
  have h1 := mul_le_variance_scoreTilt (isBoundedScore_score hf hB hσ) hφ hC hl hu hc
  rwa [sq_integral_score_mul hf hB hφ hC hσ hcov] at h1



theorem variance_scoreTilt_of_sq_eq (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (hσ : 0 < Var[f; P]) (hcov : cov[φ, f; P] = Var[f; P]) {d : ℝ}
    (hd : ∀ x, φ x ^ 2 = d) (h0 : ∫ x, φ x ∂P = 0) (hc : c ∈ slopeDomain P (score P f)) :
    Var[φ; scoreTilt P (score P f) c] = d - Var[f; P] * c ^ 2 := by
  have hg := isBoundedScore_score hf hB hσ
  rw [variance_scoreTilt_of_mem hg hc hφ hC, h0]
  simp only [hd]
  rw [integral_mul_const, hg.mean, integral_const, probReal_univ, one_smul, zero_mul, mul_zero,
    add_zero, zero_add, mul_pow, sq_integral_score_mul hf hB hφ hC hσ hcov]
  ring

end Family

section Kernel

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {P Q₀ : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q₀] {K : Kernel E E} [IsMarkovKernel K] {a : ℝ}
  (ha : 0 < a) (hK : IsCellKernel Q₀ K) {f : E → ℝ} {B l u l' u' : ℝ} {D : Set ℝ}

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem integral_cellMean_eq_of_slopeFamily (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hσ : 0 < Var[f; P]) (hmean : ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P)
    (hcov : cov[cellMean K f, f; P] = Var[f; P]) (hD : D ⊆ slopeDomain P (score P f)) :
    ∀ R ∈ slopeFamily P (score P f) D,
      ∫ y, cellMean K f y ∂(R : Measure E) = ∫ y, f y ∂(R : Measure E) := by
  rintro R ⟨c, hc, hR⟩
  rw [hR]
  exact (criterion_iff_forall_slope hf hB (measurable_cellMean hf) (abs_cellMean_le hB) hσ).1
    ⟨hmean, hcov⟩ c (hD hc)



theorem tendsto_calibrationError_slopes (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hσ : 0 < Var[f; P]) (hmean : ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P)
    (hcov : cov[cellMean K f, f; P] = Var[f; P]) (hD : D ⊆ slopeDomain P (score P f))
    (hne : D.Nonempty) (hfloor : 0 < ⨅ s : D, Var[cellMean K f; scoreTilt P (score P f) s]) :
    Tendsto (calibrationError ((ofCellKernel ha hK).terminalLaw f) f
      (slopeFamily P (score P f) D)) atTop (𝓝 0) := by
  have hg := isBoundedScore_score hf hB hσ
  refine tendsto_calibrationError ha hK hf hB (slopeFamily_nonempty hg hD hne)
    (integral_cellMean_eq_of_slopeFamily hf hB hσ hmean hcov hD) ?_
  rw [iInf_slopeFamily hg hD fun R => Var[cellMean K f; R]]
  exact hfloor




theorem tendsto_calibrationError_interior_slopes (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hσ : 0 < Var[f; P]) (hmean : ∫ y, cellMean K f y ∂P = ∫ y, f y ∂P)
    (hcov : cov[cellMean K f, f; P] = Var[f; P]) (hl : l ∈ slopeDomain P (score P f))
    (hu : u ∈ slopeDomain P (score P f)) (hll : l < l') (hlu : l' ≤ u') (huu : u' < u) :
    Tendsto (calibrationError ((ofCellKernel ha hK).terminalLaw f) f
      (slopeFamily P (score P f) (Icc l' u'))) atTop (𝓝 0) := by
  have h1 : Icc l' u' ⊆ Icc l u := Icc_subset_Icc hll.le huu.le
  have h2 : (Icc l' u').Nonempty := nonempty_Icc.2 hlu
  have h3 := h2.to_subtype
  refine tendsto_calibrationError_slopes ha hK hf hB hσ hmean hcov
    (h1.trans (convex_slopeDomain.ordConnected.out hl hu)) h2 ?_
  refine lt_of_lt_of_le (mul_pos hσ (mul_pos (sub_pos.2 huu) (sub_pos.2 hll)))
    (le_ciInf fun s => ?_)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hσ.le) (variance_mul_le_variance_scoreTilt hf hB
    (measurable_cellMean hf) (abs_cellMean_le hB) hσ hcov hl hu (h1 s.2))
  exact mul_le_mul (by linarith [s.2.2]) (by linarith [s.2.1]) (by linarith)
    (by linarith [s.2.2])

end Kernel

section Partition

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {P : Measure E}
  [IsProbabilityMeasure P] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {J : Type v} [Fintype J]
  [MeasurableSpace J] [MeasurableSingletonClass J] (c : E → J) [hc : PositiveCells Q₀ c] {a : ℝ}
  (ha : 0 < a) {f : E → ℝ} {B l u : ℝ} {D : Set ℝ}




theorem uniform_calibration_slopes_iff (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hσ : 0 < Var[f; P])
    (hmean : ∫ y, cellMean (partitionKernel Q₀ c) f y ∂P = ∫ y, f y ∂P)
    (hcov : cov[cellMean (partitionKernel Q₀ c) f, f; P] = Var[f; P])
    (hD : D ⊆ slopeDomain P (score P f)) (hne : D.Nonempty) :
    Tendsto (calibrationError ((partitionRule Q₀ c ha).terminalLaw f) f
      (slopeFamily P (score P f) D)) atTop (𝓝 0) ↔
        0 < ⨅ s : D, Var[cellMean (partitionKernel Q₀ c) f; scoreTilt P (score P f) s] := by
  have hg := isBoundedScore_score hf hB hσ
  rw [uniform_calibration_iff Q₀ c ha hf hB (slopeFamily_nonempty hg hD hne)
    (integral_cellMean_eq_of_slopeFamily hf hB hσ hmean hcov hD),
    iInf_slopeFamily hg hD fun R => Var[cellMean (partitionKernel Q₀ c) f; R]]





theorem uniform_calibration_slopeDomain_iff (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hσ : 0 < Var[f; P])
    (hmean : ∫ y, cellMean (partitionKernel Q₀ c) f y ∂P = ∫ y, f y ∂P)
    (hcov : cov[cellMean (partitionKernel Q₀ c) f, f; P] = Var[f; P])
    (hlu : slopeDomain P (score P f) = Icc l u) :
    Tendsto (calibrationError ((partitionRule Q₀ c ha).terminalLaw f) f
      (slopeFamily P (score P f) (slopeDomain P (score P f)))) atTop (𝓝 0) ↔
        0 < Var[cellMean (partitionKernel Q₀ c) f; scoreTilt P (score P f) l] ∧
          0 < Var[cellMean (partitionKernel Q₀ c) f; scoreTilt P (score P f) u] := by
  have hne : (slopeDomain P (score P f)).Nonempty := ⟨0, zero_mem_slopeDomain⟩
  have h0 : (0 : ℝ) ∈ Icc l u := hlu ▸ zero_mem_slopeDomain
  have hl : l ∈ slopeDomain P (score P f) := by
    rw [hlu]
    exact ⟨le_rfl, h0.1.trans h0.2⟩
  have hu : u ∈ slopeDomain P (score P f) := by
    rw [hlu]
    exact ⟨h0.1.trans h0.2, le_rfl⟩
  have := hne.to_subtype
  rw [uniform_calibration_slopes_iff Q₀ c ha hf hB hσ hmean hcov Subset.rfl hne]
  have hbdd : BddBelow (range fun s : slopeDomain P (score P f) =>
      Var[cellMean (partitionKernel Q₀ c) f; scoreTilt P (score P f) s]) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact variance_nonneg _ _⟩
  constructor
  · intro h
    exact ⟨h.trans_le (ciInf_le hbdd ⟨l, hl⟩), h.trans_le (ciInf_le hbdd ⟨u, hu⟩)⟩
  · rintro ⟨h1, h2⟩
    refine (lt_min h1 h2).trans_le (le_ciInf fun s => ?_)
    exact min_le_variance_scoreTilt (isBoundedScore_score hf hB hσ) (measurable_cellMean hf)
      (abs_cellMean_le hB) hl hu (hlu ▸ s.2)

end Partition

end CovarianceLoss.FixedPartition
