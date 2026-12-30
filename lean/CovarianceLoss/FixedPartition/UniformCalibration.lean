import CovarianceLoss.FixedPartition.ModalEvent
import CovarianceLoss.FixedPartition.RowLimits
import CovarianceLoss.FixedPartition.UniformLevels






















namespace CovarianceLoss.FixedPartition

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal NNReal Topology

universe u v

section Error

variable {E : Type*} [MeasurableSpace E] (κ : ∀ n, Kernel (Fin n → E) ℝ) (f : E → ℝ)

 
noncomputable def lawCoverage (R : Measure E) (n : ℕ) (α : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin n => R).real {x | ∫ y, f y ∂R ∈ equalTailed (κ n x) α}



noncomputable def calibrationError (ℛ : Set (ProbabilityMeasure E)) (n : ℕ) : ℝ :=
  ⨆ R : ℛ, ⨆ α : Ioo (0 : ℝ) 1,
    |lawCoverage κ f ((R : ProbabilityMeasure E) : Measure E) n α - (1 - α)|

 
noncomputable def levelError (ℛ : Set (ProbabilityMeasure E)) (n : ℕ) (α : ℝ) : ℝ :=
  ⨆ R : ℛ, |lawCoverage κ f ((R : ProbabilityMeasure E) : Measure E) n α - (1 - α)|

variable {κ f} {ℛ : Set (ProbabilityMeasure E)} {n : ℕ} {α : ℝ}

theorem lawCoverage_nonneg (R : Measure E) : 0 ≤ lawCoverage κ f R n α :=
  measureReal_nonneg

theorem lawCoverage_le_one (R : Measure E) [IsProbabilityMeasure R] : lawCoverage κ f R n α ≤ 1 :=
  measureReal_le_one

theorem abs_lawCoverage_sub_le_one (R : Measure E) [IsProbabilityMeasure R]
    (hα : α ∈ Ioo (0 : ℝ) 1) : |lawCoverage κ f R n α - (1 - α)| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [lawCoverage_nonneg (κ := κ) (f := f) (n := n) (α := α) R,
    lawCoverage_le_one (κ := κ) (f := f) (n := n) (α := α) R, hα.1, hα.2]

instance : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩

theorem abs_lawCoverage_sub_le_levelError {R : ProbabilityMeasure E} (hR : R ∈ ℛ)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    |lawCoverage κ f (R : Measure E) n α - (1 - α)| ≤ levelError κ f ℛ n α := by
  refine le_ciSup (f := fun R : ℛ =>
    |lawCoverage κ f ((R : ProbabilityMeasure E) : Measure E) n α - (1 - α)|) ⟨1, ?_⟩ ⟨R, hR⟩
  rintro _ ⟨R', rfl⟩
  exact abs_lawCoverage_sub_le_one _ hα

theorem abs_lawCoverage_sub_le_calibrationError {R : ProbabilityMeasure E} (hR : R ∈ ℛ)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    |lawCoverage κ f (R : Measure E) n α - (1 - α)| ≤ calibrationError κ f ℛ n := by
  refine (le_ciSup (f := fun α : Ioo (0 : ℝ) 1 => |lawCoverage κ f (R : Measure E) n α - (1 - α)|)
    ⟨1, ?_⟩ ⟨α, hα⟩).trans (le_ciSup (f := fun R : ℛ => ⨆ α : Ioo (0 : ℝ) 1,
      |lawCoverage κ f ((R : ProbabilityMeasure E) : Measure E) n α - (1 - α)|) ⟨1, ?_⟩ ⟨R, hR⟩)
  · rintro _ ⟨β, rfl⟩
    exact abs_lawCoverage_sub_le_one _ β.2
  · rintro _ ⟨R', rfl⟩
    exact ciSup_le fun β => abs_lawCoverage_sub_le_one _ β.2

theorem levelError_le_calibrationError (hℛ : ℛ.Nonempty) (hα : α ∈ Ioo (0 : ℝ) 1) :
    levelError κ f ℛ n α ≤ calibrationError κ f ℛ n := by
  have := hℛ.to_subtype
  exact ciSup_le fun R => abs_lawCoverage_sub_le_calibrationError R.2 hα

 
theorem calibrationError_le (hℛ : ℛ.Nonempty) {ε : ℝ} (h : ∀ R ∈ ℛ, ∀ α ∈ Ioo (0 : ℝ) 1,
    |lawCoverage κ f (R : Measure E) n α - (1 - α)| ≤ ε) : calibrationError κ f ℛ n ≤ ε := by
  have := hℛ.to_subtype
  exact ciSup_le fun R => ciSup_le fun α => h R R.2 α α.2

theorem levelError_nonneg : 0 ≤ levelError κ f ℛ n α :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem calibrationError_nonneg : 0 ≤ calibrationError κ f ℛ n :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _

 
theorem antitoneOn_lawCoverage [∀ n, IsMarkovKernel (κ n)] (R : Measure E) [IsProbabilityMeasure R]
    (n : ℕ) : AntitoneOn (lawCoverage κ f R n) (Ioo 0 1) :=
  fun _ hα _ hβ h => measureReal_mono fun x hx => equalTailed_subset (κ n x) hα hβ h hx

end Error

section Sufficiency

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {Q₀ : Measure E}
  [IsProbabilityMeasure Q₀] {K : Kernel E E} [IsMarkovKernel K] {a : ℝ} (ha : 0 < a)
  (hK : IsCellKernel Q₀ K) {f : E → ℝ} {B : ℝ} {ℛ : Set (ProbabilityMeasure E)}



theorem eventually_forall_lawCoverage (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hmean : ∀ R ∈ ℛ, ∫ y, cellMean K f y ∂(R : Measure E) = ∫ y, f y ∂(R : Measure E)) {v₀ : ℝ}
    (hv₀ : 0 < v₀) (hfloor : ∀ R ∈ ℛ, v₀ ≤ Var[cellMean K f; (R : Measure E)]) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ R ∈ ℛ, ∀ α ∈ Ioo (0 : ℝ) 1,
      |lawCoverage ((ofCellKernel ha hK).terminalLaw f) f (R : Measure E) n α - (1 - α)| ≤ ε := by
  have hκ : ∀ n, IsMarkovKernel ((ofCellKernel ha hK).terminalLaw f n) :=
    (ofCellKernel ha hK).isMarkovKernel_terminalLaw hf
  have hm := measurable_cellMean (K := K) hf
  have hmB := abs_cellMean_le (K := K) hB
  have h1 : ∀ α ∈ Ioo (0 : ℝ) 1, Tendsto (fun p : ℕ × ProbabilityMeasure E =>
      lawCoverage ((ofCellKernel ha hK).terminalLaw f) f (p.2 : Measure E) p.1 α)
        (atTop ×ˢ 𝓟 ℛ) (𝓝 (1 - α)) := by
    intro α hα
    refine Metric.tendsto_nhds.2 fun ε hε => eventually_prod_principal_iff.2 ?_
    have h2 := eventually_forall_abs_lt_of_sequences (S := ℛ)
      (V := fun R => Var[cellMean K f; (R : Measure E)]) (C := Icc v₀ (B ^ 2)) isCompact_Icc
      (fun R hR => ⟨hfloor R hR, variance_le_sq_of_abs_le hm hmB⟩)
      (F := fun n R => lawCoverage ((ofCellKernel ha hK).terminalLaw f) f (R : Measure E) n α -
        (1 - α)) ?_ hε
    · exact h2.mono fun n hn R hR => by
        rw [Real.dist_eq]
        exact hn R hR
    · intro R hR v hv hlim
      have h3 := tendsto_coverage_rows ha hK (fun n => (R n : Measure E)) hf hB
        (hv₀.trans_le hv.1) hlim (β := 0) (by simp [hmean _ (hR _)]) hα
      rw [zero_div, (gaussianReal_Icc_normalQuantile hα).1] at h3
      have h4 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h3
      rw [ENNReal.toReal_ofReal (by linarith [hα.2])] at h4
      have h5 := h4.sub_const (1 - α)
      rwa [sub_self] at h5
  have h6 := eventually_forall_abs_sub_le_of_antitoneOn (l := atTop ×ˢ 𝓟 ℛ)
    (F := fun p : ℕ × ProbabilityMeasure E =>
      lawCoverage ((ofCellKernel ha hK).terminalLaw f) f (p.2 : Measure E) p.1)
    (fun p => antitoneOn_lawCoverage _ _) (fun p α => lawCoverage_nonneg _)
    (fun p α => lawCoverage_le_one _) h1 hε
  exact eventually_prod_principal_iff.1 h6



theorem tendsto_calibrationError (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hℛ : ℛ.Nonempty)
    (hmean : ∀ R ∈ ℛ, ∫ y, cellMean K f y ∂(R : Measure E) = ∫ y, f y ∂(R : Measure E))
    (hfloor : 0 < ⨅ R : ℛ, Var[cellMean K f; ((R : ProbabilityMeasure E) : Measure E)]) :
    Tendsto (calibrationError ((ofCellKernel ha hK).terminalLaw f) f ℛ) atTop (𝓝 0) := by
  have h1 : ∀ R ∈ ℛ, (⨅ R : ℛ, Var[cellMean K f; ((R : ProbabilityMeasure E) : Measure E)]) ≤
      Var[cellMean K f; (R : Measure E)] := fun R hR =>
    ciInf_le (f := fun R : ℛ => Var[cellMean K f; ((R : ProbabilityMeasure E) : Measure E)])
      ⟨0, by rintro _ ⟨R', rfl⟩; exact variance_nonneg _ _⟩ ⟨R, hR⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_forall_lawCoverage ha hK hf hB hmean hfloor h1 (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg calibrationError_nonneg]
  exact (calibrationError_le hℛ hn).trans_lt (half_lt_self hε)



theorem integral_cellMean_eq_of_levelError (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1)
    (h : Tendsto (fun n => levelError ((ofCellKernel ha hK).terminalLaw f) f ℛ n α) atTop (𝓝 0)) :
    ∀ R ∈ ℛ, ∫ y, cellMean K f y ∂(R : Measure E) = ∫ y, f y ∂(R : Measure E) := by
  intro R hR
  by_contra hne
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_coverage_zero_of_ne ha hK hf hB hne hα)
  rw [ENNReal.toReal_zero] at h1
  have h2 := (h1.sub_const (1 - α)).abs
  rw [zero_sub, abs_neg, abs_of_pos (by linarith [hα.2] : 0 < 1 - α)] at h2
  have h3 := le_of_tendsto_of_tendsto' h2 h fun n =>
    abs_lawCoverage_sub_le_levelError (κ := (ofCellKernel ha hK).terminalLaw f) (f := f) hR hα
  linarith [hα.2]

end Sufficiency

section Equivalence

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] {J : Type v} [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J] (c : E → J) [hc : PositiveCells Q₀ c] {a : ℝ} (ha : 0 < a)
  {f : E → ℝ} {B : ℝ} {ℛ : Set (ProbabilityMeasure E)}




theorem min_sub_le_levelError (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ y z, cellMean (partitionKernel Q₀ c) f y ≠ cellMean (partitionKernel Q₀ c) f z →
      δ ≤ |cellMean (partitionKernel Q₀ c) f y - cellMean (partitionKernel Q₀ c) f z|)
    {R : ProbabilityMeasure E} (hR : R ∈ ℛ) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    min α (1 - α) - n * (2 * Var[cellMean (partitionKernel Q₀ c) f; (R : Measure E)] / δ ^ 2) ≤
      levelError ((partitionRule Q₀ c ha).terminalLaw f) f ℛ n α :=
  (min_sub_le_abs_coverage_sub Q₀ c ha hf hB hδ hgap (R : Measure E) n _ α).trans
    (abs_lawCoverage_sub_le_levelError hR hα)



theorem min_le_levelError (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hℛ : ℛ.Nonempty)
    (hinf : ⨅ R : ℛ, Var[cellMean (partitionKernel Q₀ c) f;
      ((R : ProbabilityMeasure E) : Measure E)] = 0) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    min α (1 - α) ≤ levelError ((partitionRule Q₀ c ha).terminalLaw f) f ℛ n α := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap (finite_range_cellMean Q₀ c f)
  have := hℛ.to_subtype
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : (0 : ℝ) < ε * δ ^ 2 / (2 * (n + 1)) := by positivity
  obtain ⟨R, hR⟩ := exists_lt_of_ciInf_lt (f := fun R : ℛ =>
    Var[cellMean (partitionKernel Q₀ c) f; ((R : ProbabilityMeasure E) : Measure E)])
    (hinf.trans_lt h1)
  have h2 := min_sub_le_levelError Q₀ c ha hf hB hδ hgap R.2 n hα
  have h3 : (n : ℝ) * (2 * Var[cellMean (partitionKernel Q₀ c) f;
      ((R : ProbabilityMeasure E) : Measure E)] / δ ^ 2) ≤ ε := by
    rw [lt_div_iff₀ (by positivity)] at hR
    have h4 : 0 ≤ Var[cellMean (partitionKernel Q₀ c) f;
      ((R : ProbabilityMeasure E) : Measure E)] := variance_nonneg _ _
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  linarith





theorem uniform_calibration_tfae (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hℛ : ℛ.Nonempty)
    (hmean : ∀ R ∈ ℛ, ∫ y, cellMean (partitionKernel Q₀ c) f y ∂(R : Measure E) =
      ∫ y, f y ∂(R : Measure E)) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    List.TFAE [
      Tendsto (calibrationError ((partitionRule Q₀ c ha).terminalLaw f) f ℛ) atTop (𝓝 0),
      Tendsto (fun n => levelError ((partitionRule Q₀ c ha).terminalLaw f) f ℛ n α) atTop (𝓝 0),
      ∃ n, levelError ((partitionRule Q₀ c ha).terminalLaw f) f ℛ n α < min α (1 - α),
      0 < ⨅ R : ℛ, Var[cellMean (partitionKernel Q₀ c) f;
        ((R : ProbabilityMeasure E) : Measure E)]] := by
  tfae_have 1 → 2 := fun h => squeeze_zero (fun _ => levelError_nonneg)
    (fun _ => levelError_le_calibrationError hℛ hα) h
  tfae_have 2 → 3 := fun h =>
    (h.eventually_lt_const (lt_min hα.1 (by linarith [hα.2]))).exists
  tfae_have 3 → 4 := by
    rintro ⟨n, hn⟩
    refine lt_of_le_of_ne (Real.iInf_nonneg fun _ => variance_nonneg _ _) fun h0 => ?_
    exact absurd hn (not_lt.2 (min_le_levelError Q₀ c ha hf hB hℛ h0.symm n hα))
  tfae_have 4 → 1 :=
    tendsto_calibrationError ha (isCellKernel_partitionKernel Q₀ c) hf hB hℛ hmean
  tfae_finish




theorem uniform_calibration_iff (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (hℛ : ℛ.Nonempty)
    (hmean : ∀ R ∈ ℛ, ∫ y, cellMean (partitionKernel Q₀ c) f y ∂(R : Measure E) =
      ∫ y, f y ∂(R : Measure E)) :
    Tendsto (calibrationError ((partitionRule Q₀ c ha).terminalLaw f) f ℛ) atTop (𝓝 0) ↔
      0 < ⨅ R : ℛ, Var[cellMean (partitionKernel Q₀ c) f;
        ((R : ProbabilityMeasure E) : Measure E)] :=
  (uniform_calibration_tfae Q₀ c ha hf hB hℛ hmean (α := 1 / 2) (by norm_num)).out 1 4



theorem uniform_calibration_iff_identity_and_floor (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hℛ : ℛ.Nonempty) :
    Tendsto (calibrationError ((partitionRule Q₀ c ha).terminalLaw f) f ℛ) atTop (𝓝 0) ↔
      (∀ R ∈ ℛ, ∫ y, cellMean (partitionKernel Q₀ c) f y ∂(R : Measure E) =
        ∫ y, f y ∂(R : Measure E)) ∧
          0 < ⨅ R : ℛ, Var[cellMean (partitionKernel Q₀ c) f;
            ((R : ProbabilityMeasure E) : Measure E)] := by
  constructor
  · intro h
    have hα : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have h1 := integral_cellMean_eq_of_levelError ha (isCellKernel_partitionKernel Q₀ c) hf hB hα
      (squeeze_zero (fun _ => levelError_nonneg)
        (fun _ => levelError_le_calibrationError hℛ hα) h)
    exact ⟨h1, (uniform_calibration_iff Q₀ c ha hf hB hℛ h1).1 h⟩
  · rintro ⟨h1, h2⟩
    exact (uniform_calibration_iff Q₀ c ha hf hB hℛ h1).2 h2



theorem tendsto_or_half_le_calibrationError (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (hℛ : ℛ.Nonempty) (hmean : ∀ R ∈ ℛ, ∫ y, cellMean (partitionKernel Q₀ c) f y ∂(R : Measure E) =
      ∫ y, f y ∂(R : Measure E)) :
    Tendsto (calibrationError ((partitionRule Q₀ c ha).terminalLaw f) f ℛ) atTop (𝓝 0) ∨
      ∀ n, 1 / 2 ≤ calibrationError ((partitionRule Q₀ c ha).terminalLaw f) f ℛ n := by
  have h0 : 0 ≤ ⨅ R : ℛ, Var[cellMean (partitionKernel Q₀ c) f;
      ((R : ProbabilityMeasure E) : Measure E)] := Real.iInf_nonneg fun _ => variance_nonneg _ _
  rcases h0.lt_or_eq with h | h
  · exact Or.inl ((uniform_calibration_iff Q₀ c ha hf hB hℛ hmean).2 h)
  · refine Or.inr fun n => ?_
    have hα : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have h1 := (min_le_levelError Q₀ c ha hf hB hℛ h.symm n hα).trans
      (levelError_le_calibrationError hℛ hα)
    norm_num at h1 ⊢
    exact h1

end Equivalence

end CovarianceLoss.FixedPartition
