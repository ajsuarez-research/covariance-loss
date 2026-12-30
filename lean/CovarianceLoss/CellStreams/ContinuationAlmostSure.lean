import CovarianceLoss.CellStreams.ContinuationAssembly
import CovarianceLoss.CellStreams.StreamConsistency

















namespace CovarianceLoss.CellStreams

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.ContinuationLimit CovarianceLoss.HilbertCoupling
  CovarianceLoss.Intervention CovarianceLoss.GaussianInterval.HarmonicRule
open scoped Topology ENNReal NNReal RealInnerProductSpace

universe u v

section Event

variable {E : Type u} [MeasurableSpace E] {J : Type v} [Fintype J] [DecidableEq J]
  [MeasurableSpace J] [MeasurableSingletonClass J] {cell : E → J} (hcell : Measurable cell)
  {P : Measure E} [IsProbabilityMeasure P] (hP : ∀ j, P (cell ⁻¹' {j}) ≠ 0)
include hcell hP



theorem ae_sample_of_ae_realize {p : (ℕ → E) → Prop} (hp : MeasurableSet {x | p x})
    (hr : ∀ᵐ q ∂((Measure.infinitePi fun _ : ℕ => P.map cell).prod
      (Measure.infinitePi fun j => Measure.infinitePi fun _ : ℕ => P[|cell ⁻¹' {j}])),
        p (realize q.1 q.2)) : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P), p x := by
  have hκ : ∀ j, IsProbabilityMeasure P[|cell ⁻¹' {j}] := fun j => cond_isProbabilityMeasure (hP j)
  have hν : IsProbabilityMeasure (P.map cell) :=
    (Measure.isProbabilityMeasure_map_iff hcell.aemeasurable).2 inferInstance
  have hlaw := map_realize_cells hcell P (ν := P.map cell) fun j =>
    Measure.map_apply hcell (measurableSet_singleton j)
  rw [← hlaw]
  exact (ae_map_iff measurable_realize.aemeasurable hp).2 hr

 
theorem ae_tendsto_visits_sample : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P), ∀ j,
    Tendsto (fun n : ℕ => (visits (fun i => cell (x i)) j n : ℝ) / n) atTop
      (𝓝 (P.real (cell ⁻¹' {j}))) := by
  have hκ : ∀ j, IsProbabilityMeasure P[|cell ⁻¹' {j}] := fun j => cond_isProbabilityMeasure (hP j)
  have hν : IsProbabilityMeasure (P.map cell) :=
    (Measure.isProbabilityMeasure_map_iff hcell.aemeasurable).2 inferInstance
  refine ae_all_iff.2 fun j => ae_sample_of_ae_realize hcell hP ?_ ?_
  · refine measurableSet_tendsto _ fun n => Measurable.div_const ?_ _
    exact measurable_from_top.comp ((measurable_visits j n).comp
      (Measurable.of_eval fun i => hcell.comp (measurable_pi_apply i)))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_tendsto_visits_div (P.map cell)),
      Measure.quasiMeasurePreserving_snd.ae (ae_mem_cells (P := P) hcell)] with q h1 h2
    have h3 : (fun i => cell (realize q.1 q.2 i)) = q.1 := funext fun i => h2 _ _
    have h4 := h1 j
    rw [map_measureReal_apply hcell (measurableSet_singleton j)] at h4
    rwa [h3]

variable {a c : ℝ} {R : HarmonicRule E a} (h : SmoothsWithinCells R cell c) (hc0 : 0 < c)
  (hc1 : c ≤ 1) (ha : 0 < a)

section Measurable

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}

omit [Fintype J] [DecidableEq J] [IsProbabilityMeasure P] hP in
 
theorem stronglyMeasurable_integral_cond_opinion (hg : StronglyMeasurable g) (n : ℕ) (j : J) :
    StronglyMeasurable fun x : ℕ → E =>
      ∫ z, g z ∂(R.opinion n (samplePrefix n x))[|cell ⁻¹' {j}] := by
  have hA : MeasurableSet (cell ⁻¹' {j}) := hcell (measurableSet_singleton j)
  have h1 : (fun x : ℕ → E => ∫ z, g z ∂(R.opinion n (samplePrefix n x))[|cell ⁻¹' {j}]) =
      fun x => ((R.opinion n (samplePrefix n x)) (cell ⁻¹' {j}))⁻¹.toReal •
        ∫ z, (cell ⁻¹' {j}).indicator g z ∂R.opinion n (samplePrefix n x) := by
    funext x
    rw [ProbabilityTheory.cond, integral_smul_measure, integral_indicator hA]
  rw [h1]
  exact ((((R.opinion n).measurable_coe hA).comp
    (measurable_samplePrefix n)).inv.ennreal_toReal).stronglyMeasurable.smul
      (((hg.indicator hA).integral_kernel (κ := R.opinion n)).comp_measurable
        (measurable_samplePrefix n))

end Measurable

variable [StandardBorelSpace E] [Nonempty E]
include h hc0 hc1 ha

section Mean

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] {g : E → F} {C : ℝ}



theorem ae_tendsto_integral_cond_sample (hg : StronglyMeasurable g) (hC : ∀ y, ‖g y‖ ≤ C) (j : J) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => ∫ z, g z ∂(R.opinion n (samplePrefix n x))[|cell ⁻¹' {j}]) atTop
        (𝓝 (∫ z, g z ∂P[|cell ⁻¹' {j}])) := by
  have hκ : ∀ j, IsProbabilityMeasure P[|cell ⁻¹' {j}] := fun j => cond_isProbabilityMeasure (hP j)
  have hS := isProbabilityMeasure_cellStart h j
  have hν : IsProbabilityMeasure (P.map cell) :=
    (Measure.isProbabilityMeasure_map_iff hcell.aemeasurable).2 inferInstance
  refine ae_sample_of_ae_realize hcell hP (measurableSet_tendsto _ fun n =>
    (stronglyMeasurable_integral_cond_opinion hcell hg n j).measurable) ?_
  have h1 := ae_tendsto_integral_localState (P := P[|cell ⁻¹' {j}]) (S₀ := cellStart R cell j)
    (cellMass_pos h ha j) hc0 hc1 hg hC
  rw [← map_stream (fun j => P[|cell ⁻¹' {j}]) j] at h1
  have h2 := ae_of_ae_map (measurable_pi_apply j).aemeasurable h1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_tendsto_visits_div (P.map cell)),
    Measure.quasiMeasurePreserving_snd.ae (ae_mem_cells (P := P) hcell),
    Measure.quasiMeasurePreserving_snd.ae h2] with q h3 h4 h5
  have h6 : Tendsto (visits q.1 j) atTop atTop := by
    refine tendsto_visits ?_ (h3 j)
    rw [map_measureReal_apply hcell (measurableSet_singleton j)]
    exact measureReal_cell_pos (hP j)
  refine (h5.comp h6).congr fun n => ?_
  rw [cond_opinion_realize h4 h hcell hc0.le hc1 ha]
  rfl

end Mean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}
  (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
include hΦ hB

 
theorem ae_tendsto_traceNorm_cond_sample (j : J) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => traceNorm (featureCovariance
        (R.opinion n (samplePrefix n x))[|cell ⁻¹' {j}] Φ - featureCovariance P[|cell ⁻¹' {j}] Φ))
          atTop (𝓝 0) := by
  have hκ : ∀ j, IsProbabilityMeasure P[|cell ⁻¹' {j}] := fun j => cond_isProbabilityMeasure (hP j)
  have hq (n : ℕ) (x : ℕ → E) :
      IsProbabilityMeasure (R.opinion n (samplePrefix n x))[|cell ⁻¹' {j}] :=
    cond_isProbabilityMeasure (h.cell_pos n _ j)
  refine ae_tendsto_traceNorm_of_coordinates hΦ hB fun g hg ⟨C, hC⟩ => ?_
  exact ae_tendsto_integral_cond_sample hcell hP h hc0 hc1 ha hg.stronglyMeasurable
    (fun y => (Real.norm_eq_abs _).trans_le (hC y)) j



theorem ae_path_conditions : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P),
    (∀ j, Tendsto (fun n : ℕ => (visits (fun i => cell (x i)) j n : ℝ) / n) atTop
      (𝓝 (P.real (cell ⁻¹' {j})))) ∧
    (∀ j, Tendsto (fun n => ∫ z, Φ z ∂(currentLaw h (samplePrefix n x) j : Measure E)) atTop
      (𝓝 (∫ z, Φ z ∂P[|cell ⁻¹' {j}]))) ∧
    ∀ j, Tendsto (fun n => traceNorm (featureCovariance
      (currentLaw h (samplePrefix n x) j : Measure E) Φ - featureCovariance P[|cell ⁻¹' {j}] Φ))
        atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_visits_sample hcell hP,
    ae_all_iff.2 fun j => ae_tendsto_integral_cond_sample hcell hP h hc0 hc1 ha hΦ hB j,
    ae_all_iff.2 fun j => ae_tendsto_traceNorm_cond_sample hcell hP h hc0 hc1 ha hΦ hB j]
    with x h1 h2 h3
  exact ⟨h1, h2, h3⟩





theorem exists_continuation_limit_ae :
    ∃ N : ProbabilityMeasure H, IsGaussian (N : Measure H) ∧ (∫ z, z ∂(N : Measure H)) = 0 ∧
      featureCovariance (N : Measure H) id =
        betweenCovariance cell P Φ + c ^ 2 • withinCovariance cell P Φ ∧
      ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => P),
        Tendsto (fun n => wassersteinTwo (R.scaledFeatureLaw Φ n (samplePrefix n x) : Measure H)
          (N : Measure H)) atTop (𝓝 0) := by
  have hJ : Nonempty J := ⟨cell (Classical.arbitrary E)⟩
  have h1 := ae_path_conditions hcell hP h hc0 hc1 ha hΦ hB
  obtain ⟨x₀, h2, h3, h4⟩ := h1.exists
  obtain ⟨N, h5, h6, h7, -⟩ := exists_continuation_limit_of_path h hcell hc0.le hc1 ha hΦ hB hP x₀
    h2 h3 h4
  refine ⟨N, h5, h6, h7, h1.mono fun x hx => ?_⟩
  obtain ⟨N', h5', h6', h7', -, h8⟩ := exists_continuation_limit_of_path h hcell hc0.le hc1 ha hΦ hB
    hP x hx.1 hx.2.1 hx.2.2
  have h9 : N' = N := ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun (by
    funext t
    rw [charFun_of_centred h6, charFun_of_centred h6', h7, h7']))
  rwa [h9] at h8

end Event

end CovarianceLoss.CellStreams
